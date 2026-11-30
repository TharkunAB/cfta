{-# LANGUAGE OverloadedStrings #-}

{- | Index terms, types, and the equations of functions, for the search and
the generators of the Dependent Haskell fork (PiTA).

An index term is a term that the fork accepts as a @foreach@ argument: a
variable, a constructor applied to index terms, or a call of a function
with equations. Its normal form follows the semantics of a closed type
family (see Note [Closed-family normal forms]). A type is a type constructor
applied to types, a type variable, or an index term. The module also has
substitutions, matching, and the rendering of an index term as Haskell.
-}
module Data.CFTA.Gen.Dependent.Index (
    -- * Index terms and types
    Name,
    Index (..),
    Type (..),
    typeVariablesOf,

    -- * Equations and normal forms
    Pattern (..),
    Equation (..),
    Result (..),
    Equations,
    normalForm,
    normalType,

    -- * Substitutions and matching
    Substitution (..),
    emptySubstitution,
    substituteIndex,
    substituteType,
    matchIndex,
    matchType,

    -- * Rendering
    renderIndex,
    renderIndexAt,
) where

import Control.Monad (foldM, zipWithM)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text

-- | The name of a variable, a constructor, a function, or a type constructor.
type Name = Text

{- | An index term: a variable of the scope, a constructor applied to index
terms, or a call of a function with index terms as its arguments.
-}
data Index
    = IVar !Name
    | ICon !Name ![Index]
    | ICall !Name ![Index]
    deriving (Eq, Ord, Show, Read)

{- | A type: a type constructor applied to types, a type variable, or an index
term in a type. @Vec a ('Succ n)@ is
@TCon "Vec" [TVar "a", TIndex (ICon "Succ" [IVar "n"])]@, and @l :~: r@ is
@TCon ":~:" [TIndex l, TIndex r]@.
-}
data Type
    = TCon !Name ![Type]
    | TVar !Name
    | TIndex !Index
    deriving (Eq, Ord, Show, Read)

-- | A pattern of an equation: a variable, a constructor, or a wildcard.
data Pattern
    = PVar !Name
    | PCon !Name ![Pattern]
    | PWild
    deriving (Eq, Ord, Show, Read)

{- | An equation of a function: a pattern for each argument, and the result.
The result names the variables of the patterns.
-}
data Equation = Equation
    { equationPatterns :: ![Pattern]
    , equationResult :: !Result
    }
    deriving (Eq, Ord, Show, Read)

-- | The result of an equation: an index term, or a type. See Note [Equations of a type].
data Result
    = IndexResult !Index
    | TypeResult !Type
    deriving (Eq, Ord, Show, Read)

{- Note [Equations of a type]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The lambda of a `some` type is a family whose equation gives a type. For

    type SomeVec a = some (n :: Nat) | Vec a n

the fork writes the family $lambda:SomeVec:0-sigma a n with the right side
Vec a n. An index term has no kinds, so the host translates such a right
side as a type (TypeResult): there the host knows the kind of each variable,
and a is a TVar and n a TIndex. normalForm does not use such an equation,
because its result is no index term. normalType does: at the call of
the family to a and size xs, it binds the pattern variables in both maps,
a as the type variable a and n as size xs, and gives Vec a (size xs).
So the second argument of Pair (size xs) (fromListVec xs) has the type of
fromListVec xs. A pattern variable can stand both in a type and in an index,
as the a that $lambda:SplitVec:0-sigma passes on to $lambda:SplitVec:1-sigma.
A pattern variable that stands in a type binds only a variable: SomeVec Nat
does not translate, because the host writes no type as an index term.
-}

{- | The equations of each function, in order. A function without equations
has no normal form other than its calls.
-}
type Equations = Map Name [Equation]

{- Note [Closed-family normal forms]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The Dependent Haskell fork of GHC writes the equations of a function as a
closed type family (for example T:plus). The normal form of an index term
follows the reduction of a closed type family (Eisenberg et al., "Closed type
families with overlapping equations", POPL 2014):

  * The arguments of a call get their normal forms first.
  * An equation applies to a call when its patterns match the arguments, and
    each earlier equation is apart from the call or compatible with the
    equation.
  * An earlier equation is apart from the call when no instance of the call
    matches it. A variable or a call in the arguments can become any term, so
    only two different constructors at one place make the two apart.
  * Two equations are compatible when their patterns do not unify, or when
    their results are equal under the unifier.
  * A call that no equation applies to is a normal form (a stuck call).

So `plus n 'Zero` is a normal form for a variable `n`, because `plus` matches
on its first argument. `plus 'Zero m` has the normal form `m`. The two
equations `zip [] _ = []` and `zip _ [] = []` are compatible, so `zip xs []`
has the normal form `[]`.

Two simplifications are conservative: they make more calls stuck, never fewer.
A variable that occurs twice in the patterns of an equation counts as two
variables for apartness. Compatibility compares the results without normal
forms, as GHC does.

The equations must terminate, as the fork checks. The normal form does not
count its steps.
-}

{- | The normal form of an index term under the equations.
See Note [Closed-family normal forms].
-}
normalForm :: Equations -> Index -> Index
normalForm equations = go
  where
    go index = case index of
        IVar _ -> index
        ICon constructor arguments -> ICon constructor (map go arguments)
        ICall function arguments -> reduce function (map go arguments)
    reduce function arguments = case applicable equations function arguments of
        Just (bindings, IndexResult result) -> go (substituteIndex bindings result)
        -- See Note [Equations of a type].
        _ -> ICall function arguments

{- | The equation of a function that applies to the arguments, and the
bindings of its patterns. See Note [Closed-family normal forms].
-}
applicable :: Equations -> Name -> [Index] -> Maybe (Map Name Index, Result)
applicable equations function arguments = Map.lookup function equations >>= pick []
  where
    pick _ [] = Nothing
    pick earlier (equation : later) = case matchPatterns (equationPatterns equation) arguments of
        Just bindings
            | all (\before -> apart before arguments || compatible before equation) earlier ->
                Just (bindings, equationResult equation)
        _ -> pick (equation : earlier) later

{- | The normal form of each index term in a type. An index term that is an
equality is the equality type. See Note [Sections of the equality].
-}
normalType :: Equations -> Type -> Type
normalType equations typ = case typ of
    TCon constructor arguments -> TCon constructor (map (normalType equations) arguments)
    TVar _ -> typ
    TIndex index -> case normalForm equations index of
        ICon ":~:" [left, right] -> TCon ":~:" [TIndex left, TIndex right]
        -- See Note [Equations of a type].
        ICall function arguments
            | Just (bindings, TypeResult result) <- applicable equations function arguments
            , let types = Map.mapMaybe asType bindings
            , all (`Map.member` types) (Set.intersection (typeVariablesOf result) (Map.keysSet bindings)) ->
                normalType equations (substituteType (Substitution bindings types) result)
        index' -> TIndex index'
  where
    asType value = case value of
        IVar variable -> Just (TVar variable)
        _ -> Nothing

{- Note [Sections of the equality]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A membership is an Any of a section of the equality:

    type In x xs = Any ((:~:) x) xs
    data Any p xs where
        Here :: p x -> Any p (x : xs)
        There :: Any p xs -> Any p (x : xs)

The host writes the section (:~:) x as the index term ICon ":~:" [x], so
that the type In x xs translates. The field type p x of Here is then the
index term ICon ":~:" [x, y] under the binding of p, and the normal form
of a type writes it as the equality x :~: y. Without the section, a goal
as Dec (In x '[]) and a variable as i :: In x xs did not translate.
-}

-- | The bindings of the pattern variables when the patterns match the arguments.
matchPatterns :: [Pattern] -> [Index] -> Maybe (Map Name Index)
matchPatterns patterns arguments
    | length patterns /= length arguments = Nothing
    | otherwise = Map.unions <$> zipWithM matchPattern patterns arguments
  where
    matchPattern pattern argument = case (pattern, argument) of
        (PWild, _) -> Just Map.empty
        (PVar variable, _) -> Just (Map.singleton variable argument)
        (PCon constructor children, ICon constructor' arguments')
            | constructor == constructor' -> matchPatterns children arguments'
        _ -> Nothing

{- | Whether an equation is apart from a call with the arguments: two different
constructors at one place. See Note [Closed-family normal forms].
-}
apart :: Equation -> [Index] -> Bool
apart equation arguments = or (zipWith apartPattern (equationPatterns equation) arguments)
  where
    apartPattern pattern argument = case (pattern, argument) of
        (PCon constructor children, ICon constructor' arguments') ->
            constructor /= constructor'
                || length children /= length arguments'
                || or (zipWith apartPattern children arguments')
        _ -> False

{- | Whether two equations are compatible: their patterns do not unify, or
their results are equal under the unifier. See Note [Closed-family normal
forms].
-}
compatible :: Equation -> Equation -> Bool
compatible first second =
    case unifyAll (rename "1." (equationPatterns first)) (rename "2." (equationPatterns second)) of
        Nothing -> True
        Just unifier -> case (equationResult first, equationResult second) of
            (IndexResult left, IndexResult right) ->
                substituteIndex unifier (renameIndex "1." left) == substituteIndex unifier (renameIndex "2." right)
            _ -> False
  where
    -- The prefixes keep the variables of the two equations apart. Each
    -- wildcard becomes a variable with the name of its place, so that two
    -- wildcards stand for two different terms.
    rename prefix patterns = zipWith (renameAt prefix) (map (pure . tshow) [0 :: Int ..]) patterns
    renameAt prefix place pattern = case pattern of
        PVar variable -> PVar (prefix <> variable)
        PCon constructor children ->
            PCon constructor (zipWith (\position -> renameAt prefix (place <> [tshow position])) [0 :: Int ..] children)
        PWild -> PVar (prefix <> "_" <> Text.intercalate "." place)
    renameIndex prefix index = case index of
        IVar variable -> IVar (prefix <> variable)
        ICon constructor arguments -> ICon constructor (map (renameIndex prefix) arguments)
        ICall function arguments -> ICall function (map (renameIndex prefix) arguments)
    unifyAll lefts rights
        | length lefts /= length rights = Nothing
        | otherwise = foldM (\unifier (left, right) -> unify unifier left right) Map.empty (zip lefts rights)
    -- The patterns are linear and their variables are apart, so a variable
    -- binds to the other pattern without an occurs check, and no binding
    -- contains a variable that another binding binds.
    unify unifier left right = case (left, right) of
        (PVar variable, _) -> Just (Map.insert variable (patternIndex right) unifier)
        (_, PVar variable) -> Just (Map.insert variable (patternIndex left) unifier)
        (PCon constructor children, PCon constructor' children')
            | constructor == constructor' -> Map.union unifier <$> unifyAll children children'
            | otherwise -> Nothing
        _ -> Nothing
    patternIndex pattern = case pattern of
        PVar variable -> IVar variable
        PCon constructor children -> ICon constructor (map patternIndex children)
        PWild -> IVar "_"
    tshow = Text.pack . show

{- | A substitution of index terms for index variables, and of types for type
variables.
-}
data Substitution = Substitution
    { substitutionIndices :: !(Map Name Index)
    , substitutionTypes :: !(Map Name Type)
    }
    deriving (Eq, Ord, Show)

-- | The substitution that changes nothing.
emptySubstitution :: Substitution
emptySubstitution = Substitution Map.empty Map.empty

{- | Replace the variables of an index term at the same time. A call of a
variable applies the term of the variable to the arguments: a variable gets
them as a call, and a partial application gets more arguments. So the
equation @map f (x : xs) = f x : map f xs@ works with @f@ as @plus m@.
-}
substituteIndex :: Map Name Index -> Index -> Index
substituteIndex bindings index = case index of
    IVar variable -> Map.findWithDefault index variable bindings
    ICon constructor arguments -> ICon constructor (map (substituteIndex bindings) arguments)
    ICall function arguments ->
        let arguments' = map (substituteIndex bindings) arguments
         in case Map.lookup function bindings of
                Nothing -> ICall function arguments'
                Just (IVar function') -> ICall function' arguments'
                Just (ICall function' given) -> ICall function' (given <> arguments')
                Just (ICon constructor given) -> ICon constructor (given <> arguments')

-- | Replace the index variables and the type variables of a type at the same time.
substituteType :: Substitution -> Type -> Type
substituteType substitution typ = case typ of
    TCon constructor arguments -> TCon constructor (map (substituteType substitution) arguments)
    TVar variable -> Map.findWithDefault typ variable (substitutionTypes substitution)
    TIndex index -> TIndex (substituteIndex (substitutionIndices substitution) index)

{- | Match a pattern index term against an index term, syntactically: the
variables of the set bind, and every other part must be equal. A variable
that occurs twice must bind to one term. The first argument is the
substitution so far.
-}
matchIndex :: Set Name -> Substitution -> Index -> Index -> Maybe Substitution
matchIndex variables substitution pattern index = case (pattern, index) of
    (IVar variable, _)
        | variable `Set.member` variables -> bind variable
    (ICon constructor children, ICon constructor' children')
        | constructor == constructor' -> matchAll substitution children children'
    (ICall function children, ICall function' children')
        -- A call of a variable that binds, as the g of the induction
        -- hypothesis of mapListEq :: (foreach (x :: a) -> f x :~: g x) ->
        -- ..., binds the variable to the other function, also to itself.
        | function `Set.member` variables -> do
            substitution' <- bindHead function function'
            matchAll substitution' children children'
        | function == function' -> matchAll substitution children children'
    _
        | pattern == index -> Just substitution
        | otherwise -> Nothing
  where
    bind variable = case Map.lookup variable (substitutionIndices substitution) of
        Nothing -> Just substitution{substitutionIndices = Map.insert variable index (substitutionIndices substitution)}
        Just bound
            | bound == index -> Just substitution
            | otherwise -> Nothing
    bindHead variable function = case Map.lookup variable (substitutionIndices substitution) of
        Nothing -> Just substitution{substitutionIndices = Map.insert variable (IVar function) (substitutionIndices substitution)}
        Just (IVar bound) | bound == function -> Just substitution
        Just _ -> Nothing
    matchAll start children children'
        | length children /= length children' = Nothing
        | otherwise =
            foldM (\current (child, child') -> matchIndex variables current child child') start (zip children children')

{- | Match a pattern type against a type, as 'matchIndex' does: the index
variables and the type variables of the set bind.
-}
matchType :: Set Name -> Substitution -> Type -> Type -> Maybe Substitution
matchType variables substitution pattern typ = case (pattern, typ) of
    (TVar variable, _)
        | variable `Set.member` variables -> case Map.lookup variable (substitutionTypes substitution) of
            Nothing -> Just substitution{substitutionTypes = Map.insert variable typ (substitutionTypes substitution)}
            Just bound
                | bound == typ -> Just substitution
                | otherwise -> Nothing
    (TCon constructor arguments, TCon constructor' arguments')
        | constructor == constructor' && length arguments == length arguments' ->
            foldM
                (\current (argument, argument') -> matchType variables current argument argument')
                substitution
                (zip arguments arguments')
    (TIndex index, TIndex index') -> matchIndex variables substitution index index'
    _
        | pattern == typ -> Just substitution
        | otherwise -> Nothing

-- | The type variables of a type.
typeVariablesOf :: Type -> Set Name
typeVariablesOf typ = case typ of
    TCon _ arguments -> Set.unions (map typeVariablesOf arguments)
    TVar variable -> Set.singleton variable
    TIndex _ -> Set.empty

-- | An index term as a Haskell expression.
renderIndex :: Index -> Text
renderIndex = renderIndexAt 0

{- | An index term as a Haskell expression at a precedence: 11 for an
argument of an application, 0 for a whole expression. A function or a
constructor with a symbolic name and two arguments is infix, and a list
that ends in [] is a literal.
-}
renderIndexAt :: Int -> Index -> Text
renderIndexAt precedence index = case index of
    IVar variable -> variable
    ICon "[]" [] -> "[]"
    ICon "(,)" [first, second] -> "(" <> renderIndexAt 0 first <> ", " <> renderIndexAt 0 second <> ")"
    ICon ":" [element, rest]
        | Just elements <- listElements rest -> "[" <> Text.intercalate ", " (map (renderIndexAt 0) (element : elements)) <> "]"
        | otherwise -> parenthesizeAbove 5 (renderIndexAt 6 element <> " : " <> renderIndexAt 5 rest)
    ICon constructor arguments -> applied constructor arguments
    ICall function arguments -> applied function arguments
  where
    applied name arguments = case arguments of
        []
            | symbolic name -> "(" <> name <> ")"
            | otherwise -> name
        [left, right]
            | symbolic name -> parenthesizeAbove 5 (renderIndexAt 6 left <> " " <> name <> " " <> renderIndexAt 6 right)
        _
            | symbolic name -> parenthesizeAbove 10 (Text.unwords (("(" <> name <> ")") : map (renderIndexAt 11) arguments))
            | otherwise -> parenthesizeAbove 10 (Text.unwords (name : map (renderIndexAt 11) arguments))
    symbolic = Text.all (`elem` ("!#$%&*+./<=>?@\\^|-~:" :: String))
    -- The elements of a list that ends in [], as a literal shows them.
    listElements list = case list of
        ICon "[]" [] -> Just []
        ICon ":" [element, rest] -> (element :) <$> listElements rest
        _ -> Nothing
    parenthesizeAbove level text
        | precedence > level = "(" <> text <> ")"
        | otherwise = text
