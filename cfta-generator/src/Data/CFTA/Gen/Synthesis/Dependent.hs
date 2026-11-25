{-# LANGUAGE OverloadedStrings #-}

{- | The core of dependent tree automata: index terms, the types that contain
them, the equations of functions, normal forms, matching, and components with
dependent parameters.

An index term is a term that a type can contain, as the @n@ of @Vec a n@ or
the two sides of @size (zip xs ys) :~: minSize (size xs) (size ys)@. Two types
are equal when their normal forms are equal. The equations of a function
follow the semantics of a closed type family, as the Dependent Haskell fork of
GHC writes them. See Note [Closed-family normal forms].

The design is on the page @docs/dependent-tree-automata.md@. This module has
no automaton yet.
-}
module Data.CFTA.Gen.Synthesis.Dependent (
    -- * Index terms and types
    Name,
    Index (..),
    Type (..),

    -- * Equations and normal forms
    Pattern (..),
    Equation (..),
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

    -- * Components
    Parameter (..),
    Component (..),
    instantiate,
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
    , equationResult :: !Index
    }
    deriving (Eq, Ord, Show, Read)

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
    reduce function arguments =
        maybe (ICall function arguments) (pick []) (Map.lookup function equations)
      where
        pick _ [] = ICall function arguments
        pick earlier (equation : later) = case matchPatterns (equationPatterns equation) arguments of
            Just bindings
                | all (\before -> apart before arguments || compatible before equation) earlier ->
                    go (substituteIndex bindings (equationResult equation))
            _ -> pick (equation : earlier) later

-- | The normal form of each index term in a type.
normalType :: Equations -> Type -> Type
normalType equations typ = case typ of
    TCon constructor arguments -> TCon constructor (map (normalType equations) arguments)
    TVar _ -> typ
    TIndex index -> TIndex (normalForm equations index)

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
        Just unifier ->
            substituteIndex unifier (renameIndex "1." (equationResult first))
                == substituteIndex unifier (renameIndex "2." (equationResult second))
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
    deriving (Eq, Show)

-- | The substitution that changes nothing.
emptySubstitution :: Substitution
emptySubstitution = Substitution Map.empty Map.empty

-- | Replace the variables of an index term at the same time.
substituteIndex :: Map Name Index -> Index -> Index
substituteIndex bindings index = case index of
    IVar variable -> Map.findWithDefault index variable bindings
    ICon constructor arguments -> ICon constructor (map (substituteIndex bindings) arguments)
    ICall function arguments -> ICall function (map (substituteIndex bindings) arguments)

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
        | constructor == constructor' -> matchAll children children'
    (ICall function children, ICall function' children')
        | function == function' -> matchAll children children'
    _
        | pattern == index -> Just substitution
        | otherwise -> Nothing
  where
    bind variable = case Map.lookup variable (substitutionIndices substitution) of
        Nothing -> Just substitution{substitutionIndices = Map.insert variable index (substitutionIndices substitution)}
        Just bound
            | bound == index -> Just substitution
            | otherwise -> Nothing
    matchAll children children'
        | length children /= length children' = Nothing
        | otherwise =
            foldM (\current (child, child') -> matchIndex variables current child child') substitution (zip children children')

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

{- | A parameter of a component: a dependent one, as @foreach (x :: A)@, whose
name the later parameters and the result can contain, or an ordinary one.
-}
data Parameter
    = Foreach !Name !Type
    | Argument !Type
    deriving (Eq, Ord, Show, Read)

{- | A component: a name, its type variables, its parameters in order, and its
result type. @lengthZip@ of HaskLib has the type variables @a@ and @b@, the
parameters @Foreach "xs" [a]@ and @Foreach "ys" [b]@, and the result
@size (zip xs ys) :~: minSize (size xs) (size ys)@.
-}
data Component = Component
    { componentName :: !Name
    , componentTypeVariables :: ![Name]
    , componentParameters :: ![Parameter]
    , componentResult :: !Type
    }
    deriving (Eq, Show, Read)

{- | The types of the parameters and the result type of a component under a
substitution of its binders and type variables, in normal form.
-}
instantiate :: Equations -> Component -> Substitution -> ([Type], Type)
instantiate equations component substitution =
    (map (normal . parameterType) (componentParameters component), normal (componentResult component))
  where
    normal = normalType equations . substituteType substitution
    parameterType parameter = case parameter of
        Foreach _ typ -> typ
        Argument typ -> typ
