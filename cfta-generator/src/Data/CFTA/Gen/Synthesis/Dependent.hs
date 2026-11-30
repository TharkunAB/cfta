{-# LANGUAGE OverloadedStrings #-}

{- | The core of dependent tree automata: index terms, the types that contain
them, the equations of functions, normal forms, matching, and components with
dependent parameters.

An index term is a term that a type can contain, as the @n@ of @Vec a n@ or
the two sides of @size (zip xs ys) :~: minSize (size xs) (size ys)@. Two types
are equal when their normal forms are equal. The equations of a function
follow the semantics of a closed type family, as the Dependent Haskell fork of
GHC writes them. See Note [Closed-family normal forms].

The design is on the page @docs/dependent-tree-automata.md@. 'derivations'
searches for the proofs of an equality goal with an automaton whose states
are pairs of normal forms (see Note [Equality states]), and
'renderDerivation' writes each one as an expression for a typed hole.
-}
module Data.CFTA.Gen.Synthesis.Dependent (
    -- * Index terms and types
    Name,
    Index (..),
    Type (..),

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

    -- * Components
    Parameter (..),
    Component (..),
    instantiate,

    -- * Proof search for equality goals
    Scheme (..),
    Problem (..),
    Induction (..),
    Mutual (..),
    Limits (..),
    defaultLimits,
    Direction (..),
    Source (..),
    Argument (..),
    Step (..),
    Derivation,
    Search (..),
    search,
    derivations,
    candidates,
    splits,
    renderDerivation,
    renderTerm,
    renderIndex,
    lambda,
) where

import Control.Monad (foldM, join, zipWithM)
import Data.Char (isAlphaNum)
import Data.Containers.ListUtils (nubOrd)
import Data.List (partition, sortOn, unsnoc)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe, isJust, isNothing, listToMaybe, mapMaybe)
import Data.Set (Set)
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text

import qualified Data.CFTA as FTA
import Data.CFTA.Constraint (noConstraint)
import Data.CFTA.Term (Term (Node))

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

{- | A parameter of a component: a dependent one, as @foreach (x :: A)@, whose
name the later parameters and the result can contain, or an ordinary one.
-}
data Parameter
    = Foreach !Name !Type
    | Argument !Type
    deriving (Eq, Ord, Show, Read)

{- | A component: a name, its type variables, the type variables that a type
application gives, its parameters in order, and its result type. @lengthZip@
of dependent-base has the type variables @a@ and @b@, the parameters
@Foreach "xs" [a]@ and @Foreach "ys" [b]@, and the result
@size (zip xs ys) :~: minSize (size xs) (size ys)@.
-}
data Component = Component
    { componentName :: !Name
    , componentTypeVariables :: ![Name]
    , componentTypeArguments :: ![Name]
    -- ^ In order. See Note [Type arguments of a use].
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

-- | The type of a parameter.
parameterType :: Parameter -> Type
parameterType parameter = case parameter of
    Foreach _ typ -> typ
    Argument typ -> typ

-- | The sides of an equality type @l :~: r@.
equalitySides :: Type -> Maybe (Index, Index)
equalitySides typ = case typ of
    TCon ":~:" [TIndex left, TIndex right] -> Just (left, right)
    _ -> Nothing

-- | The index variables of an index term, also the variables that a call applies.
indexVariables :: Index -> Set Name
indexVariables index = case index of
    IVar variable -> Set.singleton variable
    ICon _ arguments -> Set.unions (map indexVariables arguments)
    ICall function arguments -> Set.insert function (Set.unions (map indexVariables arguments))

-- | The index variables of a type.
typeIndexVariables :: Type -> Set Name
typeIndexVariables typ = case typ of
    TCon _ arguments -> Set.unions (map typeIndexVariables arguments)
    TVar _ -> Set.empty
    TIndex index -> indexVariables index

-- | The number of nodes of an index term.
indexSize :: Index -> Int
indexSize index = case index of
    IVar _ -> 1
    ICon _ arguments -> 1 + sum (map indexSize arguments)
    ICall _ arguments -> 1 + sum (map indexSize arguments)

-- | The subterm of an index term at a path of argument positions, if it has one.
indexAt :: [Int] -> Index -> Maybe Index
indexAt path index = case (path, index) of
    ([], _) -> Just index
    (position : rest, ICon _ arguments) -> argumentAt position arguments >>= indexAt rest
    (position : rest, ICall _ arguments) -> argumentAt position arguments >>= indexAt rest
    _ -> Nothing
  where
    argumentAt position arguments = case drop position arguments of
        argument : _ -> Just argument
        [] -> Nothing

{- | Each subterm of an index term with its path (the argument positions
from the root) and a function that replaces it. The first is the term
itself.
-}
subterms :: Index -> [(Index, [Int], Index -> Index)]
subterms index =
    (index, [], id) : case index of
        IVar _ -> []
        ICon constructor arguments -> inside (ICon constructor) arguments
        ICall function arguments -> inside (ICall function) arguments
  where
    inside rebuild arguments =
        [ (subterm, position : path, \replacement -> rebuild (before <> [replace replacement] <> after))
        | position <- [0 .. length arguments - 1]
        , (before, argument : after) <- [splitAt position arguments]
        , (subterm, path, replace) <- subterms argument
        ]

-- Proof search for equality goals

{- | The type of a constructor or of a function: its type variables, the
types of its arguments, and its result type.
-}
data Scheme = Scheme
    { schemeVariables :: ![Name]
    , schemeArguments :: ![Type]
    , schemeResult :: !Type
    }
    deriving (Eq, Show, Read)

{- | A search: the equations, the types of the constructors and the
functions of index terms, the constructors of each data type (by the name of
its type constructor, in order), the types of the variables of the scope,
the components (lemmas, constructors, and functions), the hypotheses in
scope (a name and an equality type each), the induction hypothesis, and the
goal. The variables of the scope are terms: a type variable or an index
variable of a type that is not a term, as the @m@ of
@leTrans :: LE m n -> LE n p -> LE m p@, is not one of them. See Note [Typed
bindings].
-}
data Problem = Problem
    { problemEquations :: !Equations
    , problemSchemes :: !(Map Name Scheme)
    , problemDatatypes :: !(Map Name [Name])
    , problemScope :: !(Map Name Type)
    , problemComponents :: ![Component]
    , problemHypotheses :: ![(Name, Type)]
    , problemInduction :: !(Maybe Induction)
    , problemGoal :: !Type
    }
    deriving (Show)

{- | The definition that holds the hole, and its arguments in the clause, one
for each parameter in order: an index term for a dependent parameter, and
the variable or the constructor pattern for an ordinary one. For
@plusComm m (Succ k) = _@ these are @m@ and @Succ k@, and for
@leTrans (SleS p) q = _@ they are @SleS p@ and @q@. See Note [The induction
hypothesis].
-}
data Induction = Induction
    { inductionComponent :: !Component
    , inductionArguments :: ![Index]
    , inductionMutual :: ![Mutual]
    -- ^ The definitions that call the definition of the hole.
    }
    deriving (Show)

{- | A definition that calls the definition of the hole, as toFromDoubleOne
calls toFromOne: a call of it is a recursive call through its body. Each
call in its body has, for each parameter of the hole's definition, the
position of the definition's parameter that the argument is, and whether
the argument is a field of that parameter. See Note [Mutual recursion].
-}
data Mutual = Mutual
    { mutualComponent :: !Component
    , mutualCalls :: ![[Maybe (Int, Bool)]]
    }
    deriving (Show)

{- | The bounds of a search: the most states to expand, how many nodes the
middle term of a @trans@ can have beyond the larger side of the goal, how
much larger than the smallest derivation a listed derivation can be, and the
most derivations that 'candidates' reads. The last field says whether the
cong in scope takes its function as a visible argument (see Note [Writing a
proof as a term]).
-}
data Limits = Limits
    { limitStates :: !Int
    , limitSlack :: !Int
    , limitCostSlack :: !Int
    , limitDerivations :: !Int
    , limitVisibleCong :: !Bool
    }
    deriving (Show)

{- | Two thousand states, four more nodes, two more steps, five hundred
derivations, and a cong whose function is a visible argument.
-}
defaultLimits :: Limits
defaultLimits = Limits{limitStates = 2000, limitSlack = 4, limitCostSlack = 2, limitDerivations = 500, limitVisibleCong = True}

-- | The direction in which a derivation uses an equation.
data Direction = Forward | Backward
    deriving (Eq, Ord, Show)

{- | Where a step comes from: a component of the problem (a lemma, a
constructor, or a function), a hypothesis, the induction hypothesis, or a
variable of the scope.
-}
data Source = Lemma | Hypothesis | InductionHypothesis | Local
    deriving (Eq, Ord, Show)

{- | An argument of a use, in the order of the parameters: the index term of
a dependent parameter, or a child of the step for an ordinary parameter.
-}
data Argument = Given !Index | Child
    deriving (Eq, Ord, Show)

{- | A step of a derivation, the symbol of a transition of the automaton. See
Note [Equality states].
-}
data Step
    = -- | The two sides have one normal form.
      Refl
    | {- | A use of a component, a hypothesis, the induction hypothesis, or a
      variable, with its arguments and its direction. The children are the
      arguments of its ordinary parameters. A backward use is for an
      equation only.
      -}
      Use !Source !Name ![Argument] !Direction
    | -- | Two children: @l :~: m@ and @m :~: r@.
      Trans
    | {- | The left side, and the positions of its arguments where the right
      side differs. A child for each position proves the two arguments equal.
      -}
      Cong !Index ![Int]
    | {- | A step of the automaton: the left side, the path of a subterm, and a
      use of an equation at the subterm, as for 'Use'. The children are the
      proofs of the use's ordinary parameters, then the proof from the
      rewritten left side to the right side. 'search' gives each one as a
      Trans of a Cong chain and the rest. See Note [Equality states].
      -}
      Rewrite !Index ![Int] !Source !Name ![Argument] !Direction
    | {- | A use of an equation at an index term of a goal that is not an
      equality, as for 'Use'. The children are the proofs of the use's
      ordinary parameters, then the derivation of the rewritten goal. See
      Note [Transport].
      -}
      Transport !Source !Name ![Argument] !Direction
    | -- | A function whose argument type has no value, as @\\case {}@. See Note [Absurd arguments].
      Absurd
    | -- | A variable of the scope whose type has no value, as @case x of {}@. See Note [Absurd arguments].
      Eliminate !Name
    | {- | A call whose result type has no value, as @case remIrrefl r of {}@. The
      child is the call. See Note [Absurd arguments].
      -}
      Contradiction
    | {- | A function from an equality whose sides unify, as @\\Refl -> neq Refl@: the
      derivation of the result under the unifier. See Note [Matches on Refl].
      -}
      Intro !Derivation
    | {- | A function from a type that is not an equality, as @\\p -> q@: the
      names that the argument binds, one or the two fields of a pair, and the
      derivation of the result with them in scope. See Note [Lambdas].
      -}
      Lambda ![Name] !Derivation
    | {- | A function that matches on its argument, as
      @\\x -> case x of { Left p -> notP p; Right q -> notQ q }@: the name of
      the argument and the split. See Note [Lambdas].
      -}
      LambdaSplit !Name !Text
    deriving (Eq, Ord, Show)

{- | A derivation: a term of the automaton. 'renderDerivation' writes one as
a Haskell expression.
-}
type Derivation = Term Step

{- Note [Equality states]
~~~~~~~~~~~~~~~~~~~~~~~~~
A state of the equality automaton is the pair of the two sides of an
equality type, in normal form. A state with equal sides has only the
transition Refl. Another state has these transitions:

  * Use: a lemma, a hypothesis, or the induction hypothesis whose conclusion
    matches the two sides, forward or backward. A backward use is sym of
    the forward use, so sym stands only at the leaves.
  * Rewrite: a use of an equation at a subterm of the left side, forward or
    backward, and a child for the rewritten left side, in normal form, and
    the same right side.
  * Eliminate and Contradiction: a variable, a hypothesis, or a call whose
    type has no value (see Note [Absurd arguments]).

An equational proof is a chain of such steps from the left side to the right
side (Birkhoff's completeness of equational logic), so the left side alone
moves. A step at a subterm stands for a Cong around the use, and the chain
for a Trans of the steps. The states are the terms that the steps reach,
each with the one right side, so their number grows with the terms and not
with the pairs of terms. A proof of an ordinary parameter of a use has its
own right side.

The search starts at the goal and adds the states that the transitions
name, breadth first, up to 'limitStates'. A state past the limit has no
transitions. The automaton can have cycles; cfta's cost order lists its
terms, smallest first (Data.CFTA.termsByCost). This is congruence closure
with a proof for each equality, as in Flatt et al., "Small Proofs from
Congruence Closure" (FMCAD 2022). The cost is the size of the derivation.
-}

{- Note [The induction hypothesis]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A call of the definition that holds the hole is an induction hypothesis
when its dependent arguments are lexicographically smaller than those of
the clause: in the order of the parameters, some argument is a strict
subterm of the clause's argument through constructors, and each argument
before it is the clause's argument. The arguments after it are free.

So in `plusComm m (Succ k) = _`, the call `plusComm m k` is an induction
hypothesis: m is the same, and k is inside Succ k. In
`lengthReverseOnto (x : xs) acc = _`, the call
`lengthReverseOnto xs (x : acc)` is one too, because xs is inside x : xs.
The lexicographic order on structural subterms is well founded, so every
clause of the definition that follows this rule terminates.

An ordinary argument counts too: the clause's argument of an ordinary
parameter is a variable, or a constructor pattern after a split. A call can
pass a variable of the scope that is that argument or inside it, so
`leTrans p q` is an induction hypothesis in the branch of
`leTrans (SleS p) (SleS q)`. An ordinary argument that the search builds is
neither smaller nor equal.
-}

-- | An equation that a derivation can use.
data Rule = Rule
    { ruleSource :: !Source
    , ruleName :: !Name
    , ruleBinders :: !(Set Name)
    -- ^ The variables that matching binds.
    , ruleArguments :: ![Name]
    -- ^ The dependent parameters, in order.
    , ruleShape :: ![Slot]
    -- ^ Each parameter in order.
    , ruleTypes :: ![(Name, Type)]
    -- ^ The types of the dependent parameters.
    , ruleTypeVariables :: !(Set Name)
    , ruleLeft :: !Index
    , ruleRight :: !Index
    , ruleProofs :: ![Type]
    -- ^ The types of the ordinary parameters.
    , ruleAllowed :: Substitution -> Bool
    -- ^ A condition on the bindings (see Note [The induction hypothesis]).
    , ruleTypeArguments :: ![(Name, Occurrence)]
    -- ^ See 'typeArgumentsOf' and Note [Type arguments of a use].
    }

{- | A parameter of a rule: a dependent one, whose binding comes from
matching; an ordinary one, whose argument is a child proof; or an ordinary
one whose argument is a fixed variable of the scope, as an induction
hypothesis on a value of a relation has.
-}
data Slot = Dependent !Name | Ordinary | Fixed !Index

-- | The rules of a problem: its lemmas, its hypotheses, and the induction hypothesis.
problemRules :: Problem -> [Rule]
problemRules problem =
    concatMap lemmaRules (usableComponents problem)
        <> mapMaybe hypothesisRule (problemHypotheses problem)
        <> maybe [] inductionRules (problemInduction problem)
        <> [ rule
           | Just (Induction _ clause mutuals) <- [problemInduction problem]
           , Mutual component calls <- mutuals
           , rule <- lemmaRulesWith InductionHypothesis (\values -> smallerThrough calls values clause) component
           ]
  where
    equations = problemEquations problem
    -- An ordinary argument of a lemma is a child proof when it is an
    -- equality, and else a child proof or a variable of the scope. See Note
    -- [Bindings from fixed arguments].
    lemmaRules = lemmaRulesWith Lemma (const True)
    -- A rule of a lemma or of a mutual call, with a condition on the values
    -- of its slots.
    lemmaRulesWith source allowed component =
        [ instantiateFixed
            fixed
            rule
                { ruleShape = slots
                , ruleProofs = [typ | (Argument typ, Ordinary) <- zip (componentParameters component) slots]
                , ruleAllowed = \substitution ->
                    allowed
                        (map (slotValue substitution{substitutionIndices = substitutionIndices fixed <> substitutionIndices substitution}) slots)
                }
        | Just rule <- [componentRule source (const True) component]
        , slots <- traverse lemmaSlot (componentParameters component)
        , Just fixed <- [fixedBindings component rule slots]
        ]
    lemmaSlot parameter = case parameter of
        Foreach name _ -> [Dependent name]
        Argument typ
            | isJust (equalitySides (normalType equations typ)) -> [Ordinary]
            | otherwise -> Ordinary : fixedSlots typ
    fixedSlots typ = [Fixed (IVar name) | (name, scoped) <- Map.toList (problemScope problem), sameHead typ scoped]
    sameHead typ scoped = case (typ, normalType equations scoped) of
        (TCon name _, TCon name' _) -> name == name'
        _ -> False
    componentRule source allowed component = do
        (left, right) <- equalitySides (normalType equations (componentResult component))
        let arguments = [name | Foreach name _ <- componentParameters component]
        pure
            Rule
                { ruleSource = source
                , ruleName = componentName component
                , ruleBinders = Set.fromList (arguments <> componentTypeVariables component)
                , ruleArguments = arguments
                , ruleShape = map (maybe Ordinary Dependent . parameterName) (componentParameters component)
                , ruleTypes = [(name, typ) | Foreach name typ <- componentParameters component]
                , ruleTypeVariables = Set.fromList (componentTypeVariables component)
                , ruleLeft = left
                , ruleRight = right
                , ruleProofs = [typ | Argument typ <- componentParameters component]
                , ruleAllowed = allowed
                , ruleTypeArguments = typeArgumentsOf component
                }
    hypothesisRule (name, typ) = do
        (left, right) <- equalitySides (normalType equations typ)
        pure (Rule Hypothesis name Set.empty [] [] [] Set.empty left right [] (const True) [])
    -- An ordinary argument of the induction hypothesis is a child proof, or
    -- a variable of the scope that is the clause's argument or inside it.
    -- See Note [The induction hypothesis].
    inductionRules (Induction component clause _) =
        [ instantiateFixed
            fixed
            rule
                { ruleShape = slots
                , ruleProofs = [typ | (Argument typ, Ordinary) <- zip (componentParameters component) slots]
                , ruleAllowed = \substitution ->
                    let substitution' = substitution{substitutionIndices = substitutionIndices fixed <> substitutionIndices substitution}
                     in decreasesOn component (map (slotValue substitution') slots) clause
                            && and
                                [ maybe
                                    False
                                    ((== normalType equations (substituteType substitution' typ)) . normalType equations)
                                    (Map.lookup name (problemScope problem))
                                | (Argument typ, Fixed (IVar name)) <- zip (componentParameters component) slots
                                ]
                }
        | Just rule <- [componentRule InductionHypothesis (const True) component]
        , slots <- traverse slotChoices (zip (componentParameters component) (clause <> repeat (IVar "")))
        , Just fixed <- [fixedBindings component rule slots]
        ]
    -- See Note [Bindings from fixed arguments].
    fixedBindings component rule slots =
        foldM
            ( \substitution (typ, name) -> do
                scoped <- Map.lookup name (problemScope problem)
                matchType (ruleBinders rule) substitution typ (normalType equations scoped)
            )
            emptySubstitution
            [(typ, name) | (Argument typ, Fixed (IVar name)) <- zip (componentParameters component) slots]
    -- The sides of the instantiated rule are in normal form, as the states
    -- are: with o :: One ('X1 b), the left side toBin (fromBin b) of
    -- toFromOne becomes the normal form of toBin (fromBin ('X1 b)). A
    -- dependent parameter that the fixed arguments bind is fixed too.
    instantiateFixed fixed rule =
        rule
            { ruleBinders = ruleBinders rule `Set.difference` bound
            , ruleArguments = filter (`Set.notMember` bound) (ruleArguments rule)
            , ruleShape =
                [ case slot of
                    Dependent name | Just value <- Map.lookup name (substitutionIndices fixed) -> Fixed value
                    _ -> slot
                | slot <- ruleShape rule
                ]
            , ruleLeft = normalForm equations (substituteIndex (substitutionIndices fixed) (ruleLeft rule))
            , ruleRight = normalForm equations (substituteIndex (substitutionIndices fixed) (ruleRight rule))
            , ruleProofs = map (substituteType fixed) (ruleProofs rule)
            , ruleTypes = [(name, substituteType fixed typ) | (name, typ) <- ruleTypes rule, name `Set.notMember` bound]
            }
      where
        bound = Map.keysSet (substitutionIndices fixed)
    -- An equality or a dependent function type, whose argument of the
    -- induction hypothesis can be a child proof.
    proofType typ = case normalType equations typ of
        TCon "foreach" _ -> True
        normal -> isJust (equalitySides normal)
    slotChoices (parameter, old) = case parameter of
        Foreach name _ -> [Dependent name]
        Argument typ ->
            [Ordinary | proofType typ]
                <> [ Fixed (IVar name)
                   | name <- Map.keys (problemScope problem)
                   , IVar name == old || IVar name `strictSubtermOf` old
                   ]
    slotValue substitution slot = case slot of
        Dependent name -> Just (Map.findWithDefault (IVar name) name (substitutionIndices substitution))
        Fixed index -> Just index
        Ordinary -> Nothing

{- Note [Bindings from fixed arguments]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The induction hypothesis of leAntisym (SleS p) (SleS q) = _ is
leAntisym :: LE m n -> LE n m -> m :~: n on the fields p :: LE m1 n1 and
q :: LE n1 m1. Its sides are bare variables, which do not start a rewrite
(see Note [Rewrites from a variable]), so the rule cannot bind m and n by
matching. An argument that is a fixed variable of the scope binds them
instead: the type of the parameter matches the type of the variable. The
rule is then m1 :~: n1, as a hypothesis is, and it rewrites the goal
Succ m1 :~: Succ n1 to Refl.

A lemma from evidence, as bumpDeterm :: BumpFin c x y1 -> BumpFin c x y2 ->
y1 :~: y2, has the same problem. Each of its ordinary parameters that is not
an equality is a fixed variable of the scope with the same type constructor,
in each combination that matches.

An ordinary parameter of a lemma that is not an equality is also a child
proof. A parameter of a dependent function type, as the SubEq s1 s2 of
congSubst :: SubEq s1 s2 -> foreach (t :: UTerm m) -> substU s1 t :~: substU
s2 t, gets a Lambda or a variable of the scope with its type, and
substSingleAsCons b = congSubst singleAsConsAt b has a candidate. A
parameter of a data type, as the HasTerm t of renSubstW :: HasTerm t ->
renameU r t :~: substU (ren r) t, gets a derivation of a goal of another
type, as sw x for renameSubst sw (UVar x) = _. A child proof needs a binding
for each variable of its type, so a parameter whose variables only the
fixed variable binds, as the c and x of bumpDeterm, is a fixed variable
only. The induction hypothesis keeps its fixed variables for such a
parameter, as before.
-}

{- | The components that a derivation can use: each component of the
problem except the definition that holds the hole, which a derivation can
call only as the induction hypothesis.
-}
usableComponents :: Problem -> [Component]
usableComponents problem = case problemInduction problem of
    Just induction ->
        [ component
        | component <- problemComponents problem
        , componentName component /= componentName (inductionComponent induction)
        ]
    Nothing -> problemComponents problem

-- | The name of a dependent parameter.
parameterName :: Parameter -> Maybe Name
parameterName parameter = case parameter of
    Foreach name _ -> Just name
    Argument _ -> Nothing

{- | Whether the arguments of a call of a component are lexicographically
smaller than the clause's arguments, without the parameters of a dependent
function type. Such a parameter, as the hypothesis of congRename :: RenEq r1
r2 -> foreach (t :: UTerm m) -> ..., is a function with no structural order,
and its argument in a recursive call can be a new one (\x -> congExt eq x).
The order of the other arguments stays the same, so the order is
lexicographic in each call alike.
-}
decreasesOn :: Component -> [Maybe Index] -> [Index] -> Bool
decreasesOn component arguments clause =
    decreases
        [argument | (argument, parameter) <- zip arguments parameters, structural parameter]
        [old | (old, parameter) <- zip clause parameters, structural parameter]
  where
    parameters = componentParameters component <> repeat (Argument (TCon "" []))
    structural parameter = case parameter of
        Argument (TCon "foreach" _) -> False
        _ -> True

{- | Whether the arguments are lexicographically smaller than the clause's
arguments. An unknown argument (Nothing) is neither smaller nor equal.
-}
decreases :: [Maybe Index] -> [Index] -> Bool
decreases arguments = decreasesThrough (map (fmap (\argument -> (argument, False))) arguments)

{- | Whether the arguments are lexicographically smaller than the clause's
arguments, where an argument can be a field of its index term: a field of
the clause's argument, or of a term inside it, is smaller. See Note [Mutual
recursion].
-}
decreasesThrough :: [Maybe (Index, Bool)] -> [Index] -> Bool
decreasesThrough arguments clause = case (arguments, clause) of
    (Just (argument, field) : arguments', old : clause')
        | argument `strictSubtermOf` old -> True
        | argument == old -> field || decreasesThrough arguments' clause'
    _ -> False

{- | Whether a call of a definition that calls the definition of the hole is
smaller than the clause through each of its calls of the definition of the
hole. The values are the arguments of the call, in the order of its
parameters. See Note [Mutual recursion].
-}
smallerThrough :: [[Maybe (Int, Bool)]] -> [Maybe Index] -> [Index] -> Bool
smallerThrough calls values clause = not (null calls) && all through calls
  where
    through call =
        decreasesThrough
            [ do
                (position, field) <- slot
                value <- join (lookup position (zip [0 ..] values))
                pure (value, field)
            | slot <- call
            ]
            clause

{- Note [Mutual recursion]
~~~~~~~~~~~~~~~~~~~~~~~~~~
A proof can call a definition that calls the definition of the hole:

    toFromOne (X0 b) o = case o of OneX0 o' -> toFromDoubleOne b o'

where toFromDoubleOne b o calls toFromOne b o. GHC accepts such a call, and
it does not check that the recursion ends. So a call through another
definition is a candidate only when the host knows each call of the hole's
definition in that definition's body, as the parameter of the definition
that each argument is, or a field of it (Mutual), and when the definition
calls nothing else of the cycle. Then the call toFromDoubleOne b o' of the
hole gives the call toFromOne b o' through the body, and that call must be
lexicographically smaller than the clause, as a call of the induction
hypothesis must (Note [The induction hypothesis]). A field of an argument is
smaller than the argument. The host also checks that the definition calls
itself only with its parameters or their fields at the same positions, so
that its own recursion does not make the arguments larger. This is the
size-change principle (Lee, Jones, and Ben-Amram, POPL 2001) for cycles of
two definitions.
-}

-- | Whether an index term is inside another, through constructors.
strictSubtermOf :: Index -> Index -> Bool
strictSubtermOf term outer = case outer of
    ICon _ children -> any (\inner -> term == inner || term `strictSubtermOf` inner) children
    _ -> False

{- | The uses of a rule that conclude the equality of the two sides: the
direction and the bindings. One side of the conclusion matches its side of
the equality. When that leaves a variable of the other side without a
binding, the other side matches too, so that a variable that only the other
side has gets one. Then both sides of the use must have the normal forms of
the two sides. Each side can match first, because an instance of a side can
have a normal form that its pattern does not match: the right side
@plus (size xs) (size acc)@ of @lengthReverseOnto xs (x : acc)@ has the
normal form @plus (size xs) (Succ (size acc))@.
-}
usesAt :: Problem -> Rule -> (Index, Index) -> [(Direction, Substitution)]
usesAt problem rule (left, right) =
    nubOrd
        [ (direction, substitution)
        | (direction, patternLeft, patternRight) <-
            [(Forward, ruleLeft rule, ruleRight rule), (Backward, ruleRight rule, ruleLeft rule)]
        , matched <-
            matchBoth patternLeft left patternRight right <> matchBoth patternRight right patternLeft left
        , let substitution = bindFromTypes problem rule matched
        , usable problem rule substitution
        , instantiated problem patternLeft substitution == left
        , instantiated problem patternRight substitution == right
        ]
  where
    binders = ruleBinders rule
    matchBoth pattern term otherPattern otherTerm = case matchIndex binders emptySubstitution pattern term of
        Nothing -> []
        Just first
            | all (`Map.member` substitutionIndices first) (indexVariables otherPattern `Set.intersection` binders) -> [first]
            | otherwise -> maybe [] pure (matchIndex binders first otherPattern otherTerm)

{- | The rewrites of an index term by a rule: the direction, the bindings,
and the other side in normal form, for each use whose side matches the term.
A side that is a bare variable matches only when the other side is one too
and the rule has no ordinary parameter, toward the target. See Note
[Rewrites from a variable].
-}
rewritesBy :: Problem -> Rule -> Maybe Index -> Index -> [(Direction, Substitution, Index)]
rewritesBy problem rule target term =
    [ (direction, substitution, instantiated problem other substitution)
    | (direction, side, other) <- [(Forward, ruleLeft rule, ruleRight rule), (Backward, ruleRight rule, ruleLeft rule)]
    , not (bareVariable side) || (bareVariable other && null (ruleProofs rule) && isJust target && target /= Just term)
    , Just matched <- [matchIndex (ruleBinders rule) emptySubstitution side term]
    , completed <- complete matched other
    , let substitution = bindFromTypes problem rule completed
    , all (`Map.member` substitutionIndices substitution) (indexVariables other `Set.intersection` ruleBinders rule)
    , usable problem rule substitution
    , instantiated problem side substitution == term
    ]
  where
    bareVariable side = case side of
        IVar variable -> variable `Set.member` ruleBinders rule
        _ -> False
    -- See Note [Rewrites towards the right side] and Note [Bindings from
    -- proofs].
    complete matched other
        | Set.null (unboundIn matched other) = [matched]
        | Just found <- target >>= matchIndex (ruleBinders rule) matched other = [found]
        | otherwise = [matched | isNothing target] <> proofBindings problem rule (unboundIn matched other) matched
    unboundIn substitution other =
        Set.filter (`Map.notMember` substitutionIndices substitution) (indexVariables other `Set.intersection` ruleBinders rule)

{- Note [Bindings from proofs]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A variable of a rule can be one that only the proof of an ordinary parameter
fixes. At the goal ULam (substU (extsU ids) b) :~: ULam b of subId (ULam b)
= _ in PLFH, the rule

    congSubst :: SubEq s1 s2 -> foreach (t :: UTerm m) -> substU s1 t :~: substU s2 t

rewrites substU (extsU ids) b with s1 := extsU ids and t := b, and neither
the match nor the right side of the goal binds s2. The parameter has the
type SubEq (extsU ids) s2, that is foreach (x :: Fin m) -> extsU ids x :~:
s2 x, and the lemma

    extsIds :: SubEq (extsU ids) ids

has the type foreach (x :: Fin ('Succ m)) -> extsU ids x :~: ids x. The
match of the two types binds s2 := ids. So when a rewrite leaves a variable
without a binding, the type of each ordinary parameter that has the variable
matches the type of each component with only dependent parameters, each
local variable, and each hypothesis, and each match gives the variable a
binding. Only a parameter of a dependent function type counts, as SubEq s1
s2: an equality parameter matches the result of every lemma, and the search
of powTimes m n (Succ k) = _ in PLFH ran out of memory. The types match
before their normal forms: the normal form of ids x is 'UVar x, which no
longer names ids. A binding that names a variable of the component does not
count. The search then proves the parameter as usual, with the binding. This is the first step of the search of Idris 2, where a
later argument solves an earlier one, with a proof of one use.
-}

{- | The bindings of variables of a rule that only the proofs of its ordinary
parameters fix. See Note [Bindings from proofs].
-}
proofBindings :: Problem -> Rule -> Set Name -> Substitution -> [Substitution]
proofBindings problem rule unbound substitution =
    nubOrd
        [ substitution{substitutionIndices = substitutionIndices substitution <> fixed}
        | proof <- ruleProofs rule
        , let wanted = substituteType substitution proof
        , TCon "foreach" _ <- [wanted]
        , not (Set.disjoint unbound (typeIndexVariables wanted))
        , (own, candidate) <- candidates
        , Just found <- [matchProof wanted candidate]
        , let fixed = Map.map constant (Map.restrictKeys (substitutionIndices found) unbound)
        , not (Map.null fixed)
        , all (Set.disjoint own . indexVariables) fixed
        ]
  where
    flexible = Set.union unbound (Set.filter (`Map.notMember` substitutionTypes substitution) (ruleTypeVariables rule))
    candidates =
        [ ( Set.fromList (componentTypeVariables component <> [name | Foreach name _ <- componentParameters component])
          , (componentParameters component, componentResult component)
          )
        | component <- usableComponents problem
        , all isForeach (componentParameters component)
        ]
            <> [(Set.empty, ([], typ)) | (_, typ) <- Map.toList (problemScope problem) <> problemHypotheses problem]
    isForeach parameter = case parameter of
        Foreach _ _ -> True
        Argument _ -> False
    -- The binders of the wanted type name the dependent parameters of the
    -- component.
    matchProof wanted (parameters, result) = case (wanted, parameters) of
        (TCon "foreach" [TIndex (IVar binder), _, body], Foreach name _ : rest) ->
            let renamed = substituteType (Substitution (Map.singleton name (IVar binder)) Map.empty)
             in matchProof body ([Foreach name' (renamed typ) | Foreach name' typ <- rest], renamed result)
        (_, []) -> matchType flexible emptySubstitution wanted result
        _ -> Nothing
    -- A function of the module as a value is a call with no arguments, as
    -- the ids of extsU ids.
    constant value = case value of
        IVar name
            | name `Map.member` problemEquations problem || name `Map.member` problemSchemes problem -> ICall name []
        _ -> value

{- Note [Rewrites towards the right side]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A rewrite matches one side of a rule against a subterm of the left side of
the goal, and the other side of the rule replaces it. A variable of the rule
that only the other side has gets no binding from the match: the induction
hypothesis of congRename :: RenEq r1 r2 -> foreach (t :: UTerm m) ->
renameU r1 t :~: renameU r2 t at the goal

    ULam (renameU (extU r1) b) :~: ULam (renameU (extU r2) b)

binds r1 and t from renameU (extU r1) b, and not r2. The proof of its
hypothesis (\x -> congExt eq x) fixes r2 only later. So the other side
matches the subterm of the right side of the goal at the same position,
when the right side has one: there it binds r2 := extU r2. A rewrite whose
other side still has a variable with no binding does not happen, as before.
-}

{- | The bindings of a use of a rule with the bindings that the types of its
dependent bindings give: a variable of the rule that only the type of a
dependent parameter has, as the m of the induction hypothesis of
congRename :: RenEq r1 r2 -> foreach (t :: UTerm m) -> ... for the binding
t := b with b :: UTerm ('Succ m), binds to the index of the type of the
binding (m := 'Succ m). A type that does not match leaves the bindings, and
the check of the typed bindings decides (Note [Typed bindings]).
-}
bindFromTypes :: Problem -> Rule -> Substitution -> Substitution
bindFromTypes problem rule substitution0 = foldl bindOne substitution0 (ruleTypes rule)
  where
    bindOne substitution (binder, declared) = fromMaybe substitution $ do
        value <- Map.lookup binder (substitutionIndices substitution)
        (_, actual) <- indexType problem binder Map.empty value
        matchType (ruleBinders rule) substitution declared (normalType (problemEquations problem) actual)

{- Note [Rewrites from a variable]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A Rewrite step rewrites a subterm of the left side. A side of an
equation that is a bare variable, as the right side `m` of
`plusZero :: foreach (m :: Nat) -> plus m 'Zero :~: m`, matches each subterm
of its type. A rewrite from it makes each subterm `t` into `plus t 'Zero`:
a detour that the shortest proofs do not take, and the most states of the
automaton. So a rewrite does not start from a bare variable, as a trigger of
E-matching in an SMT solver does not. A use of the equation that concludes
the goal itself still matches both sides at once ('usesAt').

A rule whose two sides are bare variables and that has no ordinary
parameter, as the proof irrelevance

    canIrr :: foreach (c1 c2 :: Can b) -> c1 :~: c2

rewrites a subterm to the subterm of the right side of the goal at the same
position, and nothing else. The types of the bindings decide whether it
applies (Note [Typed bindings]). A rule with an ordinary parameter, as
leAntisym :: LE m n -> LE n m -> m :~: n, does not: each of its rewrites
adds the proofs of its parameters to the search, and mulDistribL (Succ m) n
p = _ of dependent-base took ten times longer and lost its fit. So canBinEq c1 c2 Refl = _, with the goal
Pair b1 c1 :~: Pair b1 c2, gets case canIrr c1 c2 of Refl -> Refl.
-}

-- | A side of a rule under the bindings, in normal form.
instantiated :: Problem -> Index -> Substitution -> Index
instantiated problem side substitution =
    normalForm (problemEquations problem) (substituteIndex (substitutionIndices substitution) side)

{- | Whether the bindings of a use of a rule are complete, allowed, and typed:
each dependent argument and each variable of the proof parameters has a
binding, the rule's condition holds, and each binding has the type of its
parameter. See Note [Typed bindings].
-}
usable :: Problem -> Rule -> Substitution -> Bool
usable problem rule substitution =
    all (`Map.member` substitutionIndices substitution) needed
        && all
            (termOfScope problem)
            [value | name <- ruleArguments rule, Just value <- [Map.lookup name (substitutionIndices substitution)]]
        && ruleAllowed rule substitution
        && typedBindings problem (ruleTypeVariables rule) (ruleTypes rule) substitution
  where
    needed =
        Set.fromList (ruleArguments rule)
            <> (Set.unions (map typeIndexVariables (ruleProofs rule)) `Set.intersection` ruleBinders rule)

{- | Whether an index term is a term that a candidate can write: each
variable is a variable of the scope, and each call is of a variable of the
scope or of a function with equations or a scheme. An index variable of a
type that is not a term, as the @p@ of @plusMonoR :: foreach (n :: Nat) ->
LE p q -> ...@, is not one.
-}
termOfScope :: Problem -> Index -> Bool
termOfScope problem index = case index of
    IVar name -> name `Map.member` problemScope problem
    ICon _ arguments -> all (termOfScope problem) arguments
    ICall function arguments ->
        ( function `Map.member` problemScope problem
            || function `Map.member` problemEquations problem
            || function `Map.member` problemSchemes problem
        )
            && all (termOfScope problem) arguments

{- | Whether the bindings of dependent parameters have the parameters' types,
with the given type variables flexible. See Note [Typed bindings].
-}
typedBindings :: Problem -> Set Name -> [(Name, Type)] -> Substitution -> Bool
typedBindings problem typeVariables parameters substitution = isJust (foldM check Map.empty parameters)
  where
    equations = problemEquations problem
    flexible = Substitution Map.empty (Map.fromList [(name, TVar ("?rule." <> name)) | name <- Set.toList typeVariables])
    check unifier (binder, declared) = case Map.lookup binder (substitutionIndices substitution) of
        Nothing -> Just unifier
        Just value -> case indexType problem binder unifier value of
            Nothing -> Just unifier
            Just (unifier1, actual) ->
                unifyTypes unifier1 (normalType equations (substituteType flexible (substituteType substitution declared))) actual

{- Note [Typed bindings]
~~~~~~~~~~~~~~~~~~~~~~~~
A binding of a dependent parameter must have the parameter's type. Without
this check the right side `m` of `plusZero :: foreach (m :: Nat) -> plus m
'Zero :~: m` matches every term, also a list.

The type of an index term comes from the schemes of its constructors and
functions and from the types of the variables in scope. Each use of a scheme
gets fresh flexible type variables, whose names start with `?`. The type
variables of a rule are flexible too, and the type variables of the scope
are rigid. The check unifies the declared types of all the parameters of a
use with the types of their bindings, so two parameters `xs :: [a]` and
`ys :: [a]` need lists of one element type.

A binding whose type the schemes and the scope do not give passes the
check: GHC checks each candidate. Two index terms inside types unify without
a comparison, for the same reason.
-}

{- | The type of an index term under a unifier, with fresh flexible type
variables that start with the prefix. See Note [Typed bindings].
-}
indexType :: Problem -> Name -> Map Name Type -> Index -> Maybe (Map Name Type, Type)
indexType problem = go
  where
    go place unifier index = case index of
        IVar variable -> (unifier,) <$> Map.lookup variable (problemScope problem)
        ICon name arguments -> scheme place unifier name arguments
        ICall name arguments -> case Map.lookup name (problemScope problem) of
            Just typ -> apply place unifier typ arguments
            Nothing -> scheme place unifier name arguments
    scheme place unifier name arguments = do
        Scheme variables argumentTypes result <- Map.lookup name (problemSchemes problem)
        let fresh = Substitution Map.empty (Map.fromList [(variable, TVar ("?" <> place <> "." <> variable)) | variable <- variables])
            withFresh = substituteType fresh
        apply place unifier (foldr (functionType . withFresh) (withFresh result) argumentTypes) arguments
    apply place unifier typ arguments = foldM (applyOne place) (unifier, typ) (zip [0 :: Int ..] arguments)
    applyOne place (unifier, function) (position, argument) = case resolve unifier function of
        TCon "->" [parameter, result] -> do
            (unifier1, actual) <- go (place <> "." <> Text.pack (show position)) unifier argument
            unifier2 <- unifyTypes unifier1 parameter actual
            pure (unifier2, result)
        _ -> Nothing

-- | The function type from the first type to the second.
functionType :: Type -> Type -> Type
functionType argument result = TCon "->" [argument, result]

{- | The applications of a value of a type: with no arguments, and then with
each argument of its function type in turn, and the type of the result.
-}
applicationsOf :: Type -> [([Type], Type)]
applicationsOf typ =
    ([], typ) : case typ of
        TCon "->" [argument, result] -> [(argument : arguments, result') | (arguments, result') <- applicationsOf result]
        _ -> []

-- | Whether a type variable is flexible. See Note [Typed bindings].
flexibleVariable :: Name -> Bool
flexibleVariable = Text.isPrefixOf "?"

-- | A type with the bindings of its flexible variables at its root.
resolve :: Map Name Type -> Type -> Type
resolve unifier typ = case typ of
    TVar variable | Just bound <- Map.lookup variable unifier -> resolve unifier bound
    _ -> typ

-- | Unify two types: bind their flexible variables. See Note [Typed bindings].
unifyTypes :: Map Name Type -> Type -> Type -> Maybe (Map Name Type)
unifyTypes unifier left right = case (resolve unifier left, resolve unifier right) of
    (TVar variable, TVar variable') | variable == variable' -> Just unifier
    (TVar variable, other) | flexibleVariable variable -> bind variable other
    (other, TVar variable) | flexibleVariable variable -> bind variable other
    (TCon constructor arguments, TCon constructor' arguments')
        | constructor == constructor' && length arguments == length arguments' ->
            foldM (\current (argument, argument') -> unifyTypes current argument argument') unifier (zip arguments arguments')
    (TIndex _, TIndex _) -> Just unifier
    _ -> Nothing
  where
    bind variable other
        | variable `Set.member` flexibleIn other = Nothing
        | otherwise = Just (Map.insert variable other unifier)
    flexibleIn typ = case resolve unifier typ of
        TVar variable
            | flexibleVariable variable -> Set.singleton variable
            | otherwise -> Set.empty
        TCon _ arguments -> Set.unions (map flexibleIn arguments)
        TIndex _ -> Set.empty

{- Note [Building in rounds]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The table grows by depth: a round expands each state of the frontier, the
states that the last round named and that have no transitions yet. After a
round, the automaton has the expanded states and the frontier with no
transitions, and its cheapest derivation of the goal has a cost.

A derivation of cost c has a depth of at most c + 1, because only its Refl
costs nothing, and its states are at most c transitions from the goal. So
after d rounds the automaton has each derivation of cost d - 1 or less. When
the cheapest derivation costs d - 1 or less, no derivation is cheaper, and
the construction stops. Without the
stop, the step case of plusAssoc expanded 1884 states for a derivation of
size 2.

'limitStates' bounds the expanded states. A round expands only as many
states as the limit leaves, and the search is then truncated.
-}

{- Note [Goals of other types]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A state of a type that is not an equality, as `LE ('Succ m) ('Succ n)` or
`Vec a ('Succ n)`, has a transition for each variable of the scope with the
type, or with a function type whose result after some arguments is the type
(`neq :: Not (m :~: n)` for the state Void, with a child for each argument),
and for each use of a component (a constructor, a function, or a lemma) or
of the induction hypothesis whose result type is the type:

  * The result type matches the state's type. A part of the result that is
    a call, as the `plus m n` of `vappend :: Vec a m -> Vec a n -> Vec a
    (plus m n)`, does not match a part of another form syntactically, so it
    binds nothing then.
  * A variable that the result does not bind gets a binding from a variable
    of the scope whose type matches the type of an ordinary parameter. So
    `vappend xs ys` with `xs :: Vec a k` binds `m` to `k`.
  * Then the result type under the bindings must have the normal form of
    the state's type, each dependent binding must have its type (Note
    [Typed bindings]), and the type of each ordinary parameter is a child
    state.

The rendering of such a derivation is the application of each use to its
arguments, in the order of the parameters.
-}

{- | The automaton of the derivations of a goal, from the goal's type in
normal form, with the number of states that it expanded and whether the
limit of states stopped the expansion. See Note [Equality states], Note
[Goals of other types], and Note [Building in rounds].
-}
goalAutomaton :: Limits -> Problem -> Type -> (FTA.PlainFTA Type Step, Int, Bool)
goalAutomaton limits problem root = rounds 0 Map.empty [root]
  where
    equations = problemEquations problem
    rules = problemRules problem
    bound = limitSlack limits + maximum (0 : map indexSize (typeIndices root))
    rounds depth table frontier
        | null frontier = (automaton table [], Map.size table, False)
        | Map.size table >= limitStates limits = (automaton table frontier, Map.size table, True)
        | otherwise =
            let (now, later) = splitAt (limitStates limits - Map.size table) frontier
                expanded = [(state, transitions state) | state <- now]
                table' = Map.union table (Map.fromList expanded)
                next =
                    nubOrd $
                        later
                            <> [ child
                               | (_, outgoing) <- expanded
                               , FTA.Transition _ children _ <- outgoing
                               , child <- children
                               , child `Map.notMember` table'
                               ]
                built = automaton table' next
             in case cheapest built of
                    Just cost | cost <= depth -> (built, Map.size table', False)
                    _ -> rounds (depth + 1) table' next
    automaton table frontier =
        either
            (error . ("goalAutomaton: " <>) . show)
            id
            (FTA.mkFTA root (Map.toList table <> [(state, []) | state <- frontier, state `Map.notMember` table]))
    cheapest built = fst <$> listToMaybe (FTA.termsByCost derivationCost built)
    transition step children = FTA.Transition step children noConstraint
    transitions state = case equalitySides state of
        Just sides -> equalityTransitions sides
        Nothing -> otherTransitions state
    equalityTransitions (left, right)
        | left == right = [transition Refl []]
        | otherwise =
            eliminations
                <> contradictions (equalityType left right)
                <> [ transition (Use (ruleSource rule) (useName rule substitution) (arguments rule substitution) direction) proofs
                   | rule <- rules
                   , (direction, substitution) <- usesAt problem rule (left, right)
                   , let proofs = map (proofState substitution) (ruleProofs rule)
                   ]
                <> [ transition
                        (Rewrite left path (ruleSource rule) (useName rule substitution) (arguments rule substitution) direction)
                        (proofs <> [equalityType left' right])
                   | (subterm, path, replace) <- subterms left
                   , rule <- rules
                   , (direction, substitution, other) <- rewritesBy problem rule (indexAt path right) subterm
                   , let proofs = map (proofState substitution) (ruleProofs rule)
                   , let left' = normalForm equations (replace other)
                   , left' /= left
                   , indexSize left' <= bound
                   ]
    -- See Note [Goals of other types].
    otherTransitions state =
        [ transition (Use Local name (map (const Child) inputs) Forward) inputs
        | (name, typ) <- Map.toList (problemScope problem)
        , (inputs, result) <- applicationsOf (normalType equations typ)
        , result == state
        ]
            -- See Note [Absurd arguments].
            <> [transition Absurd [] | TCon "->" [argument, _] <- [state], uninhabited problem argument]
            <> eliminations
            <> contradictions state
            -- See Note [Matches on Refl].
            <> [ transition (Intro body) []
               | TCon "->" [TCon ":~:" [TIndex left, TIndex right], result] <- [state]
               , left /= right
               , limitStates limits >= 100
               , Just problem' <- [matchOnRefl problem left right result]
               , body <- take 2 (derivations limits{limitStates = limitStates limits `div` 4} problem')
               ]
            -- See Note [Lambdas].
            <> [ lambda'
               | Just (binder, argument, result) <- [functionParts state]
               , state /= normalType equations (problemGoal problem)
               , isNothing (equalitySides argument)
               , not (uninhabited problem argument)
               , limitStates limits >= 100
               , let (names, problem') = lambdaProblem problem binder argument result
                     inner = limits{limitStates = limitStates limits `div` 4}
                     bodies = take 2 (derivations inner problem')
               , lambda' <- case (bodies, names) of
                    ([], [name])
                        | uninhabited problem result ->
                            [transition (LambdaSplit name split) [] | split <- take 2 (splitsOn inner name problem')]
                    _ -> [transition (Lambda names body) [] | body <- bodies]
               ]
            <> [ transition (Use Lemma (componentUseName component substitution) (applied component substitution) Forward) children
               | component <- usableComponents problem
               , isNothing (equalitySides (componentResult component))
               , substitution <- applications component state
               , Just children <- [traverse (childState component substitution) [typ | Argument typ <- componentParameters component]]
               ]
            <> [ transition
                    (Transport (ruleSource rule) (useName rule substitution) (arguments rule substitution) direction)
                    (proofs <> [state'])
               | (subterm, replace) <- typeSubterms state
               , rule <- rules
               , (direction, substitution, other) <- rewritesBy problem rule Nothing subterm
               , let proofs = map (proofState substitution) (ruleProofs rule)
               , let state' = normalType equations (replace other)
               , state' /= state
               , all ((<= bound) . indexSize) (typeIndices state')
               ]
            <> [ transition
                    (Use InductionHypothesis (componentUseName component substitution) choice Forward)
                    children
               | Just (Induction component clause _) <- [problemInduction problem]
               , isNothing (equalitySides (componentResult component))
               , substitution <- applications component state
               , choice <- inductionChoices component substitution clause
               , decreasesOn component (map known choice) clause
               , Just children <-
                    [ traverse
                        (childState component substitution)
                        [typ | (Argument typ, Child) <- zip (componentParameters component) choice]
                    ]
               ]
            -- See Note [Mutual recursion].
            <> [ transition (Use InductionHypothesis (componentName component) choice Forward) children
               | Just (Induction _ clause mutuals) <- [problemInduction problem]
               , Mutual component calls <- mutuals
               , isNothing (equalitySides (componentResult component))
               , substitution <- applications component state
               , choice <- mutualChoices component substitution
               , smallerThrough calls (map known choice) clause
               , Just children <-
                    [ traverse
                        (childState component substitution)
                        [typ | (Argument typ, Child) <- zip (componentParameters component) choice]
                    ]
               ]
    -- A variable or a hypothesis whose type has no value proves every
    -- state. See Note [Absurd arguments].
    eliminations =
        [ transition (Eliminate name) []
        | (name, typ) <- Map.toList (problemScope problem) <> problemHypotheses problem
        , uninhabited problem typ
        ]
    -- A call whose result type has no value proves every other state.
    contradictions state = [transition Contradiction [empty] | empty <- emptyResults, empty /= state]
    -- The result types with no value and no variables of the components and
    -- of the functions of the scope.
    emptyResults =
        nubOrd
            [ result
            | result <-
                map (normalType equations . componentResult) (usableComponents problem)
                    <> [result | (_, typ) <- Map.toList (problemScope problem), (_ : _, result) <- applicationsOf (normalType equations typ)]
            , Set.null (typeIndexVariables result <> typeVariablesOf result)
            , uninhabited problem result
            ]
    -- An ordinary argument of the induction hypothesis is a child, or a
    -- variable of the scope that is the clause's argument or inside it. See
    -- Note [The induction hypothesis].
    inductionChoices component substitution clause =
        sequence
            [ case parameter of
                Foreach name _ -> [Given (Map.findWithDefault (IVar name) name (substitutionIndices substitution))]
                Argument typ ->
                    Child
                        : [ Given (IVar name)
                          | (name, scoped) <- Map.toList (problemScope problem)
                          , IVar name == old || IVar name `strictSubtermOf` old
                          , normalType equations scoped == normalType equations (substituteType substitution typ)
                          ]
            | (parameter, old) <- zip (componentParameters component) (clause <> repeat (IVar ""))
            ]
    -- An ordinary argument of a mutual call is a child, or a variable of
    -- the scope of its type.
    mutualChoices component substitution =
        sequence
            [ case parameter of
                Foreach name _ -> [Given (Map.findWithDefault (IVar name) name (substitutionIndices substitution))]
                Argument typ ->
                    Child
                        : [ Given (IVar name)
                          | (name, scoped) <- Map.toList (problemScope problem)
                          , normalType equations scoped == normalType equations (substituteType substitution typ)
                          ]
            | parameter <- componentParameters component
            ]
    known argument = case argument of
        Given index -> Just index
        Child -> Nothing
    binders component = Set.fromList ([name | Foreach name _ <- componentParameters component] <> componentTypeVariables component)
    applications component state =
        [ substitution
        | Just matched <- [matchTypeLoosely (binders component) emptySubstitution (componentResult component) state]
        , fromScope <- foldM (bindFromScope component) matched [typ | Argument typ <- componentParameters component]
        , fromEqualities <- foldM (bindFromEquality component) fromScope [typ | Argument typ <- componentParameters component]
        , substitution <-
            foldM (bindWitness component) fromEqualities [(name, typ) | Foreach name typ <- componentParameters component]
        , normalType equations (substituteType substitution (componentResult component)) == state
        , typedBindings
            problem
            (Set.fromList (componentTypeVariables component))
            [(name, typ) | Foreach name typ <- componentParameters component]
            substitution
        , all (`Map.member` substitutionIndices substitution) [name | Foreach name _ <- componentParameters component]
        , all
            (termOfScope problem)
            [ value
            | Foreach name _ <- componentParameters component
            , Just value <- [Map.lookup name (substitutionIndices substitution)]
            ]
        ]
    -- A parameter type with a variable that has no binding takes the
    -- bindings of each variable of the scope whose type matches it. With no
    -- such variable, a dependent parameter can still be a witness.
    bindFromScope component substitution typ
        | Set.null (unbound component substitution typ) = [substitution]
        | otherwise =
            case nubOrd
                [ bound'
                | (_, scoped) <- Map.toList (problemScope problem)
                , Just bound' <- [matchTypeLoosely (binders component) substitution typ (normalType equations scoped)]
                ] of
                [] -> [substitution]
                found -> found
    -- A parameter of an equality type binds a variable that only one side
    -- has to the other side, as Refl proves it. See Note [Witnesses].
    bindFromEquality component substitution typ
        | Just (left, right) <- equalitySides (normalType equations (substituteType substitution typ)) =
            case mapMaybe
                (\(pattern, term) -> matchIndex (unboundIn pattern) substitution pattern term)
                [ (side, other)
                | (side, other) <- [(left, right), (right, left)]
                , not (Set.null (unboundIn side))
                , Set.null (unboundIn other)
                ] of
                [] -> [substitution]
                found -> found
        | otherwise = [substitution]
      where
        unboundIn index = unbound component substitution (TIndex index)
    -- See Note [Witnesses].
    bindWitness component substitution (name, typ)
        | name `Map.member` substitutionIndices substitution = [substitution]
        | otherwise =
            [ substitution{substitutionIndices = Map.insert name witness (substitutionIndices substitution)}
            | witness <-
                map IVar (Map.keys (problemScope problem))
                    <> [ICall function [] | TCon "->" _ <- [typ], function <- Map.keys (problemSchemes problem)]
                    <> [built | name `Set.notMember` typeIndexVariables (componentResult component), built <- builtWitnesses]
            ]
    -- The constructors with no argument, and the applications of a function
    -- or a constructor with one argument to a variable of the scope, each one
    -- with a type: the witnesses of a parameter that the result type does not
    -- name. See Note [Witnesses].
    builtWitnesses =
        filter
            (isJust . indexType problem "witness" Map.empty)
            ( [ICon name [] | (name, Scheme _ [] _) <- Map.toList (problemSchemes problem), name `Set.member` constructors]
                <> [ if name `Set.member` constructors then ICon name [IVar variable] else ICall name [IVar variable]
                   | name <- unary
                   , variable <- Map.keys (problemScope problem)
                   ]
            )
    unary =
        [name | (name, TCon "->" [_, result]) <- Map.toList (problemScope problem), not (isFunction result)]
            <> [name | (name, Scheme _ [_] _) <- Map.toList (problemSchemes problem)]
    isFunction typ = case typ of
        TCon "->" _ -> True
        _ -> False
    constructors = Set.fromList (concat (Map.elems (problemDatatypes problem)))
    unbound component substitution typ =
        Set.filter
            (\name -> name `Map.notMember` substitutionIndices substitution && name `Map.notMember` substitutionTypes substitution)
            (Set.intersection (binders component) (typeIndexVariables typ <> typeVariablesOf typ))
    childState component substitution typ
        | Set.null (unbound component substitution typ) = Just (normalType equations (substituteType substitution typ))
        | otherwise = Nothing
    applied component substitution =
        [ maybe
            Child
            (\name -> Given (Map.findWithDefault (IVar name) name (substitutionIndices substitution)))
            (parameterName parameter)
        | parameter <- componentParameters component
        ]
    arguments rule substitution =
        [ case slot of
            Dependent name -> Given (Map.findWithDefault (IVar name) name (substitutionIndices substitution))
            Fixed index -> Given index
            Ordinary -> Child
        | slot <- ruleShape rule
        ]
    -- The state of an ordinary parameter of a rule: an equality, a dependent
    -- function type (a Lambda proves it), or a goal of another type. See
    -- Note [Bindings from fixed arguments].
    proofState substitution typ = normalType equations (substituteType substitution typ)

{- Note [Witnesses]
~~~~~~~~~~~~~~~~~~~
A constructor of a dependent pair has a dependent parameter that its result
does not bind, the witness:

    Pair :: foreach (x :: a) -> b x -> Sigma a b

When neither the result nor a variable of the scope for an ordinary
parameter binds the witness, the use takes each variable of the scope as the
witness, and the check of the typed bindings (Note [Typed bindings]) keeps
the variables of its type. So composeSigma g f x = _ gets g (Pair x (f x)).
A witness of a function type can also be a function or a constructor with a
scheme, as the swapEither of

    MkIso :: foreach (to :: a -> b) -> foreach (from :: b -> a)
          -> (foreach (x :: a) -> from (to x) :~: x)
          -> (foreach (y :: b) -> to (from y) :~: y) -> Iso a b
    sumCommIso = MkIso swapEither swapEither swapEitherInvolutive swapEitherInvolutive

The check of the typed bindings keeps the functions of the witness's type,
and the bindings make the types of the later parameters.

A parameter of an equality type whose one side has a witness and whose
other side has no variable without a binding binds the witness by matching
the side against the other side, as Refl proves it:

    plusExists m n = Pair (plus m n) Refl    for Sigma Nat (\k -> plus m n :~: k)

A witness of a parameter that the result type does not name can also be a
constructor with no argument, or a function or a constructor with one
argument applied to a variable of the scope, when the schemes and the scope
give the term a type, as the f x of

    mapSigma f g (Pair x px) = Pair (f x) (g x px)

A larger term is not a witness. The result type of fromListVec :: foreach
(xs :: [a]) -> Vec a (size xs) names xs, so fromListVec [] is not a use for
a goal Vec a 'Zero: VNil proves it.

The VNil of splitAtAppendVec Zero xs = Pair VNil (Pair xs Refl) and the
size xs of packListVec xs = Pair (size xs) (fromListVec xs) are witnesses
too, but the search does not find these proofs. Each goal is a some type,
whose lambda is a family with an equation that gives a type, as Vec a n for
SomeVec. The host translates no such equation (an index term has no type
constructor), so the type of the second argument of Pair does not reduce.
-}

{- Note [Type arguments of a use]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC cannot always infer the type arguments of a use of a component or of the
induction hypothesis. It depends on where the type of the component has the
type variable:

  * Directly, as the m of congSucc :: m :~: n -> 'Succ m :~: 'Succ n: GHC
    infers every binding, also a call (congSucc (minSizeSelf m)).
  * Only as the head of a call, as the r1 of

        congRename :: forall m n (r1 :: Rename m n) (r2 :: Rename m n).
                      RenEq r1 r2 -> foreach (t :: UTerm m) -> renameU r1 t :~: renameU r2 t

    (RenEq r1 r2 is foreach (x :: Fin m) -> r1 x :~: r2 x): GHC infers a
    binding to a variable from eq :: RenEq r1 r2, but not always a binding
    to a call.
    The recursive call of congRename eq (ULam b) = _ binds r1 := extU r1, and
    GHC does not solve r1' x ~ extU r1 x.
  * Only inside the arguments of calls, as the r of

        extsRen :: forall m n (r :: Rename m n).
                   foreach (x :: Fin ('Succ m)) -> extsU (ren r) x :~: ren (extU r) x

    GHC infers no binding. Neither does it for a type variable that the
    type has only inside a section of the equality (Note [Sections of the
    equality]), as the y of f :: forall y. Elem y (x : xs) -> p y in
    tabulateAll (x : xs) f = _: GHC rejects f (Here Refl), and accepts
    f @x (Here Refl).

A use as the scrutinee of a case, as the induction hypothesis of
membershipRoundTrip (There r) = _ in PLFH,

    membershipRoundTrip :: forall p (d :: p x). foreach (r :: In x xs) ->
        anyToWitness (witnessToAny (MkAnyWitness r d)) :~: MkAnyWitness r d

has no expected type, so GHC infers no variable that only the result type
has: it rejects case membershipRoundTrip r of Refl -> Refl, and accepts
case membershipRoundTrip @_ @d r of Refl -> Refl. So for a component with
parameters and an equality as its result, only the types of the parameters
count. A constructor, as FZ :: Fin ('Succ n), or Refl, is no scrutinee, and
its expected type gives GHC the variables of its result.

So a type variable needs a type application when its binding is a call and
the type has the variable only as the head of a call or inside the
arguments of calls, or when it has another binding and the type has the
variable only inside the arguments of calls. A use gets type applications in the order of
componentTypeArguments, up to the last variable that needs one. Such a
variable gets its binding in full, and another variable gets a wildcard:
congRename @_ @_ @(extU r1) @(extU r2) (\x -> congExt eq x) b and
extsRen @_ @_ @r x. The host gives the type variables in the order of the
signature: for the induction hypothesis, the type of the definition can be
its monomorphic one.
-}

-- | Where the type of a component has a type variable. See Note [Type arguments of a use].
data Occurrence
    = -- | Only inside the arguments of calls, or nowhere.
      Inside
    | -- | As the head of a call, and not directly.
      Head
    | -- | Outside the arguments of calls.
      Directly
    deriving (Eq, Ord, Show)

{- | The type variables of a component that a type application gives, in
order, with where the type of the component has them. See Note [Type
arguments of a use].
-}
typeArgumentsOf :: Component -> [(Name, Occurrence)]
typeArgumentsOf component =
    [(name, Map.findWithDefault Inside name occurrences) | name <- componentTypeArguments component]
  where
    occurrences = Map.unionsWith max (map inType (counted <> map parameterType (componentParameters component)))
    -- The result of a lemma does not count: a use as the scrutinee of a case
    -- has no expected type. See Note [Type arguments of a use].
    counted
        | isJust (equalitySides (componentResult component)) && not (null (componentParameters component)) = []
        | otherwise = [componentResult component]
    inType typ = case typ of
        TCon _ arguments -> Map.unionsWith max (map inType arguments)
        TVar name -> Map.singleton name Directly
        TIndex index -> inIndex index
    inIndex index = case index of
        IVar name -> Map.singleton name Directly
        -- GHC infers no variable of a section of the equality.
        ICon ":~:" [_] -> Map.empty
        ICon _ arguments -> Map.unionsWith max (map inIndex arguments)
        ICall function _ -> Map.singleton function Head

-- | The name of a use of a rule, with type applications. See Note [Type arguments of a use].
useName :: Rule -> Substitution -> Name
useName rule = typeApplied (ruleName rule) (ruleTypeArguments rule)

-- | The name of a use of a component, with type applications. See Note [Type arguments of a use].
componentUseName :: Component -> Substitution -> Name
componentUseName component = typeApplied (componentName component) (typeArgumentsOf component)

{- | A name with type applications for the given type variables, up to the
last one that needs one: its binding, or a wildcard. See Note [Type
arguments of a use].
-}
typeApplied :: Name -> [(Name, Occurrence)] -> Substitution -> Name
typeApplied name variables substitution =
    case [position | (position, argument) <- zip [0 :: Int ..] arguments, needed argument] of
        [] -> name
        positions -> Text.unwords (name : map application (take (maximum positions + 1) arguments))
  where
    arguments = [(Map.lookup variable (substitutionIndices substitution), occurrence) | (variable, occurrence) <- variables]
    needed (binding, occurrence) = case binding of
        -- A binder of a type (%k) has no name in the source.
        Just value | any ("%" `Text.isPrefixOf`) (indexVariables value) -> False
        Just (ICall _ _) -> occurrence /= Directly
        Just _ -> occurrence == Inside
        Nothing -> False
    application argument = case argument of
        (Just value, _) | needed argument -> "@" <> renderIndexAt 11 value
        _ -> "@_"

{- Note [Transport]
~~~~~~~~~~~~~~~~~~~~
A goal that is not an equality can need an equation for its indices: a
vector `v :: Vec a n` fits the goal `Vec a (plus n 'Zero)` only through
`plusZero n`. A Transport step uses an equation at an index term of the goal,
as a Rewrite step does at an equality, and its child is the goal with the
other side of the equation in place. It is written as a match on the use:

    case plusZero n of Refl -> v

The match gives GHC the equation as a given, so the child's type fits the
goal. The same rules as for Rewrite apply: a side that is a bare variable
does not start one, and the new index terms are no larger than the largest
of the goal plus a slack.
-}

-- | Each subterm of the index terms of a type, with a function that replaces it.
typeSubterms :: Type -> [(Index, Index -> Type)]
typeSubterms typ = case typ of
    TCon constructor arguments ->
        [ (subterm, \replacement -> TCon constructor (before <> [replace replacement] <> after))
        | position <- [0 .. length arguments - 1]
        , (before, argument : after) <- [splitAt position arguments]
        , (subterm, replace) <- typeSubterms argument
        ]
    TVar _ -> []
    TIndex index -> [(subterm, TIndex . replace) | (subterm, _, replace) <- subterms index]

-- | The equality type of two index terms.
equalityType :: Index -> Index -> Type
equalityType left right = TCon ":~:" [TIndex left, TIndex right]

-- | The type variables of a type.
typeVariablesOf :: Type -> Set Name
typeVariablesOf typ = case typ of
    TCon _ arguments -> Set.unions (map typeVariablesOf arguments)
    TVar variable -> Set.singleton variable
    TIndex _ -> Set.empty

{- | Match a pattern type against a type, as 'matchType' does, except that a
call in the pattern that does not match binds nothing. The caller checks the
normal form of the instance. See Note [Goals of other types].
-}
matchTypeLoosely :: Set Name -> Substitution -> Type -> Type -> Maybe Substitution
matchTypeLoosely variables substitution pattern typ = case (pattern, typ) of
    (TVar variable, _)
        | variable `Set.member` variables -> case Map.lookup variable (substitutionTypes substitution) of
            Nothing -> Just substitution{substitutionTypes = Map.insert variable typ (substitutionTypes substitution)}
            Just bound
                | bound == typ -> Just substitution
                | otherwise -> Nothing
    (TCon constructor arguments, TCon constructor' arguments')
        | constructor == constructor' && length arguments == length arguments' ->
            foldM
                (\current (argument, argument') -> matchTypeLoosely variables current argument argument')
                substitution
                (zip arguments arguments')
    (TIndex index, TIndex index') -> matchIndexLoosely index index' substitution
    _
        | pattern == typ -> Just substitution
        | otherwise -> Nothing
  where
    matchIndexLoosely index index' current = case (index, index') of
        (IVar variable, _)
            | variable `Set.member` variables -> matchIndex variables current index index'
        (ICon constructor children, ICon constructor' children')
            | constructor == constructor' && length children == length children' ->
                foldM (\here (child, child') -> matchIndexLoosely child child' here) current (zip children children')
        (ICall _ _, _) -> Just (fromMaybe current (matchIndex variables current index index'))
        _
            | index == index' -> Just current
            | otherwise -> Nothing

{- | A search: the derivations of the goal, smallest first, up to
'limitCostSlack' steps more than the smallest, the number of expanded
states, and whether 'limitStates' stopped the construction.
-}
data Search = Search
    { searchDerivations :: [Derivation]
    , searchStates :: !Int
    , searchTruncated :: !Bool
    }

{- | Search for the derivations of a goal. See Note [Equality states] and
Note [Goals of other types].
-}
search :: Limits -> Problem -> Search
search limits problem =
    let (automaton, states, truncated) = goalAutomaton limits problem (normalType (problemEquations problem) (problemGoal problem))
        listed = case FTA.termsByCost derivationCost automaton of
            [] -> []
            (best, _) : _ ->
                filter
                    (not . nested)
                    (map (expandDerivation . snd) (FTA.termsByCostUpTo (best + limitCostSlack limits) derivationCost automaton))
        -- A Contradiction with a refutation inside. See Note [Absurd arguments].
        nested (Node step children) = case step of
            Contradiction -> any refutes children
            _ -> any nested children
        refutes (Node step children) = case step of
            Contradiction -> True
            Eliminate _ -> True
            _ -> any refutes children
     in Search listed states truncated

{- | A derivation with each 'Rewrite' as a Trans of the use inside a chain of
Cong steps to its subterm, and the rest of the proof. A rewrite whose rest is
Refl is the chain alone.
-}
expandDerivation :: Derivation -> Derivation
expandDerivation (Node step children) = case step of
    Rewrite left path source name arguments direction ->
        let (proofs, rest) = splitAt (length children - 1) children
            used = Node (Use source name arguments direction) (map expandDerivation proofs)
            chained = congAlong left path used
         in case map expandDerivation rest of
                [Node Refl []] -> chained
                rest' -> Node Trans (chained : rest')
    _ -> Node step (map expandDerivation children)
  where
    congAlong term path used = case (path, term) of
        ([], _) -> used
        (position : path', ICon _ arguments) -> Node (Cong term [position]) [congAlong (arguments !! position) path' used]
        (position : path', ICall _ arguments) -> Node (Cong term [position]) [congAlong (arguments !! position) path' used]
        _ -> used

{- | The cost of a derivation: its number of steps. Refl costs nothing, so
that a chain of uses that ends in Refl costs its uses. An Intro costs one
more than its body.
-}
derivationCost :: Step -> [Int] -> Int
derivationCost step costs = case step of
    Refl -> 0
    Intro body -> 1 + termCost body
    Lambda _ body -> 1 + termCost body
    LambdaSplit _ _ -> 2
    _ -> 1 + sum costs
  where
    termCost (Node step' children) = derivationCost step' (map termCost children)

-- | The derivations of a goal, smallest first, as a lazy list.
derivations :: Limits -> Problem -> [Derivation]
derivations limits = searchDerivations . search limits

{- Note [Writing candidates]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A candidate is a Haskell expression that can replace the hole. A derivation
that is one forward use is the application of the equation to its
arguments, as `plusZero k`. Another derivation is a chain of matches on its
uses, as the corpus writes many proofs:

    case plusSucc m k of Refl -> case plusComm m k of Refl -> Refl

The matches give GHC the equations of the uses as givens, and GHC's solver
then closes the goal by rewriting with them. So the chain needs only Refl in
scope, and not trans, sym, or cong. Each use appears once.
-}

-- | A derivation as a Haskell expression. See Note [Writing candidates].
renderDerivation :: Derivation -> Text
renderDerivation derivation = case derivation of
    Node (Use _ name arguments Forward) children -> application name arguments children
    -- See Note [Absurd arguments].
    Node Absurd _ -> "\\case {}"
    Node (Eliminate name) _ -> "case " <> name <> " of {}"
    Node Contradiction [call] -> "case " <> renderDerivation call <> " of {}"
    -- See Note [Matches on Refl].
    Node (Intro body) _ -> "\\Refl -> " <> renderDerivation body
    -- See Note [Lambdas].
    Node (Lambda names body) _ -> lambdaTerm names (renderDerivation body)
    Node (LambdaSplit name split) _ -> "\\" <> name <> " -> " <> split
    -- See Note [Transport].
    Node (Transport _ name arguments _) children
        | (proofs, [rest]) <- splitAt (length children - 1) children ->
            "case " <> application name arguments proofs <> " of Refl -> " <> renderDerivation rest
    _ -> chain (uses' derivation)
  where
    chain scrutinees = case scrutinees of
        [] -> "Refl"
        scrutinee : rest -> "case " <> scrutinee <> " of Refl -> " <> chain rest
    uses' = nubOrd . map (\(name, arguments, children) -> application name arguments children) . derivationUses
    -- The arguments in the order of the parameters: an index term, or the
    -- next child.
    application name arguments children = applyName name (fill arguments children)
    fill arguments children = case (arguments, children) of
        (Given index : rest, _) -> (renderIndex index, renderIndexAt 11 index) : fill rest children
        (Child : rest, child : children') -> whole (renderDerivation child) : fill rest children'
        (Child : rest, []) -> fill rest []
        ([], _) -> map (whole . renderDerivation) children
    whole text = (text, atomic text)
    atomic text
        | Text.any (== ' ') text && not (enclosed text) = "(" <> text <> ")"
        | otherwise = text

{- | Whether a text is one group in parentheses, as (x, y): its first
parenthesis closes at its end.
-}
enclosed :: Text -> Bool
enclosed text = case unsnoc (scanl1 (+) (map depth (Text.unpack text))) of
    Just (inner, 0) -> "(" `Text.isPrefixOf` text && all (> 0) inner
    _ -> False
  where
    depth character
        | character == '(' = 1
        | character == ')' = -1
        | otherwise = 0 :: Int

{- | An application of a name to its arguments, each one as a whole expression
and as an argument. A saturated application of a tuple constructor is a
tuple, as (x, y) for (,) x y.
-}
applyName :: Name -> [(Text, Text)] -> Text
applyName name arguments = case Text.stripSuffix ")" =<< Text.stripPrefix "(" name of
    Just commas
        | not (Text.null commas)
        , Text.all (== ',') commas
        , length arguments == Text.length commas + 1 ->
            "(" <> Text.intercalate ", " (map fst arguments) <> ")"
    _ -> Text.unwords (name : map snd arguments)

{- Note [Writing a proof as a term]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC turns each match of a case chain into a given equation with one
orientation, and its solver rewrites with the givens. It does not decide
every equation that the givens imply: when both sides of the given of an
induction hypothesis are stuck calls, as `plus (foldr plus 'Zero xs) z ~
foldr plus z xs`, the step case of `foldrPlusSeed` needs the given from right
to left, and GHC reports that it cannot deduce the goal. PLFH writes such
proofs with trans, sym, and cong for this reason.

So each derivation also has a term form, which follows its steps: a backward
use is `sym` of the use, a Trans is `trans` of its children, and a Cong at the
last argument of its head is `cong` with the head and the other arguments as
its first argument, as `cong (plus x)`. A Cong at another argument is a
match on its child, `(case p of Refl -> Refl)`, at the type of the Cong.

The cong of dependent-base and of PLFH takes the function as a visible
argument (forall (f :: a -> b) -> ...), so the term form writes the head as
a term. A cong can also take the function as a type argument; for it, the
term form writes the head as a type application, as `cong @(plus x)`, with
the index terms of the head as types: a constructor has a tick, and a list
is a promoted list. The host knows the cong in scope and sets
limitVisibleCong. The term form does not try both forms, because GHC rejects
one of them, and each candidate costs a check.
-}

{- | A derivation as a Haskell term with trans, sym, and cong. See Note
[Writing a proof as a term].
-}
renderTerm :: Derivation -> Text
renderTerm = renderTermWith True

{- | A derivation as a Haskell term, with the function of cong as a visible
argument when the flag is set. See Note [Writing a proof as a term].
-}
renderTermWith :: Bool -> Derivation -> Text
renderTermWith visible (Node step children) = case step of
    Refl -> "Refl"
    Use _ name arguments Forward -> application name arguments
    Use _ name arguments Backward -> "sym " <> parenthesized (application name arguments)
    Trans -> Text.unwords ("trans" : map (parenthesized . term) children)
    Cong source [position]
        | [child] <- children
        , Just context <- lastContext source position ->
            "cong " <> context <> " " <> parenthesized (term child)
    Cong _ _
        | [child] <- children -> "case " <> term child <> " of Refl -> Refl"
    Intro body -> "\\Refl -> " <> term body
    Lambda names body -> lambdaTerm names (term body)
    LambdaSplit name split -> "\\" <> name <> " -> " <> split
    Contradiction
        | [call] <- children -> "case " <> term call <> " of {}"
    _ -> renderDerivation (Node step children)
  where
    term = renderTermWith visible
    application name arguments = applyName name (fill arguments children)
    fill arguments rest = case (arguments, rest) of
        (Given index : more, _) -> (renderIndex index, renderIndexAt 11 index) : fill more rest
        (Child : more, child : rest') -> whole (term child) : fill more rest'
        (Child : more, []) -> fill more []
        ([], _) -> map (whole . term) rest
    whole text = (text, parenthesized text)
    parenthesized text
        | Text.any (== ' ') text && not (enclosed text) = "(" <> text <> ")"
        | otherwise = text
    -- The head and the arguments before the last, when the position is the
    -- last: a term, or a type application.
    lastContext source position = case source of
        ICall function arguments
            | position == length arguments - 1 -> Just (head' (ICall function (init arguments)))
        ICon constructor arguments
            | position == length arguments - 1 -> Just (head' (ICon constructor (init arguments)))
        _ -> Nothing
    head' index
        | visible = renderIndexAt 11 index
        | otherwise = "@" <> parenthesized (renderTypeIndex index)

-- | An index term as a type: a constructor has a tick, and a list is a promoted list.
renderTypeIndex :: Index -> Text
renderTypeIndex index = case index of
    IVar variable -> variable
    ICon "[]" [] -> "'[]"
    ICon ":" [element, rest]
        | Just elements <- promoted rest -> "'[" <> Text.intercalate ", " (map renderTypeIndex (element : elements)) <> "]"
        | otherwise -> "(" <> argument element <> " ': " <> renderTypeIndex rest <> ")"
    ICon constructor arguments
        | symbolic constructor -> Text.unwords (("'(" <> constructor <> ")") : map argument arguments)
        | otherwise -> Text.unwords (("'" <> constructor) : map argument arguments)
    ICall function arguments
        | symbolic function -> Text.unwords (("(" <> function <> ")") : map argument arguments)
        | otherwise -> Text.unwords (function : map argument arguments)
  where
    symbolic = Text.all (`elem` ("!#$%&*+./<=>?@\\^|-~:" :: String))
    argument term = case term of
        ICon _ (_ : _) | not (isList term) -> "(" <> renderTypeIndex term <> ")"
        ICall _ (_ : _) -> "(" <> renderTypeIndex term <> ")"
        _ -> renderTypeIndex term
    isList term = case term of
        ICon ":" _ -> True
        _ -> False
    promoted list = case list of
        ICon "[]" [] -> Just []
        ICon ":" [element, rest] -> (element :) <$> promoted rest
        _ -> Nothing

{- | The uses in a derivation, outside the arguments of their ordinary
parameters: the name, the arguments, and the children.
-}
derivationUses :: Derivation -> [(Name, [Argument], [Derivation])]
derivationUses (Node step children) = case step of
    Use _ name arguments _ -> [(name, arguments, children)]
    _ -> concatMap derivationUses children

{- | The candidates of a goal, smallest first: each derivation as a
Haskell expression, once, and then in its term form when that differs (Note
[Writing a proof as a term]). A derivation whose uses include all the uses
of an earlier candidate is left out, because the earlier candidate proves
the goal with fewer equations. The candidates come from the first
'limitDerivations' derivations.
-}
candidates :: Limits -> Problem -> [Text]
candidates limits problem = go [] (take (limitDerivations limits) (derivations limits problem))
  where
    go _ [] = []
    go earlier (derivation : rest)
        | any (`Set.isSubsetOf` used) earlier = go earlier rest
        | otherwise =
            nubOrd [renderDerivation derivation, renderTermWith (limitVisibleCong limits) derivation] <> go (used : earlier) rest
      where
        used =
            Set.fromList [(name, arguments, map renderDerivation proofs) | (name, arguments, proofs) <- derivationUses derivation]

{- Note [Case splits]
~~~~~~~~~~~~~~~~~~~~
A hole that holds a whole proof by induction, as `plusComm m n = _`, needs a
match on a dependent argument before the induction hypothesis can apply. A
split is a candidate of the form

    case n of { Zero -> plusZero m; Succ n' -> (case plusSucc m n' of Refl -> ...) }

The search splits on a variable of the scope with a data type that blocks a
call of the goal: an argument of a stuck call where an equation of the
function has a constructor pattern. Each constructor of the type gives a
branch: a new problem with a fresh variable for each field, the goal and the
hypotheses with the constructor in place of the variable, and the clause
arguments of the induction hypothesis with it too. So in the branch of
`Succ n'` the induction hypothesis can use `n'`. The match on a dependent
argument refines the types of the branch, as a pattern of the clause does.

The split is outside the automaton: each branch is its own search. A split
is a candidate only when each branch has a candidate (see Note [Alternatives
of a split]). A branch can split again, two levels deep in all, and the
splits whose branches do not split come first.
-}

{- | The candidates of a hole that split on a variable, in the order of the
variables, and then on a call of the induction hypothesis. The splits whose
branches have no split come first, and then the splits with a split in a
branch. See Note [Case splits] and Note [Matches on a recursive call].
-}
splits :: Limits -> Problem -> [Text]
splits limits problem = nubOrd (splitsWithin limits 1 problem <> splitsWithin limits (2 :: Int) problem)

-- | The splits of a problem, with splits in the branches to a depth.
splitsWithin :: Limits -> Int -> Problem -> [Text]
splitsWithin limits depth problem
    | depth <= 0 = []
    | otherwise =
        [ "case " <> scrutinee <> " of { " <> Text.intercalate "; " branches <> " }"
        | (scrutinee, possible) <- variableSplits <> callSplits <> decisionSplits <> reflSplits <> hypothesisSplits
        , not (null possible)
        , branches <- combinations (map alternatives possible)
        ]
  where
    variableSplits =
        [ (variable, mapMaybe (splitBranch problem variable typ) constructors)
        | variable <- splitVariables problem
        , Just typ <- [Map.lookup variable (problemScope problem)]
        , Just constructors <- [datatypeName typ >>= (`Map.lookup` problemDatatypes problem)]
        ]
    -- The fields of a call's constructor get the names r1, r2, and so on.
    callSplits =
        [ (call, mapMaybe (splitBranch problem result typ) constructors)
        | (call, typ) <- inductionCalls problem
        , isNothing (equalitySides typ)
        , Just constructors <- [datatypeName typ >>= (`Map.lookup` problemDatatypes problem)]
        ]
    -- A call of a component whose result type has the type constructor of
    -- the goal, as the decP x of decAll decP (x : xs) = _. See Note [Matches
    -- on a recursive call].
    decisionSplits =
        [ (Text.unwords (componentName component : names), mapMaybe (splitBranch problem result typ) constructors)
        | Just goal <- [datatypeName (problemGoal problem)]
        , component <- usableComponents problem
        , datatypeName (componentResult component) == Just goal
        , componentName component `Set.notMember` constructorNames
        , (names, typ) <- scopeCalls problem component
        , not (null names)
        , Just constructors <- [datatypeName typ >>= (`Map.lookup` problemDatatypes problem)]
        ]
    constructorNames = Set.fromList (concat (Map.elems (problemDatatypes problem)))
    -- A call of an equality of two constructor terms has the one branch
    -- Refl, under the unifier of the two sides, and so does a call of a
    -- lemma from evidence whose unifier refines a type of the scope.
    reflSplits =
        [ (call, [(ICon "Refl" [], refined)])
        | (call, typ) <- inductionCalls problem
        , Just (left@(ICon _ _), right@(ICon _ _)) <- [equalitySides typ]
        , Just refined <- [matchOnRefl problem left right (problemGoal problem)]
        ]
            <> [ (call, [(ICon "Refl" [], refined)])
               | (call, typ) <- lemmaCalls problem
               , Just (left, right) <- [equalitySides typ]
               , Just refined <- [matchOnRefl problem left right (problemGoal problem)]
               , problemScope refined /= problemScope problem
               ]
    -- A hypothesis of an equality whose sides unify has the one branch Refl
    -- too, without the hypothesis. In the branch, the hypothesis is Refl, as
    -- the equality of membershipRoundTrip (Here equality) = _, whose goal
    -- reduces only when an equation matches Here Refl.
    hypothesisSplits =
        [ ( name
          ,
              [
                  ( ICon "Refl" []
                  , refined
                        { problemHypotheses = filter ((/= name) . fst) (problemHypotheses refined)
                        , problemScope = Map.map isRefl (problemScope refined)
                        , problemGoal = isRefl (problemGoal refined)
                        }
                  )
              ]
          )
        | (name, typ) <- problemHypotheses problem
        , Just (left, right) <- [equalitySides typ]
        , Just refined <- [matchOnRefl problem left right (problemGoal problem)]
        , let isRefl = normalType (problemEquations problem) . substituteType (Substitution (Map.singleton name (ICon "Refl" [])) Map.empty)
        ]
    result = until (`Map.notMember` problemScope problem) (<> "'") "r"
    alternatives (value, problem') =
        [ renderIndex value <> " -> " <> (if "case " `Text.isPrefixOf` body then "(" <> body <> ")" else body)
        | body <- take branchAlternatives (candidates limits problem' <> splitsWithin limits (depth - 1) problem')
        ]

{- | The splits of a problem on one variable of the scope, with no split in
the branches. See Note [Lambdas].
-}
splitsOn :: Limits -> Name -> Problem -> [Text]
splitsOn limits variable problem =
    [ "case " <> variable <> " of { " <> Text.intercalate "; " branches <> " }"
    | Just typ <- [Map.lookup variable (problemScope problem)]
    , Just constructors <- [datatypeName typ >>= (`Map.lookup` problemDatatypes problem)]
    , let possible = mapMaybe (splitBranch problem variable typ) constructors
    , not (null possible)
    , branches <-
        combinations
            [ [renderIndex value <> " -> " <> body | body <- take branchAlternatives (candidates limits problem')]
            | (value, problem') <- possible
            ]
    ]

{- Note [Matches on a recursive call]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The step case of a decision procedure matches on its recursive call:

    decEqSize (Succ m) (Succ n) = case decEqSize m n of
      Yes eq -> Yes (cong Succ eq)
      No neq -> No (\Refl -> neq Refl)

So a split can match on a call of the induction hypothesis whose result type
is a data type, as Dec (m :~: n). The call has a variable
of the scope for each argument, and the arguments are smaller than those of
the clause (Note [The induction hypothesis]). Each constructor of the result
type gives a branch with a fresh variable for each field, as a split on a
variable does (Note [Case splits]). A field of an equality type is a
hypothesis of the branch, so the branch of Yes proves 'Succ m :~: 'Succ n
from eq. The branch of No proves the negation with a match on Refl (Note
[Matches on Refl]).

A decision procedure also matches on the decisions of its parts:

    decAll decP (x : xs) = case decP x of
      No notPx -> No (\x' -> case x' of { AllCons px _ -> notPx px })
      Yes px -> case decAll decP xs of ...

So a split can also match on a call of a component whose result type has the
type constructor of the goal, with a variable of the scope for each
argument. A constructor is not such a component, and a call needs an
argument: a definition with no parameters, as sumCommIso for the goal of
isoRefl = _, decides nothing, and the splits on all of them took GHC out of
memory.

A call whose result is an equality of two constructor terms needs a match
too: the goal b1 :~: b2 of synthUnique (SApp l1 _) (SApp l2 _) = _ follows
from synthUnique l1 l2 :: TArr a1 b1 :~: TArr a2 b2 only through the
injectivity of TArr, which a rewrite does not use. The split has the one
branch Refl, whose problem has the unifier of the two sides (a1 := a2, b1 :=
b2), as for a match on Refl in a function:

    case synthUnique l1 l2 of { Refl -> Refl }

An equality with a variable on a side is a rule of the search, and it gives
no split. A lemma from evidence whose result is an equality gives the same
split when the unifier refines a type of the scope, so that another call
fits: normalParSteps nm ps needs nm :: Normal m' after normalPar nm p ::
m :~: m', and the split is

    case normalPar nm p of { Refl -> normalParSteps nm ps }

A hypothesis of an equality whose sides unify gives the same split, as eq
:: 'Join a1 b1 :~: 'Join a b in subInvJoinR1 (Join a _) eq lt1 m = _:

    case eq of { Refl -> mapFactorL (subInv a lt1 m) }
-}

{- | The calls of the induction hypothesis with a variable of the scope for
each argument: the call as text, and its result type. See Note [Matches on a
recursive call].
-}
inductionCalls :: Problem -> [(Text, Type)]
inductionCalls problem = case problemInduction problem of
    Just (Induction component clause mutuals) ->
        [ (Text.unwords (componentName component : names), result)
        | (names, result) <- scopeCalls problem component
        , decreasesOn component (map (Just . IVar) names) clause
        ]
            <> [ (Text.unwords (componentName mutual : names), result)
               | Mutual mutual calls <- mutuals
               , (names, result) <- scopeCalls problem mutual
               , smallerThrough calls (map (Just . IVar) names) clause
               ]
    _ -> []

{- | The calls of the lemmas from evidence whose result type is an equality,
with a variable of the scope for each argument: the call as text, and its
result type. See Note [Matches on a recursive call].
-}
lemmaCalls :: Problem -> [(Text, Type)]
lemmaCalls problem =
    [ (Text.unwords (componentName component : names), result)
    | component <- usableComponents problem
    , isJust (equalitySides (componentResult component))
    , not (null [() | Argument _ <- componentParameters component])
    , (names, result) <- scopeCalls problem component
    ]

-- | The calls of a component with a variable of the scope for each argument: the arguments, and the result type.
scopeCalls :: Problem -> Component -> [([Name], Type)]
scopeCalls problem component =
    [ (names, normalType equations (substituteType substitution (componentResult component)))
    | let binders = Set.fromList ([name | Foreach name _ <- componentParameters component] <> componentTypeVariables component)
    , (names, substitution) <- choose binders emptySubstitution (componentParameters component)
    ]
  where
    equations = problemEquations problem
    choose binders substitution parameters = case parameters of
        [] -> [([], substitution)]
        parameter : rest ->
            [ (name : names, substitution'')
            | (name, scoped) <- Map.toList (problemScope problem)
            , Just substitution' <- [bind binders substitution parameter name (normalType equations scoped)]
            , (names, substitution'') <- choose binders substitution' rest
            ]
    bind binders substitution parameter name scoped = case parameter of
        Foreach binder typ -> do
            matched <- matchType binders substitution typ scoped
            pure matched{substitutionIndices = Map.insert binder (IVar name) (substitutionIndices matched)}
        Argument typ -> matchType binders substitution typ scoped

{- | The most candidates of a branch that the splits of a variable use, and
the most splits of a variable. See Note [Alternatives of a split].
-}
branchAlternatives, splitAlternatives :: Int
branchAlternatives = 3
splitAlternatives = 6

{- | The splits of a variable from the alternatives of its branches: one
alternative of each branch, the earlier alternatives first. See Note
[Alternatives of a split].
-}
combinations :: [[Text]] -> [[Text]]
combinations branches =
    map (map snd) (take splitAlternatives (sortOn (sum . map fst) (mapM (zip [0 :: Int ..]) branches)))

{- Note [Alternatives of a split]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC can reject a candidate that the search accepts (see Note [Writing a proof
as a term]), and a split is a candidate only when GHC accepts each of its
branches. So the splits of a variable are alternatives: each branch gives its
first branchAlternatives candidates, and a split takes one of each, in the
order of the sum of their positions, at most splitAlternatives splits. The
first split has the first candidate of each branch. A host that checks the
candidates keeps the first split that GHC accepts.
-}

{- | The variables that a split can match on, in this order: a variable that
blocks a stuck call of the goal (an argument where an equation of the
function has a constructor pattern), a variable at a place of the goal where
a constructor of the goal's type has a constructor in its result, a
variable of the scope whose type has constructors among the components (a
value of a relation, as the evidence @p :: LE m n@), and a variable on one
side of an equality in the goal whose other side is a constructor term (the
@b@ of @Either (Not ('TNat :~: b)) ('TNat :~: b)@).
-}
splitVariables :: Problem -> [Name]
splitVariables problem = nubOrd (blocking <> constructed <> evidence <> compared)
  where
    equations = problemEquations problem
    scope = problemScope problem
    goal = normalType equations (problemGoal problem)
    blocking = [variable | index <- typeIndices goal, variable <- blockers index]
    blockers index = case index of
        IVar _ -> []
        ICon _ arguments -> concatMap blockers arguments
        ICall function arguments ->
            [ variable
            | Equation patterns _ <- Map.findWithDefault [] function equations
            , (PCon _ _, IVar variable) <- zip patterns arguments
            , variable `Map.member` scope
            ]
                <> concatMap blockers arguments
    constructed = case goal of
        TCon name arguments
            | Just constructors <- Map.lookup name (problemDatatypes problem) ->
                [ variable
                | constructor <- constructors
                , Just (_, _, TCon _ results) <- [constructorSignature problem constructor]
                , (TIndex (ICon _ _), TIndex (IVar variable)) <- zip results arguments
                , variable `Map.member` scope
                ]
        _ -> []
    evidence =
        [ variable
        | (variable, typ) <- Map.toList scope
        , Just name <- [datatypeName typ]
        , Just constructors <- [Map.lookup name (problemDatatypes problem)]
        , any (`elem` map componentName (problemComponents problem)) constructors
        ]
    compared =
        [ variable
        | TCon ":~:" [TIndex left, TIndex right] <- equalities goal
        , (IVar variable, ICon _ _) <- [(left, right), (right, left)]
        , variable `Map.member` scope
        ]
    equalities typ = case typ of
        TCon ":~:" _ -> [typ]
        TCon _ arguments -> concatMap equalities arguments
        _ -> []

{- Note [Absurd arguments]
~~~~~~~~~~~~~~~~~~~~~~~~~~
A type with no value proves every goal, and a function from it proves a
negation: decEqSize Zero (Succ _) = No (\case {}), with Not a = a -> Void.
A type has no value when it is an equality whose two sides have different
constructors at one place of their normal forms (Zero :~: Succ n), or a
data type where no constructor's result type unifies with it (LE (Succ m)
Zero). So a state of a function type whose argument type has no value has
the leaf Absurd, written \case {}, and a variable of the scope or a
hypothesis whose type has no value gives every state the leaf Eliminate,
written case x of {}. A call stays open: the unification treats it as a
match for every index term, so that a type with a call has a value.

A data type with no constructors, as Void, has no value. A lemma or a
function of the scope can have such a result type, as remIrrefl :: RemoveFin
c c y -> Void. Then every other state has the step Contradiction, written
case remIrrefl r of {}, whose child is the result type. The result type must
have no variables, so that the child is one state for all its calls. A
Contradiction or an Eliminate inside a Contradiction proves the goal without
it, so 'search' does not give such a derivation.
-}

{- | Whether a type has no value: an equality of two index terms with
different constructors at one place, or a data type where no constructor's
result type unifies with it, as a data type with no constructors. See Note
[Absurd arguments].
-}
uninhabited :: Problem -> Type -> Bool
uninhabited problem typ = case normalType (problemEquations problem) typ of
    TCon ":~:" [TIndex left, TIndex right] -> clash left right
    typ'@(TCon name _)
        | Just constructors <- Map.lookup name (problemDatatypes problem) -> all (impossible typ') constructors
    _ -> False
  where
    clash left right = case (left, right) of
        (ICon c arguments, ICon c' arguments')
            | c /= c' -> True
            | otherwise -> or (zipWith clash arguments arguments')
        _ -> False
    impossible typ' constructor = case constructorSignature problem constructor of
        Just (variables, _, result) ->
            let flexible = ["?" <> variable | variable <- variables]
                renaming =
                    Substitution
                        (Map.fromList [(variable, IVar ("?" <> variable)) | variable <- variables])
                        (Map.fromList [(variable, TVar ("?" <> variable)) | variable <- variables])
             in isNothing (unifyLoosely (Set.fromList flexible) emptySubstitution (substituteType renaming result) typ')
        Nothing -> False

{- Note [Matches on Refl]
~~~~~~~~~~~~~~~~~~~~~~~~~
The negation of an equality whose sides unify, as Not ('Succ m :~: 'Succ n),
needs a function that matches on Refl:

    No (\Refl -> neq Refl)    with neq :: Not (m :~: n)

The match gives GHC the given 'Succ m ~ 'Succ n, and so m ~ n. The search
writes the given as the unifier of the two sides, here m := n, and applies it
to the scope, the hypotheses, and the result type. The body is a derivation of
the result in this refined problem: there neq :: Not (n :~: n), and Refl
proves its argument. The refinement holds only inside the function, so the
body is its own search, and the Intro step holds its derivation. A state of
the function type gets an Intro for each of the first two derivations of the
body.

The body's search has a quarter of the states of its search, and a search
with fewer than 100 states has no Intro, so that the searches nest at most
three deep. A unifier that binds nothing gives no Intro: the problem of the
body is then the same problem.
-}

{- Note [Lambdas]
~~~~~~~~~~~~~~~~~
An argument of a function type needs a function: the decision of an
implication from the decisions of its parts is

    Yes (\x -> case notP x of {})    with notP :: Not p, for Dec (p -> q)
    No (\x -> notQ (x p))            with p :: p and notQ :: Not q

A state of a function type whose argument is not an equality and has a value
gets a Lambda: the argument is a new variable of the scope, and the body is
a derivation of the result. An argument of a pair type binds its two
fields, as \(x, y) -> notP x for Not (p, q). A field of an equality type is
a hypothesis. As for a match on Refl (see Note [Matches on Refl]), the body
is its own search with a quarter of the states, a search with fewer than
100 states has no Lambda, and a state gets a Lambda for each of the first
two derivations of the body. An argument of an equality type gets an Intro
instead, and an argument with no value an Absurd.

A Lambda whose body applies names and type applications to the binder last
is written as the application without the binder (eta reduction), as
congSubst singleAsConsAt b for congSubst (\x -> singleAsConsAt x) b.

A state of a negation, a function type whose result has no value, gets a
LambdaSplit when the body of its Lambda has no derivation: a lambda whose
body is a split on its argument, with a branch for each constructor and no
split in the branches (Note [Case splits]), as

    No (\x -> case x of { Left x' -> notP x'; Right x' -> notQ x' })    for Dec (Either p q)

A state gets a LambdaSplit for each of the first two splits, and each branch
is a search with a quarter of the states, as the body of a Lambda is.

The goal itself gets no Lambda: the host introduces the binders of a goal of
a function type, with a whole search for the body, the induction hypothesis
on the binders, and eta reduction (Note [Lambda goals] in
Data.CFTA.GHC.Dependent).
-}

{- | The names that a lambda binds and the problem of its body: a new
variable of the argument's type, or one for each field of a pair, in the
scope or as a hypothesis, and the result as the goal. See Note [Lambdas].
-}
lambdaProblem :: Problem -> Maybe Name -> Type -> Type -> ([Name], Problem)
lambdaProblem problem bound argument result = (names, foldr bind problem{problemGoal = result'} (zip names fields))
  where
    -- The result of a dependent function type names its binder.
    result' = case (bound, names) of
        (Just binder, [name]) -> substituteType (Substitution (Map.singleton binder (IVar name)) Map.empty) result
        _ -> result
    -- A dependent function binds one variable, whatever its argument.
    fields = case argument of
        TCon pair [first', second'] | isNothing bound && pair `elem` ["Tuple2", "(,)"] -> [first', second']
        _ -> [argument]
    types = result : argument : Map.elems (problemScope problem) <> map snd (problemHypotheses problem)
    taken =
        Map.keysSet (problemScope problem)
            <> Set.fromList (map fst (problemHypotheses problem) <> map componentName (problemComponents problem))
            <> Set.unions (map typeVariablesOf types)
            <> Set.unions (map typeIndexVariables types)
    names = freshNames taken (take (length fields) ["x", "y"])
    bind (name, typ) problem'
        | isJust (equalitySides typ) = problem'{problemHypotheses = (name, typ) : problemHypotheses problem'}
        | otherwise = problem'{problemScope = Map.insert name typ (problemScope problem')}

{- | The binder, the argument, and the result of a function type: an ordinary
one, or a dependent one, as the host writes it (a type constructor
"foreach" with the binder, its type, and the body). See Note [Lambdas].
-}
functionParts :: Type -> Maybe (Maybe Name, Type, Type)
functionParts typ = case typ of
    TCon "->" [argument, result] -> Just (Nothing, argument, result)
    TCon "foreach" [TIndex (IVar binder), argument, body] -> Just (Just binder, argument, body)
    -- A polymorphic type: its binder is a rigid variable of the body.
    TCon "forall" [_, body] -> functionParts body
    _ -> Nothing

-- | The pattern of a lambda: a name, or a pair of names. See Note [Lambdas].
lambdaPattern :: [Name] -> Text
lambdaPattern names = case names of
    [name] -> name
    _ -> "(" <> Text.intercalate ", " names <> ")"

-- | A lambda of the names around a body, as 'lambda' writes it. See Note [Lambdas].
lambdaTerm :: [Name] -> Text -> Text
lambdaTerm names body = case names of
    [name] -> lambda [name] body
    _ -> "\\" <> lambdaPattern names <> " -> " <> body

{- | A lambda of the binders around a body, without the binders at the end of
an application of names and type applications (eta reduction). See Note
[Lambdas].
-}
lambda :: [Name] -> Text -> Text
lambda binders body = case reduce (reverse binders) (reverse atoms) of
    (kept, function@(_ : _)) | all plain atoms -> abstract (reverse kept) (Text.unwords (reverse function))
    _ -> abstract binders body
  where
    atoms = Text.words body
    plain atom = Text.all (\c -> isAlphaNum c || c `elem` ("_'.@" :: String)) atom
    reduce (binder : binders') (atom : rest)
        | atom == binder && binder `notElem` rest = reduce binders' rest
    reduce binders' rest = (binders', rest)
    abstract [] text' = text'
    abstract names' text' = "\\" <> Text.unwords names' <> " -> " <> text'

{- | The problem of the body of a match on Refl: the unifier of the two
sides refines the problem, and the goal is the result. Nothing when the sides
clash or the unifier binds nothing. The unifier binds the other variables
first, so that a variable of the scope keeps its name where it can: a
candidate can write only the variables of the scope. See Note [Matches on
Refl].
-}
matchOnRefl :: Problem -> Index -> Index -> Type -> Maybe Problem
matchOnRefl problem left right result = do
    let variables = indexVariables left <> indexVariables right
    first <- unifyIndexLoosely (variables `Set.difference` Map.keysSet (problemScope problem)) emptySubstitution left right
    unifier <- unifyIndexLoosely variables first left right
    if Map.null (substitutionIndices unifier)
        then Nothing
        else Just (refineProblem unifier problem{problemGoal = result})

{- | A problem with the bindings of a refinement in its goal, the types of its
scope, its hypotheses, and the clause arguments of its induction hypothesis.
-}
refineProblem :: Substitution -> Problem -> Problem
refineProblem refinement problem =
    problem
        { problemScope = Map.map refine (problemScope problem)
        , problemHypotheses = [(name, refine hypothesis) | (name, hypothesis) <- problemHypotheses problem]
        , problemInduction =
            (\induction -> induction{inductionArguments = map (resolveIndex refinement) (inductionArguments induction)})
                <$> problemInduction problem
        , problemGoal = refine (problemGoal problem)
        }
  where
    refine = resolveType refinement

-- | The name of the type constructor of a type.
datatypeName :: Type -> Maybe Name
datatypeName typ = case typ of
    TCon name _ -> Just name
    _ -> Nothing

{- | The type variables, the field types, and the result type of a
constructor: from its scheme, as for an index term, or from its component, as
for a constructor of a relation. A dependent field binds its name in the
later fields.
-}
constructorSignature :: Problem -> Name -> Maybe ([Name], [(Maybe Name, Type)], Type)
constructorSignature problem constructor = case Map.lookup constructor (problemSchemes problem) of
    Just (Scheme variables arguments result) -> Just (variables, [(Nothing, argument) | argument <- arguments], result)
    Nothing -> case [component | component <- problemComponents problem, componentName component == constructor] of
        component : _ ->
            Just
                ( componentTypeVariables component <> [name | Foreach name _ <- componentParameters component]
                , [(parameterName parameter, parameterType parameter) | parameter <- componentParameters component]
                , componentResult component
                )
        [] -> Nothing

{- | The branch of a split for a constructor: the pattern, and the problem of
the branch. The constructor's result unifies with the type of the variable,
with the constructor's variables and the index variables of the scope
flexible; a clash makes the branch impossible, and Nothing. The unifier and
the pattern then replace their variables in the goal, the scope, the
hypotheses, and the clause arguments of the induction hypothesis. A field of
an equality type is a hypothesis of the branch. See Note [Case splits].
-}
splitBranch :: Problem -> Name -> Type -> Name -> Maybe (Index, Problem)
splitBranch problem variable typ constructor = do
    (variables, fields, result) <- constructorSignature problem constructor
    let scope = problemScope problem
        types = problemGoal problem : Map.elems scope <> map snd (problemHypotheses problem)
        indexNames = Set.unions (map typeIndexVariables types)
        -- A hypothesis is a variable too: the inner split of decEqTy (TArr a1
        -- a2) (TArr b1 b2) = _ shadowed the field r1 :: a1 :~: b1.
        taken =
            Map.keysSet scope
                <> Set.fromList (map fst (problemHypotheses problem))
                <> Set.unions (map typeVariablesOf types)
                <> indexNames
        renaming = Map.fromList (zip variables (freshNames taken variables))
        renamed =
            substituteType (Substitution (IVar <$> renaming) (TVar <$> renaming))
        -- The index variables of the types can take a refinement, as a
        -- match on a GADT constructor refines them.
        refinable =
            Set.fromList (Map.elems renaming)
                <> indexNames
                <> Set.fromList [name | (name, scoped) <- Map.toList scope, Just datatype <- [datatypeName scoped], isIndexType datatype]
    unifier <- unifyLoosely refinable emptySubstitution (renamed result) typ
    let fieldNames = freshFields (Set.insert variable taken <> Set.fromList (Map.elems renaming)) variable typ (map snd fields)
        dependent =
            Map.fromList [(Map.findWithDefault name name renaming, IVar field) | ((Just name, _), field) <- zip fields fieldNames]
        value = ICon constructor (map IVar fieldNames)
        refinement =
            unifier
                { substitutionIndices =
                    Map.insert variable value (Map.map (substituteIndex dependent) (substitutionIndices unifier)) <> dependent
                }
        -- The normal form writes a section of the equality as the equality
        -- (Note [Sections of the equality]), so that such a field is a hypothesis.
        fieldTypes = [normalType (problemEquations problem) (resolveType refinement (renamed fieldType)) | (_, fieldType) <- fields]
        (equalities, others) = partition (isJust . equalitySides . snd) (zip fieldNames fieldTypes)
        refined = refineProblem refinement problem{problemScope = Map.delete variable scope}
    pure
        ( value
        , refined
            { problemScope = Map.fromList others <> problemScope refined
            , problemHypotheses = equalities <> problemHypotheses refined
            }
        )
  where
    isIndexType datatype = any (`Map.member` problemSchemes problem) (Map.findWithDefault [] datatype (problemDatatypes problem))

{- | Fresh names for the fields of a constructor. A field with the type
constructor of the variable's type gets the variable's name with a prime, as
n' of Succ n'. The
element of a list xs gets x. Another field gets the variable's name with
its position. Each name is fresh.
-}
freshFields :: Set Name -> Name -> Type -> [Type] -> [Name]
freshFields taken0 variable typ fieldTypes = go taken0 (zip [1 :: Int ..] fieldTypes)
  where
    go _ [] = []
    go taken ((position, fieldType) : rest) =
        let base
                | isJust (datatypeName typ) && datatypeName fieldType == datatypeName typ = variable <> "'"
                | Text.length variable > 1 && Text.last variable == 's' = Text.init variable
                | otherwise = variable <> Text.pack (show position)
            name = until (`Set.notMember` taken) (<> "'") base
         in name : go (Set.insert name taken) rest

-- | Names that are not taken, from the given names, with primes.
freshNames :: Set Name -> [Name] -> [Name]
freshNames taken0 = go taken0
  where
    go _ [] = []
    go taken (name : rest) =
        let fresh = until (`Set.notMember` taken) (<> "'") name
         in fresh : go (Set.insert fresh taken) rest

{- | Unify two types, with the variables of the set flexible on both sides.
Two different constructors or type constructors clash. A call that is not
equal to the other side unifies without a binding, because its normal form
can be anything: the branch stays possible, and GHC decides.
-}
unifyLoosely :: Set Name -> Substitution -> Type -> Type -> Maybe Substitution
unifyLoosely flexible substitution left right = case (resolveType substitution left, resolveType substitution right) of
    (TVar a, TVar b) | a == b -> Just substitution
    (TVar a, other) | a `Set.member` flexible -> Just substitution{substitutionTypes = Map.insert a other (substitutionTypes substitution)}
    (other, TVar a) | a `Set.member` flexible -> Just substitution{substitutionTypes = Map.insert a other (substitutionTypes substitution)}
    (TCon c arguments, TCon c' arguments')
        | c == c' && length arguments == length arguments' ->
            foldM
                (\current (argument, argument') -> unifyLoosely flexible current argument argument')
                substitution
                (zip arguments arguments')
        | otherwise -> Nothing
    (TIndex index, TIndex index') -> unifyIndexLoosely flexible substitution index index'
    (TVar _, _) -> Just substitution
    (_, TVar _) -> Just substitution
    _ -> Nothing

-- | Unify two index terms, as 'unifyLoosely' does.
unifyIndexLoosely :: Set Name -> Substitution -> Index -> Index -> Maybe Substitution
unifyIndexLoosely flexible substitution left right = case (resolveIndex substitution left, resolveIndex substitution right) of
    (IVar a, IVar b) | a == b -> Just substitution
    (IVar a, other) | a `Set.member` flexible -> bind a other
    (other, IVar a) | a `Set.member` flexible -> bind a other
    (ICon c arguments, ICon c' arguments')
        | c == c' && length arguments == length arguments' ->
            foldM
                (\current (argument, argument') -> unifyIndexLoosely flexible current argument argument')
                substitution
                (zip arguments arguments')
        | otherwise -> Nothing
    (l, r)
        | l == r -> Just substitution
        | otherwise -> Just substitution
  where
    bind a other
        | a `Set.member` indexVariables other = Nothing
        | otherwise = Just substitution{substitutionIndices = Map.insert a other (substitutionIndices substitution)}

-- | An index term with each bound variable replaced, until no bound one is left.
resolveIndex :: Substitution -> Index -> Index
resolveIndex substitution index =
    let replaced = substituteIndex (substitutionIndices substitution) index
     in if replaced == index then index else resolveIndex substitution replaced

-- | A type with each bound variable replaced, until no bound one is left.
resolveType :: Substitution -> Type -> Type
resolveType substitution typ =
    let replaced = substituteType substitution typ
     in if replaced == typ then typ else resolveType substitution replaced

-- | The index terms of a type.
typeIndices :: Type -> [Index]
typeIndices typ = case typ of
    TCon _ arguments -> concatMap typeIndices arguments
    TVar _ -> []
    TIndex index -> [index]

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
