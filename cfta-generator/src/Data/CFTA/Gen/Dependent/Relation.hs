{-# LANGUAGE OverloadedStrings #-}

{- | Derivations of indexed relations, as the values of a GADT whose
constructors are inference rules: enumeration by size, counts, uniform
sampling, and shrinking.

A relation has a mode for each index. An input is known before the
derivation, and an output comes from it, as in the derived generators of
QuickChick (Lampropoulos, Paraskevopoulou, and Pierce, "Generating good
generators for inductive relations", POPL 2018). A rule has premises and a
conclusion, as a constructor of the GADT has fields and a result type. An
index of a rule is an index term over the variables of the rule, and a call
in an index reduces by the equations of its function (see
"Data.CFTA.Gen.Dependent.Index"). See Note [Derivations by mode].
-}
module Data.CFTA.Gen.Dependent.Relation (
    -- * Relations
    Mode (..),
    Premise (..),
    Rule (..),
    Relation (..),
    Relations,
    modeErrors,
    relevantOutputs,

    -- * Derivations
    Derivation (..),
    derivationsUpTo,

    -- * Counts and sampling
    Counts,
    countsUpTo,
    countOfSize,
    sampleOfSize,
    shrinkDerivation,

    -- * Backtracking generation
    arbitraryDerivation,
) where

import Control.Monad (foldM)
import Control.Monad.State.Strict (State, evalState, execState, get, modify')
import Data.Functor.Identity (Identity (..))
import qualified Data.Map.Lazy as LazyMap
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)
import Data.Set (Set)
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import Test.QuickCheck (Gen, choose, shuffle)

import Data.CFTA.Gen.Dependent.Index

-- | Whether an index of a relation is known before a derivation (an input) or comes from it (an output).
data Mode = In | Out
    deriving (Eq, Ord, Show, Read)

-- | A premise of a rule: a relation at index terms over the variables of the rule.
data Premise = Premise
    { premiseRelation :: !Name
    , premiseIndices :: ![Index]
    }
    deriving (Eq, Ord, Show, Read)

-- | A rule of a relation, as a constructor of a GADT: its premises and the indices of its conclusion.
data Rule = Rule
    { ruleName :: !Name
    , rulePremises :: ![Premise]
    , ruleConclusion :: ![Index]
    }
    deriving (Eq, Ord, Show, Read)

-- | A relation: a mode for each index, and its rules.
data Relation = Relation
    { relationModes :: ![Mode]
    , relationRules :: ![Rule]
    }
    deriving (Eq, Ord, Show, Read)

-- | The relations by name.
type Relations = Map Name Relation

{- | A derivation: the rule at the root, the relation and all its indices
there (the inputs and the outputs, in the order of the relation), and the
derivations of the premises.
-}
data Derivation = Derivation
    { derivationRule :: !Name
    , derivationRelation :: !Name
    , derivationIndices :: ![Index]
    , derivationPremises :: ![Derivation]
    }
    deriving (Eq, Ord, Show, Read)

{- Note [Derivations by mode]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The derivations of a relation at some inputs with a size (the number of
rules in the derivation) come from each rule in turn:

  * The input indices of the conclusion are patterns: variables and
    constructors. They match the inputs, and give the first bindings.
  * The premises run from left to right. The input indices of a premise are
    index terms over the bindings, and they reduce to ground index terms (a
    call reduces by the equations). The output indices of the premise are
    patterns, and each output of a derivation of the premise matches them,
    which adds bindings. A variable that is already bound must be equal to
    the output, so two premises with one variable join on it: the argument
    type a of TyApp in System F, in HasType g e a after HasType g f (TArr a b).
  * The sizes of the premises add up to the size less one, and each premise
    has a size of at least one.
  * The output indices of the conclusion reduce to ground index terms under
    the final bindings: TyTApp gives instTy b t.

The derivations of each (relation, inputs, size) are computed once
(memoized). A size has finitely many derivations, because each rule adds
one to the size. A rule with an input of a premise that the bindings do not
give is a mode error ('modeErrors').

The counts follow the same steps without the derivations: for each
(relation, inputs, size), the number of derivations for each tuple of
outputs. A premise contributes each tuple of its outputs with its count, so
the counts multiply along the premises of a rule and add up over the rules
and the sizes of the premises. A uniform sample of a size picks a rule, the
sizes of its premises, and the outputs of each premise, with these counts as
weights. Then it samples each premise with its size and outputs fixed.
-}

-- * Mode errors

{- | The problems of the modes of the rules: a conclusion with the wrong
number of indices, a premise of an unknown relation, an input of a premise
or an output of the conclusion with a variable that is not bound before it.
-}
modeErrors :: Relations -> [Text]
modeErrors relations =
    [ name <> "." <> ruleName rule <> ": " <> problem
    | (name, relation) <- Map.toList relations
    , rule <- relationRules relation
    , problem <- check relation rule
    ]
  where
    check relation rule =
        let modes = relationModes relation
            bound0 = Set.unions [variablesOf index | (In, index) <- zip modes (ruleConclusion rule)]
            (final, premiseProblems) = foldl premise (bound0, []) (rulePremises rule)
            missing = Set.difference (Set.unions [variablesOf index | (Out, index) <- zip modes (ruleConclusion rule)]) final
         in ["the conclusion does not have one index for each mode" | length (ruleConclusion rule) /= length modes]
                <> premiseProblems
                <> ["an output of the conclusion uses the unbound" <> names missing | not (Set.null missing)]
    premise (bound, problems) (Premise relation indices) = case Map.lookup relation relations of
        Nothing -> (bound, problems <> ["no relation " <> relation])
        Just definition ->
            let modes = relationModes definition
                missing = Set.difference (Set.unions [variablesOf index | (In, index) <- zip modes indices]) bound
             in ( bound <> Set.unions [variablesOf index | (Out, index) <- zip modes indices]
                , problems
                    <> ["a premise " <> relation <> " does not have one index for each mode" | length indices /= length modes]
                    <> ["an input of a premise " <> relation <> " uses the unbound" <> names missing | not (Set.null missing)]
                )
    names = Text.concat . map (" " <>) . Set.toList

-- | The variables of an index term, without the names of the functions that it calls.
variablesOf :: Index -> Set Name
variablesOf index = case index of
    IVar name -> Set.singleton name
    ICon _ arguments -> Set.unions (map variablesOf arguments)
    ICall _ arguments -> Set.unions (map variablesOf arguments)

-- * Relevant outputs

{- Note [Relevant outputs]
~~~~~~~~~~~~~~~~~~~~~~~~~~
The counts of a relation at some inputs and a size are for each tuple of
its outputs. When an output is the subject of the derivation, as the term e
of HasType g e a, each derivation has its own tuple, and the counts are as
many as the derivations. But no rule looks at e: TyApp puts the e of its
premises in its own e and nothing else. So the counts keep only the
relevant outputs, and add up the counts of the derivations that differ in
the others.

An output of a relation is relevant when a rule of the relation computes it
with a call (a call can be stuck, and then the rule gives no derivation), or
when a rule that has a premise of the relation needs it: the output index of
the premise there is not a variable
(a constructor or a call, which the output must match), or it is a variable
that occurs at another place of the rule. Such a place is an index of a
premise (an input, or an output of a join), an input of the conclusion, or a
relevant output of the conclusion. The relevant outputs are the least
fixpoint of this rule. For HasType, the type a is relevant (TyApp joins on
it), and the term e is not.

A rule computes only its relevant outputs during the counts. The variables
in them are bound from relevant outputs of its premises, by the fixpoint. A
sample computes all the outputs of a derivation after it samples the
premises.
-}

{- | For each relation, whether each of its outputs (in the order of its
outputs) is relevant. See Note [Relevant outputs].
-}
relevantOutputs :: Relations -> Map Name [Bool]
relevantOutputs relations =
    Map.mapWithKey
        (\name relation -> [Set.member (name, k) relevant | k <- [0 .. length (filter (== Out) (relationModes relation)) - 1]])
        relations
  where
    relevant = fixpoint (Set.fromList (concatMap computed rules))
    -- The outputs of the conclusion of a rule that a call computes.
    computed (name, relation, rule) =
        [ (name, k) | (k, index) <- zip [0 :: Int ..] (withMode Out (relationModes relation) (ruleConclusion rule)), hasCall index
        ]
    hasCall index = case index of
        IVar _ -> False
        ICon _ arguments -> any hasCall arguments
        ICall _ _ -> True
    fixpoint known =
        let known' = Set.union known (Set.fromList (concatMap (needed known) rules))
         in if known' == known then known else fixpoint known'
    rules = [(name, relation, rule) | (name, relation) <- Map.toList relations, rule <- relationRules relation]
    -- The outputs of the premises of a rule that the rule needs.
    needed known (name, relation, rule) =
        let modes = relationModes relation
            conclusionInputs = withMode In modes (ruleConclusion rule)
            conclusionOutputs =
                [index | (k, index) <- zip [0 :: Int ..] (withMode Out modes (ruleConclusion rule)), Set.member (name, k) known]
            -- Each index of each premise, with its place: the premise, and the output number or Nothing for an input.
            places =
                [ ((p, place), premise, index)
                | (p, Premise premise indices) <- zip [0 :: Int ..] (rulePremises rule)
                , let premiseModes = maybe [] relationModes (Map.lookup premise relations)
                , (place, index) <- numbered premiseModes indices
                ]
            occurrences variable = sum . map (count variable)
         in [ (premise, k)
            | ((p, Just k), premise, index) <- places
            , case index of
                IVar variable ->
                    occurrences variable [other | ((p', place'), _, other) <- places, (p', place') /= (p, Just k)]
                        + occurrences variable conclusionInputs
                        + occurrences variable conclusionOutputs
                        > 0
                _ -> True
            ]
    -- The indices with Nothing for an input, and the output number for an output.
    numbered modes indices = go 0 (zip modes indices)
      where
        go _ [] = []
        go k ((In, index) : rest) = (Nothing, index) : go k rest
        go k ((Out, index) : rest) = (Just k, index) : go (k + 1) rest
    count variable index = case index of
        IVar name -> if name == variable then 1 else 0 :: Int
        ICon _ arguments -> sum (map (count variable) arguments)
        ICall _ arguments -> sum (map (count variable) arguments)

-- | The relevant outputs of a relation, from the list of all its outputs.
keptBy :: Map Name [Bool] -> Kept
keptBy relevant name outputs = [output | (True, output) <- zip (Map.findWithDefault [] name relevant) outputs]

-- * The steps of a rule

type Bindings = Map Name Index

ground :: Index -> Bool
ground index = case index of
    IVar _ -> False
    ICall _ _ -> False
    ICon _ arguments -> all ground arguments

-- | An index term under the bindings, in normal form, when that is ground.
valueOf :: Equations -> Bindings -> Index -> Maybe Index
valueOf equations bindings index =
    let result = normalForm equations (substituteIndex bindings index)
     in if ground result then Just result else Nothing

{- | Match an index of a rule against a ground index term. A variable binds,
or must be equal to its binding. A call must have the term as its value.
-}
matchGround :: Equations -> Bindings -> Index -> Index -> Maybe Bindings
matchGround equations bindings pattern target = case pattern of
    IVar name -> case Map.lookup name bindings of
        Just bound
            | bound == target -> Just bindings
            | otherwise -> Nothing
        Nothing -> Just (Map.insert name target bindings)
    ICon name patterns
        | ICon name' targets <- target
        , name == name'
        , length patterns == length targets ->
            matchAll equations bindings patterns targets
        | otherwise -> Nothing
    ICall _ _
        | Just value <- valueOf equations bindings pattern, value == target -> Just bindings
        | otherwise -> Nothing

matchAll :: Equations -> Bindings -> [Index] -> [Index] -> Maybe Bindings
matchAll equations bindings patterns targets
    | length patterns /= length targets = Nothing
    | otherwise =
        foldM (\current (pattern, target) -> matchGround equations current pattern target) bindings (zip patterns targets)

-- | The indices of a mode.
withMode :: Mode -> [Mode] -> [a] -> [a]
withMode mode modes values = [value | (mode', value) <- zip modes values, mode' == mode]

-- | All indices from the inputs and the outputs, in the order of the modes.
interleave :: [Mode] -> [Index] -> [Index] -> [Index]
interleave modes inputs outputs = case modes of
    [] -> []
    In : rest | input : inputs' <- inputs -> input : interleave rest inputs' outputs
    Out : rest | output : outputs' <- outputs -> output : interleave rest inputs outputs'
    _ -> error "Data.CFTA.Gen.Dependent.Relation.interleave: the indices do not fit the modes"

-- | The definition of a relation.
relationOf :: Relations -> Name -> Relation
relationOf relations name =
    Map.findWithDefault (error ("Data.CFTA.Gen.Dependent.Relation: no relation " <> Text.unpack name)) name relations

{- | The output indices of a relation that a walk keeps: all of them for
the derivations, and the relevant ones for the counts (see Note [Relevant
outputs]).
-}
type Kept = Name -> [Index] -> [Index]

{- | The ways to run the premises of a rule from some bindings with a size
for all of them: the final bindings, and for each premise the result that
the lookup gave. The lookup gives the results of a relation at some inputs
and a size, each with its kept outputs. See Note [Derivations by mode].
-}
chains ::
    (Monad m) =>
    Equations ->
    Relations ->
    Kept ->
    (Name -> [Index] -> Int -> m [([Index], a)]) ->
    Bindings ->
    [Premise] ->
    Int ->
    m [(Bindings, [a])]
chains equations relations kept lookupResults = go
  where
    go bindings premises budget = case premises of
        [] -> pure [(bindings, []) | budget == 0]
        Premise relation indices : rest -> do
            let modes = relationModes (relationOf relations relation)
            inputs <- case mapM (valueOf equations bindings) (withMode In modes indices) of
                Just inputs -> pure inputs
                Nothing ->
                    error
                        ("Data.CFTA.Gen.Dependent.Relation: an input of a premise " <> Text.unpack relation <> " is not known; see modeErrors")
            fmap concat . sequence $
                [ do
                    results <- lookupResults relation inputs size
                    fmap concat . sequence $
                        [ map (fmap (result :)) <$> go bindings' rest (budget - size)
                        | (outputs, result) <- results
                        , Just bindings' <- [matchAll equations bindings (kept relation (withMode Out modes indices)) outputs]
                        ]
                | size <- [1 .. budget - length rest]
                ]

{- | The results of each rule of a relation at some inputs and a size: the
rule, the kept outputs, and the results of the premises.
-}
ruleResults ::
    (Monad m) =>
    Equations ->
    Relations ->
    Kept ->
    (Name -> [Index] -> Int -> m [([Index], a)]) ->
    Name ->
    [Index] ->
    Int ->
    m [(Rule, [Index], [a])]
ruleResults equations relations kept lookupResults relation inputs size =
    fmap concat . sequence $
        [ case matchAll equations Map.empty (withMode In modes (ruleConclusion rule)) inputs of
            Nothing -> pure []
            Just bindings -> do
                found <- chains equations relations kept lookupResults bindings (rulePremises rule) (size - 1)
                pure
                    [ (rule, outputs, results)
                    | (final, results) <- found
                    , Just outputs <- [mapM (valueOf equations final) (kept relation (withMode Out modes (ruleConclusion rule)))]
                    ]
        | size >= 1
        , rule <- relationRules definition
        ]
  where
    definition = relationOf relations relation
    modes = relationModes definition

-- * Enumeration

type Memo a = Map (Name, [Index], Int) [([Index], a)]

-- | The results of a relation at some inputs and a size, once for each key.
memoized ::
    (Name -> [Index] -> Int -> State (Memo a) [([Index], a)]) ->
    Name ->
    [Index] ->
    Int ->
    State (Memo a) [([Index], a)]
memoized compute relation inputs size = do
    memo <- get
    case Map.lookup (relation, inputs, size) memo of
        Just found -> pure found
        Nothing -> do
            found <- compute relation inputs size
            modify' (Map.insert (relation, inputs, size) found)
            pure found

{- | The derivations of a relation at some inputs, for each size from 1 to
the bound. Each derivation of a size is there once.
-}
derivationsUpTo :: Equations -> Relations -> Name -> [Index] -> Int -> [(Int, [Derivation])]
derivationsUpTo equations relations relation inputs bound =
    evalState (mapM (\size -> (,) size . map snd <$> derive relation inputs size) [1 .. bound]) Map.empty
  where
    derive = memoized compute
    compute relation' inputs' size = do
        found <- ruleResults equations relations (const id) derive relation' inputs' size
        let modes = relationModes (relationOf relations relation')
        pure
            [ (outputs, Derivation (ruleName rule) relation' (interleave modes inputs' outputs) premises)
            | (rule, outputs, premises) <- found
            ]

-- * Counts and sampling

-- | The numbers of derivations of a relation at some inputs, for each size up to a bound.
data Counts = Counts
    { countsEquations :: !Equations
    , countsRelations :: !Relations
    , countsRelation :: !Name
    , countsInputs :: ![Index]
    , countsTable :: !(Memo Integer)
    , countsOptions :: Map Key (Map [Index] [(Integer, (Rule, [(Key, [Index])]))])
    {- ^ For each key, the choices of a sample by the kept outputs: a rule
    and, for each premise, its key and kept outputs, with the number of
    derivations of the choice. Each is computed when a sample needs it.
    -}
    }

-- | A relation, its inputs, and a size.
type Key = (Name, [Index], Int)

{- | The counts of the derivations of a relation at some inputs, for each
size from 1 to the bound, and of the premises that they reach.
-}
countsUpTo :: Equations -> Relations -> Name -> [Index] -> Int -> Counts
countsUpTo equations relations relation inputs bound =
    Counts equations relations relation inputs table (LazyMap.mapWithKey (\key _ -> optionsOf key) table)
  where
    kept = keptBy (relevantOutputs relations)
    table = execState (mapM_ (count relation inputs) [1 .. bound]) Map.empty
    count = memoized compute
    compute relation' inputs' size = do
        found <- ruleResults equations relations kept count relation' inputs' size
        pure (Map.toList (Map.fromListWith (+) [(outputs, product counts) | (_, outputs, counts) <- found]))
    -- The results of a premise in the table, each with its key and count.
    lookupKeyed relation' inputs' size =
        Identity
            [ (outputs, (((relation', inputs', size), outputs), n))
            | (outputs, n) <- Map.findWithDefault [] (relation', inputs', size) table
            ]
    optionsOf (relation', inputs', size) =
        Map.fromListWith
            (flip (<>))
            [ (outputs, [(product (map snd premises), (rule, map fst premises))])
            | (rule, outputs, premises) <- runIdentity (ruleResults equations relations kept lookupKeyed relation' inputs' size)
            ]

-- | The number of derivations of a size, or 0 above the bound.
countOfSize :: Counts -> Int -> Integer
countOfSize counts size =
    sum (map snd (Map.findWithDefault [] (countsRelation counts, countsInputs counts, size) (countsTable counts)))

{- | A uniform sample among the derivations of a size, when the size has a
derivation and is within the bound. See Note [Derivations by mode].
-}
sampleOfSize :: Counts -> Int -> Maybe (Gen Derivation)
sampleOfSize counts size
    | countOfSize counts size > 0 = Just (sample (countsRelation counts) (countsInputs counts) size Nothing)
    | otherwise = Nothing
  where
    equations = countsEquations counts
    relations = countsRelations counts
    modesOf = relationModes . relationOf relations
    -- The counts pick the rule and, for each premise, its size and kept
    -- outputs. The premises then give all their outputs, and so the
    -- conclusion's.
    sample relation inputs size' wanted = do
        let byOutputs = Map.findWithDefault Map.empty (relation, inputs, size') (countsOptions counts)
            options = maybe (concat (Map.elems byOutputs)) (\outputs -> Map.findWithDefault [] outputs byOutputs) wanted
        (rule, keys) <- weighted options
        premises <- mapM (\((relation', inputs', size''), outputs') -> sample relation' inputs' size'' (Just outputs')) keys
        let modes = modesOf relation
            bindings = do
                start <- matchAll equations Map.empty (withMode In modes (ruleConclusion rule)) inputs
                foldM
                    ( \current (Premise relation' indices, premise) ->
                        matchAll
                            equations
                            current
                            (withMode Out (modesOf relation') indices)
                            (withMode Out (modesOf relation') (derivationIndices premise))
                    )
                    start
                    (zip (rulePremises rule) premises)
        case bindings >>= \final -> mapM (valueOf equations final) (withMode Out modes (ruleConclusion rule)) of
            Just outputs -> pure (Derivation (ruleName rule) relation (interleave modes inputs outputs) premises)
            Nothing -> error "Data.CFTA.Gen.Dependent.Relation.sampleOfSize: a sampled premise does not fit its rule"
    weighted options = do
        pick <- choose (0, sum (map fst options) - 1)
        pure (select pick options)
    select pick options = case options of
        (weight, option) : rest
            | pick < weight -> option
            | otherwise -> select (pick - weight) rest
        [] -> error "Data.CFTA.Gen.Dependent.Relation.sampleOfSize: the counts do not add up"

{- | Smaller derivations for a property to try after a failure: the
derivations inside a derivation that have its relation and its inputs, in
the order of a depth-first walk.
-}
shrinkDerivation :: Relations -> Derivation -> [Derivation]
shrinkDerivation relations derivation =
    [ inner
    | inner <- concatMap descendants (derivationPremises derivation)
    , derivationRelation inner == derivationRelation derivation
    , inputsOf inner == inputsOf derivation
    ]
  where
    descendants d = d : concatMap descendants (derivationPremises d)
    inputsOf d = withMode In (relationModes (relationOf relations (derivationRelation d))) (derivationIndices d)

-- * Backtracking generation

{- Note [Backtracking generation]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The counts of a relation have a key for each tuple of inputs, and an input
can grow with the derivation: the context of HasType gets a type at each
lambda. So the counts, and the uniform samples, stop at moderate sizes.
'arbitraryDerivation' draws a derivation of at most a size without counts,
as the derived generators of QuickChick do. It tries the rules of the
relation in a random order, gives each premise but the last a random part
of the size and the last premise the rest, and goes on to the next rule when
a premise has no derivation. The
derivations are not uniform.

The bindings can fix outputs of a premise before the premise runs, as the
argument type a of TyApp fixes the type of HasType g e a. The generator then
passes these outputs down as wanted outputs, with the variable "?" at the
places that are not known yet (TArr ? b). A rule matches the output indices
of its conclusion against the wanted outputs before it runs its premises:
TyLam then binds the argument and the result type of a wanted function type,
and its premises get them as wanted outputs in turn. An output that a rule
computes with a call (instTy b t of TyTApp) is known only at the end, and
then the wanted output only rejects the derivation.

The fuel is the number of rules that one draw can try, so that a draw ends
also when most rules fail.
-}

-- | The variable that marks the unknown places of a wanted output. See Note [Backtracking generation].
unknown :: Index
unknown = IVar "?"

{- | A random derivation of a relation at some inputs, of at most the size,
when the generator finds one within the fuel (the number of rules that it
tries). The derivations are not uniform. See Note [Backtracking generation].
-}
arbitraryDerivation :: Equations -> Relations -> Int -> Name -> [Index] -> Int -> Gen (Maybe Derivation)
arbitraryDerivation equations relations fuel relation inputs size = snd <$> draw fuel relation inputs Nothing size
  where
    draw fuel' name inputs' wanted budget = do
        let definition = relationOf relations name
            eligible = [rule | rule <- relationRules definition, length (rulePremises rule) < budget]
        rules <- shuffle eligible
        firstFound fuel' [\f -> attempt f name (relationModes definition) inputs' wanted budget rule | rule <- rules]
    firstFound fuel' attempts = case attempts of
        [] -> pure (fuel', Nothing)
        next : rest
            | fuel' <= 0 -> pure (fuel', Nothing)
            | otherwise -> do
                (left, found) <- next (fuel' - 1)
                maybe (firstFound left rest) (\derivation -> pure (left, Just derivation)) found
    attempt fuel' name modes inputs' wanted budget rule =
        let conclusion = ruleConclusion rule
            start = do
                bindings <- matchAll equations Map.empty (withMode In modes conclusion) inputs'
                maybe (Just bindings) (matchWanted bindings (withMode Out modes conclusion)) wanted
         in case start of
                Nothing -> pure (fuel', Nothing)
                Just bindings -> do
                    (left, result) <- premisesFrom fuel' bindings (rulePremises rule) (budget - 1)
                    pure . (,) left $ do
                        (final, premises) <- result
                        outputs <- mapM (valueOf equations final) (withMode Out modes conclusion)
                        if maybe True (and . zipWith fits outputs) wanted
                            then Just (Derivation (ruleName rule) name (interleave modes inputs' outputs) premises)
                            else Nothing
    premisesFrom fuel' bindings premises budget = case premises of
        [] -> pure (fuel', Just (bindings, []))
        Premise name indices : rest -> do
            let modes = relationModes (relationOf relations name)
                outputs = withMode Out modes indices
                wanted = map (partial bindings) outputs
            case mapM (valueOf equations bindings) (withMode In modes indices) of
                Nothing ->
                    error
                        ("Data.CFTA.Gen.Dependent.Relation: an input of a premise " <> Text.unpack name <> " is not known; see modeErrors")
                Just inputs' -> do
                    -- The last premise gets the rest of the size.
                    share <- if null rest then pure budget else choose (1, budget - length rest)
                    (left, found) <- draw fuel' name inputs' (if all (== unknown) wanted then Nothing else Just wanted) share
                    case found >>= \derivation -> (,) derivation <$> matchAll equations bindings outputs (withMode Out modes (derivationIndices derivation)) of
                        Nothing -> pure (left, Nothing)
                        Just (derivation, bindings') -> do
                            (left', more) <- premisesFrom left bindings' rest (budget - share)
                            pure (left', fmap (fmap (derivation :)) more)
    -- An index of a rule under the bindings, with "?" where it is not known.
    partial bindings index = case index of
        IVar name -> Map.findWithDefault unknown name bindings
        ICon name arguments -> ICon name (map (partial bindings) arguments)
        ICall _ _ -> fromMaybe unknown (valueOf equations bindings index)
    matchWanted bindings patterns wanted = foldM (\current (pattern, want) -> matchPartial current pattern want) bindings (zip patterns wanted)
    -- Match an index of a rule against a wanted output. A variable binds only to a known (ground) part.
    matchPartial bindings pattern want
        | want == unknown = Just bindings
        | otherwise = case pattern of
            IVar name -> case Map.lookup name bindings of
                Just bound
                    | fits bound want -> Just bindings
                    | otherwise -> Nothing
                Nothing
                    | ground want -> Just (Map.insert name want bindings)
                    | otherwise -> Just bindings
            ICon name patterns
                | ICon name' wants <- want
                , name == name'
                , length patterns == length wants ->
                    matchWanted bindings patterns wants
                | otherwise -> Nothing
            ICall _ _
                | Just value <- valueOf equations bindings pattern -> if fits value want then Just bindings else Nothing
                | otherwise -> Just bindings
    -- Whether a ground index term fits a wanted output.
    fits value want
        | want == unknown = True
        | ICon name wants <- want
        , ICon name' values <- value =
            name == name' && length wants == length values && and (zipWith fits values wants)
        | otherwise = value == want
