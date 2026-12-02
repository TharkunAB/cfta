{-# LANGUAGE PatternSynonyms #-}

{- | Slotted e-graphs: first-class support for bound variables in e-graphs.

This module implements sorted slotted e-graphs following Schneider, Rossel,
Shaikhha, Goens, Koehler, and Steuwer (PLDI 2025, "Slotted E-Graphs:
First-Class Support for (Bound) Variables in E-Graphs").

In a standard e-graph, alpha-equivalent terms such as @\\x -> f x y@ and
@\\z -> f z w@ have different e-nodes and cannot share structure. A slotted
e-graph parameterizes each e-class by a finite set of public 'Slot's that
abstract over the free variables of its terms, and optionally by a hash-consed
sort term (as in "Data.CFTA.EGraph"):

* Every reference to an e-class is an 'AppliedId', pairing a 'ClassId' with a
  'SlotMap' from the e-class's public slots to the caller's slots.
* Every e-node factors uniquely via 'shapeOf' into a canonical shape (with
  public slots numbered @0, 1, ...@ in first-occurrence order and bound slots
  normalized to a private slot) and a renaming 'SlotMap'.
* The union-find stores an 'AppliedId' per merged e-class so slot maps compose
  through 'findApplied'.
* Merging two 'AppliedId's whose images differ prunes redundant slots (for
  example, merging @mul x 0@ with @0@ removes @x@'s slot) and propagates the
  pruned slot set upward during 'rebuildSlotted'. Two e-classes with distinct
  sorts never merge.
* Merging an e-class with itself under a permuted 'SlotMap' (for example,
  @add x y = add y x@) records a permutation in the e-class's automorphism
  'PermGroup' and canonicalizes 'AppliedId's to the lexicographically smallest
  member of their group orbit.
* 'ematchSlotted' and 'slottedRewriteWhen' support declarative slotted pattern
  matching with binder-aware slot bindings, sort patterns, and O(1) freshness
  side conditions.
-}
module Data.CFTA.SlottedEGraph (
    -- * Slots and slot maps
    Slot (..),
    SlotMap,
    emptySM,
    fromListSM,
    toListSM,
    lookupSM,
    domainSM,
    codomainSM,
    slotInCodomain,
    idSM,
    composeSM,
    invertSM,
    restrictSM,

    -- * Automorphism permutation groups
    PermGroup,
    trivialGroup,
    groupSize,
    groupElems,
    addGenerator,
    restrictGroup,

    -- * Slotted terms, nodes, and applied e-class references
    ClassId (..),
    AppliedId (..),
    SlottedTerm (..),
    SlottedNode (..),
    shapeOf,

    -- * Sorted slotted e-graphs
    SlottedEGraph,
    emptySlottedEGraph,
    slottedClassCount,
    slottedNodeCount,
    slotsOf,
    sortOfSlotted,
    symmetriesOf,
    findApplied,
    equivalentApplied,
    addSlottedNode,
    addSlottedNodeWithSort,
    addSlottedTerm,
    addSlottedTermWithSort,
    mergeApplied,
    mergeAppliedMaybe,
    rebuildSlotted,
    slottedNodesOf,

    -- * Slotted patterns and matching
    SlottedPattern (..),
    SlottedMatch (..),
    ematchSlotted,
    instantiateSlotted,
    slottedRewrite,
    slottedRewriteWhen,

    -- * Higher-order rewrites and saturation
    SlottedLimits (..),
    defaultSlottedLimits,
    SlottedRule (..),
    substApplied,
    applyBetaStep,
    applyEtaStep,
    saturateSlotted,
    extractSlotted,
) where

import Control.Monad (foldM)
import qualified Data.HashMap.Strict as HashMap
import qualified Data.HashSet as HashSet
import Data.Hashable (Hashable (..))
import qualified Data.IntMap.Strict as IntMap
import qualified Data.IntSet as IntSet
import Data.List (minimumBy, sortOn)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)
import qualified Data.Set as Set

import qualified Data.CFTA.EGraph as EG
import Data.CFTA.Term (Term, pattern Node)

{- Note [Slotted canonicalization and private binder slot]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Every 'SlottedNode' stored in the hash-cons ('sgMemo') is in canonical shape:
  * Its public (free) slots are numbered @Slot 0, Slot 1, ...@ in deterministic
    left-to-right first-occurrence order.
  * For a binder node @SBind f b outer body@, the bound slot @b@ is normalized
    to 'privateBoundSlot' (@Slot (-1)@). Because each 'SlottedNode' introduces
    at most one binder at its root, @Slot (-1)@ never collides with any public
    slot @Slot 0, Slot 1, ...@.

'shapeOf' returns @(canonicalShape, publicMap)@ where @publicMap@ maps each
canonical public slot @Slot i@ back to the caller's original slot. Two
alpha-equivalent nodes produce identical canonical shapes and share one e-class.
-}

{- Note [Redundant slots and self-symmetries]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
When merging @AppliedId c1 m1@ and @AppliedId c2 m2@ (already canonicalized):
  * If @scSort c1 /= scSort c2@, the merge is rejected.
  * Let @shared = codomainSM m1 `IntSet.intersection` codomainSM m2@.
  * Any slot of @c1@ mapped outside @shared@ by @m1@ (or of @c2@ outside
    @shared@ by @m2@) cannot affect the value of the e-class; it is redundant.
  * When @c1 /= c2@: we retain the larger class @cBig@, restrict its slot set
    to @kept = {s in slots(cBig) | mBig(s) in shared}@, and set
    @uf[cSmall] = AppliedId cBig relMap@ where @relMap(s) = mSmall^-1 (mBig s)@
    for @s in kept@. Then @composeSM mSmall relMap == restrictSM kept mBig@.
  * When @c1 == c2@: we iterate to the greatest subset @kept <= slots(c1)@
    such that @m1(kept) == m2(kept)@. Any dropped slot is pruned from @c1@.
    On @kept@, @perm(s) = m1^-1 (m2 s)@ is a bijection (an automorphism of @c1@),
    which we add as a generator to @scGroup c1@.
  * 'findApplied' normalizes every returned 'AppliedId c m' by taking the
    lexicographically smallest @composeSM m g@ for @g in scGroup c@.
-}

-- | Abstract variable slot identifier. Non-negative slots are public; @Slot (-1)@ is the canonical bound slot.
newtype Slot = Slot {unSlot :: Int}
    deriving (Eq, Ord, Show, Hashable)

privateBoundSlot :: Slot
privateBoundSlot = Slot (-1)

-- | Finite injective map from target e-class slots to caller slots.
newtype SlotMap = SlotMap {unSlotMap :: IntMap.IntMap Slot}
    deriving (Eq, Ord, Show)

instance Hashable SlotMap where
    hashWithSalt salt (SlotMap m) = hashWithSalt salt (IntMap.toAscList m)

-- | Empty slot map.
emptySM :: SlotMap
emptySM = SlotMap IntMap.empty

-- | Build a slot map from @(from, to)@ pairs.
fromListSM :: [(Slot, Slot)] -> SlotMap
fromListSM pairs = SlotMap (IntMap.fromList [(k, v) | (Slot k, v) <- pairs])

-- | List all @(from, to)@ pairs in ascending key order.
toListSM :: SlotMap -> [(Slot, Slot)]
toListSM (SlotMap m) = [(Slot k, v) | (k, v) <- IntMap.toAscList m]

-- | Look up a slot in a slot map.
lookupSM :: Slot -> SlotMap -> Maybe Slot
lookupSM (Slot k) (SlotMap m) = IntMap.lookup k m

-- | Domain of a slot map as a set of slot numbers.
domainSM :: SlotMap -> IntSet.IntSet
domainSM (SlotMap m) = IntMap.keysSet m

-- | Codomain (image) of a slot map as a set of slot numbers.
codomainSM :: SlotMap -> IntSet.IntSet
codomainSM (SlotMap m) = IntSet.fromList [v | Slot v <- IntMap.elems m]

-- | Test whether a slot appears in the image (codomain) of a slot map.
slotInCodomain :: Slot -> SlotMap -> Bool
slotInCodomain (Slot s) m = IntSet.member s (codomainSM m)

-- | Identity slot map on a set of slot numbers.
idSM :: IntSet.IntSet -> SlotMap
idSM ks = SlotMap (IntMap.fromSet Slot ks)

{- | Compose two slot maps: @(composeSM outer inner) s = outer (inner s)@.
Entries whose intermediate slot is absent from @outer@ are dropped.
-}
composeSM :: SlotMap -> SlotMap -> SlotMap
composeSM (SlotMap outer) (SlotMap inner) =
    SlotMap (IntMap.mapMaybe (\(Slot mid) -> IntMap.lookup mid outer) inner)

-- | Invert an injective slot map.
invertSM :: SlotMap -> SlotMap
invertSM (SlotMap m) = SlotMap (IntMap.fromList [(v, Slot k) | (k, Slot v) <- IntMap.toList m])

-- | Restrict the domain of a slot map to the given set of slot numbers.
restrictSM :: IntSet.IntSet -> SlotMap -> SlotMap
restrictSM ks (SlotMap m) = SlotMap (IntMap.restrictKeys m ks)

-- ---------------------------------------------------------------------------
-- Finite automorphism permutation groups
-- ---------------------------------------------------------------------------

-- | Finite group of slot permutations on an e-class, stored as a closed set of bijective 'SlotMap's.
newtype PermGroup = PermGroup {unPermGroup :: Set.Set SlotMap}
    deriving (Eq, Show)

-- | Maximum permutation group size retained per e-class (5! = 120).
maxGroupSize :: Int
maxGroupSize = 120

-- | Trivial group containing only the identity permutation on the given slots.
trivialGroup :: IntSet.IntSet -> PermGroup
trivialGroup ks = PermGroup (Set.singleton (idSM ks))

-- | Order (number of elements) of a permutation group.
groupSize :: PermGroup -> Int
groupSize (PermGroup gs) = Set.size gs

-- | Elements of a permutation group.
groupElems :: PermGroup -> [SlotMap]
groupElems (PermGroup gs) = Set.toList gs

-- | Add a generator permutation and close under composition and inversion up to 'maxGroupSize'.
addGenerator :: SlotMap -> PermGroup -> PermGroup
addGenerator gen (PermGroup gs0)
    | Set.member gen gs0 = PermGroup gs0
    | otherwise = PermGroup (close (Set.insert gen (Set.insert (invertSM gen) gs0)))
  where
    close gs
        | Set.size gs >= maxGroupSize = gs
        | otherwise =
            let products =
                    Set.fromList
                        [ composeSM a b
                        | a <- Set.toList gs
                        , b <- Set.toList gs
                        ]
                gs' = Set.union gs products
             in if Set.size gs' == Set.size gs || Set.size gs' > maxGroupSize
                    then gs
                    else close gs'

-- | Restrict a permutation group to permutations that map a slot subset @kept@ into itself.
restrictGroup :: IntSet.IntSet -> PermGroup -> PermGroup
restrictGroup kept (PermGroup gs) =
    let surviving =
            Set.fromList
                [ restrictSM kept g
                | g <- Set.toList gs
                , let img = codomainSM (restrictSM kept g)
                , img == kept
                ]
     in PermGroup (Set.insert (idSM kept) surviving)

-- ---------------------------------------------------------------------------
-- Hash-consed sorts
-- ---------------------------------------------------------------------------

-- | A hash-consed sort node. Identity 0 represents no sort.
data SortNode s = SortNode !s ![Int]
    deriving (Eq, Show)

instance (Hashable s) => Hashable (SortNode s) where
    hashWithSalt salt (SortNode s ks) = salt `hashWithSalt` s `hashWithSalt` ks

-- ---------------------------------------------------------------------------
-- Slotted terms, e-nodes, and canonical shapes
-- ---------------------------------------------------------------------------

-- | Identity of a slotted e-class.
newtype ClassId = ClassId {unClassId :: Int}
    deriving (Eq, Ord, Show, Hashable)

-- | Reference to a slotted e-class instantiated with a 'SlotMap' from its public slots to caller slots.
data AppliedId = AppliedId
    { aiClass :: !ClassId
    , aiMap :: !SlotMap
    }
    deriving (Eq, Ord, Show)

instance Hashable AppliedId where
    hashWithSalt salt (AppliedId c m) = salt `hashWithSalt` c `hashWithSalt` m

-- | Explicit slotted term tree for adding and extracting higher-order expressions.
data SlottedTerm f
    = STVar !Slot
    | STApp !f ![SlottedTerm f]
    | STBind !f !Slot ![SlottedTerm f] !(SlottedTerm f)
    deriving (Eq, Ord, Show)

-- | One slotted e-node with 'AppliedId' children.
data SlottedNode f
    = SVar !Slot
    | SApp !f ![AppliedId]
    | SBind !f !Slot ![AppliedId] !AppliedId
    deriving (Eq, Ord, Show)

instance (Hashable f) => Hashable (SlottedNode f) where
    hashWithSalt salt = \case
        SVar s -> salt `hashWithSalt` (0 :: Int) `hashWithSalt` s
        SApp f cs -> salt `hashWithSalt` (1 :: Int) `hashWithSalt` f `hashWithSalt` cs
        SBind f b outer body ->
            salt `hashWithSalt` (2 :: Int) `hashWithSalt` f `hashWithSalt` b `hashWithSalt` outer `hashWithSalt` body

-- | Hash-cons key pairing a canonical shape with its sort identity.
data MemoKey f = MemoKey !Int !(SlottedNode f)
    deriving (Eq)

instance (Hashable f) => Hashable (MemoKey f) where
    hashWithSalt salt (MemoKey k n) = salt `hashWithSalt` k `hashWithSalt` n

-- | Canonicalize a 'SlottedNode' into @(canonicalShape, publicMap)@. See Note [Slotted canonicalization and private binder slot].
shapeOf :: SlottedNode f -> (SlottedNode f, SlotMap)
shapeOf node = case node of
    SVar s ->
        (SVar (Slot 0), fromListSM [(Slot 0, s)])
    SApp f args ->
        let (args', (_, toOrig)) = mapAccumArgs Nothing args (IntMap.empty, IntMap.empty)
         in (SApp f args', SlotMap toOrig)
    SBind f b outer body ->
        let (outer', st1) = mapAccumArgs Nothing outer (IntMap.empty, IntMap.empty)
            (body', (_, toOrig)) = mapAccumApplied (Just b) body st1
         in (SBind f privateBoundSlot outer' body', SlotMap toOrig)
  where
    mapAccumArgs _ [] st = ([], st)
    mapAccumArgs mbBound (a : as) st =
        let (a', st1) = mapAccumApplied mbBound a st
            (as', st2) = mapAccumArgs mbBound as st1
         in (a' : as', st2)

    mapAccumApplied mbBound (AppliedId c (SlotMap m)) st0 =
        let (pairs, st1) =
                foldl'
                    ( \(acc, st) (k, origSlot) ->
                        let (canonSlot, st') = renameSlot mbBound origSlot st
                         in ((k, canonSlot) : acc, st')
                    )
                    ([], st0)
                    (IntMap.toAscList m)
         in (AppliedId c (SlotMap (IntMap.fromList pairs)), st1)

    renameSlot mbBound orig@(Slot o) st@(toCanon, toOrig)
        | mbBound == Just orig = (privateBoundSlot, st)
        | otherwise = case IntMap.lookup o toCanon of
            Just canon -> (canon, st)
            Nothing ->
                let nextIdx = IntMap.size toCanon
                    canon = Slot nextIdx
                 in (canon, (IntMap.insert o canon toCanon, IntMap.insert nextIdx orig toOrig))

-- ---------------------------------------------------------------------------
-- Sorted slotted e-graph data structure
-- ---------------------------------------------------------------------------

data SClass f = SClass
    { scSlots :: !IntSet.IntSet
    , scGroup :: !PermGroup
    , scSort :: !Int
    , scNodes :: ![SlottedNode f]
    , scUsers :: ![(Int, SlottedNode f, ClassId)]
    , scSize :: !Int
    }

-- | Persistent sorted slotted e-graph over sort symbols @s@ and term symbols @f@.
data SlottedEGraph s f = SlottedEGraph
    { sgUF :: !(IntMap.IntMap AppliedId)
    -- ^ Non-root classes point to @(parent, relMap)@ with @relMap : slots(parent) -> slots(class)@.
    , sgClasses :: !(IntMap.IntMap (SClass f))
    , sgMemo :: !(HashMap.HashMap (MemoKey f) AppliedId)
    -- ^ Maps each @(sortId, canonicalShape)@ to the root 'AppliedId' representing it.
    , sgSortIds :: !(HashMap.HashMap (SortNode s) Int)
    , sgSortNodes :: !(IntMap.IntMap (SortNode s))
    , sgPending :: ![ClassId]
    , sgNextClass :: !Int
    , sgFreshSlot :: !Int
    }

-- | Empty sorted slotted e-graph.
emptySlottedEGraph :: SlottedEGraph s f
emptySlottedEGraph =
    SlottedEGraph
        { sgUF = IntMap.empty
        , sgClasses = IntMap.empty
        , sgMemo = HashMap.empty
        , sgSortIds = HashMap.empty
        , sgSortNodes = IntMap.empty
        , sgPending = []
        , sgNextClass = 0
        , sgFreshSlot = 1000
        }

-- | Number of active root e-classes.
slottedClassCount :: SlottedEGraph s f -> Int
slottedClassCount = IntMap.size . sgClasses

-- | Total number of canonical slotted e-nodes across all e-classes.
slottedNodeCount :: SlottedEGraph s f -> Int
slottedNodeCount g = sum [length (scNodes sc) | sc <- IntMap.elems (sgClasses g)]

-- | Public slot set of an e-class.
slotsOf :: SlottedEGraph s f -> ClassId -> IntSet.IntSet
slotsOf g c =
    let ClassId r = aiClass (findApplied g (AppliedId c emptySM))
     in maybe IntSet.empty scSlots (IntMap.lookup r (sgClasses g))

-- | Sort term of an e-class, or 'Nothing' when unsorted.
sortOfSlotted :: SlottedEGraph s f -> ClassId -> Maybe (Term s)
sortOfSlotted g c = do
    let ClassId r = aiClass (findApplied g (AppliedId c emptySM))
    sc <- IntMap.lookup r (sgClasses g)
    sortTermOf g (scSort sc)

sortTermOf :: SlottedEGraph s f -> Int -> Maybe (Term s)
sortTermOf g k = case IntMap.lookup k (sgSortNodes g) of
    Nothing -> Nothing
    Just (SortNode s ks) -> Node s <$> traverse (sortTermOf g) ks

internSort :: (Hashable s) => Term s -> SlottedEGraph s f -> (Int, SlottedEGraph s f)
internSort (Node s ts) g0 =
    let (ks, g1) = foldr (\t (acc, h) -> let (k, h') = internSort t h in (k : acc, h')) ([], g0) ts
     in internSortNode (SortNode s ks) g1

internSortNode :: (Hashable s) => SortNode s -> SlottedEGraph s f -> (Int, SlottedEGraph s f)
internSortNode n g = case HashMap.lookup n (sgSortIds g) of
    Just k -> (k, g)
    Nothing ->
        let k = maybe 1 ((+ 1) . fst) (IntMap.lookupMax (sgSortNodes g))
         in ( k
            , g
                { sgSortIds = HashMap.insert n k (sgSortIds g)
                , sgSortNodes = IntMap.insert k n (sgSortNodes g)
                }
            )

-- | Automorphism symmetry group of an e-class.
symmetriesOf :: SlottedEGraph s f -> ClassId -> PermGroup
symmetriesOf g c =
    let ClassId r = aiClass (findApplied g (AppliedId c emptySM))
     in maybe (trivialGroup IntSet.empty) scGroup (IntMap.lookup r (sgClasses g))

-- | Canonical e-nodes stored in an e-class.
slottedNodesOf :: SlottedEGraph s f -> ClassId -> [SlottedNode f]
slottedNodesOf g c =
    let ClassId r = aiClass (findApplied g (AppliedId c emptySM))
     in maybe [] scNodes (IntMap.lookup r (sgClasses g))

-- | Chase union-find with slot-map composition and orbit-canonicalize modulo the root's 'PermGroup'.
findApplied :: SlottedEGraph s f -> AppliedId -> AppliedId
findApplied g = orbitCanon . chase
  where
    chase (AppliedId (ClassId i) m) = case IntMap.lookup i (sgUF g) of
        Nothing ->
            let kept = maybe (domainSM m) scSlots (IntMap.lookup i (sgClasses g))
             in AppliedId (ClassId i) (restrictSM kept m)
        Just (AppliedId parent relMap) ->
            chase (AppliedId parent (composeSM m relMap))

    orbitCanon (AppliedId c@(ClassId i) m) = case IntMap.lookup i (sgClasses g) of
        Nothing -> AppliedId c m
        Just sc ->
            let kept = scSlots sc
                m0 = restrictSM kept m
                candidates = [composeSM m0 perm | perm <- groupElems (scGroup sc)]
             in AppliedId c (minimumBy compare candidates)

-- | Test whether two 'AppliedId's denote the same e-class under the same slot instantiation (up to symmetries).
equivalentApplied :: SlottedEGraph s f -> AppliedId -> AppliedId -> Bool
equivalentApplied g a b = findApplied g a == findApplied g b

canonNode :: SlottedEGraph s f -> SlottedNode f -> SlottedNode f
canonNode g = \case
    SVar s -> SVar s
    SApp f args -> SApp f (map (findApplied g) args)
    SBind f b outer body -> SBind f b (map (findApplied g) outer) (findApplied g body)

nodeChildClasses :: SlottedNode f -> [ClassId]
nodeChildClasses = \case
    SVar _ -> []
    SApp _ args -> map aiClass args
    SBind _ _ outer body -> map aiClass (outer ++ [body])

-- | Add an unsorted 'SlottedNode' and return its canonical 'AppliedId'.
addSlottedNode :: (Hashable f) => SlottedNode f -> SlottedEGraph s f -> (AppliedId, SlottedEGraph s f)
addSlottedNode = addSlottedNodeWithSortId 0

-- | Add a 'SlottedNode' with an optional sort term and return its canonical 'AppliedId'.
addSlottedNodeWithSort ::
    (Hashable s, Hashable f) =>
    Maybe (Term s) ->
    SlottedNode f ->
    SlottedEGraph s f ->
    (AppliedId, SlottedEGraph s f)
addSlottedNodeWithSort mbSort raw g0 =
    let (sortId, g1) = maybe (0, g0) (`internSort` g0) mbSort
     in addSlottedNodeWithSortId sortId raw g1

addSlottedNodeWithSortId ::
    (Hashable f) =>
    Int ->
    SlottedNode f ->
    SlottedEGraph s f ->
    (AppliedId, SlottedEGraph s f)
addSlottedNodeWithSortId sortId raw g0 =
    let cnode = canonNode g0 raw
        (shape, pubMap) = shapeOf cnode
        mkey = MemoKey sortId shape
     in case HashMap.lookup mkey (sgMemo g0) of
            Just (AppliedId c baseMap) ->
                let aid = findApplied g0 (AppliedId c (composeSM pubMap baseMap))
                 in (aid, g0)
            Nothing ->
                let cid@(ClassId i) = ClassId (sgNextClass g0)
                    pubSlots = domainSM pubMap
                    sc =
                        SClass
                            { scSlots = pubSlots
                            , scGroup = trivialGroup pubSlots
                            , scSort = sortId
                            , scNodes = [shape]
                            , scUsers = []
                            , scSize = 1
                            }
                    baseAid = AppliedId cid (idSM pubSlots)
                    addUse (ClassId childIdx) =
                        IntMap.adjust (\c -> c{scUsers = (sortId, shape, cid) : scUsers c}) childIdx
                    classes1 = IntMap.insert i sc (sgClasses g0)
                    classes2 = foldr addUse classes1 (nodeChildClasses shape)
                    g1 =
                        g0
                            { sgClasses = classes2
                            , sgMemo = HashMap.insert mkey baseAid (sgMemo g0)
                            , sgNextClass = i + 1
                            }
                 in (AppliedId cid pubMap, g1)

-- | Add an unsorted 'SlottedTerm' bottom-up and return its 'AppliedId'.
addSlottedTerm :: (Hashable f) => SlottedTerm f -> SlottedEGraph s f -> (AppliedId, SlottedEGraph s f)
addSlottedTerm term g0 = case term of
    STVar s -> addSlottedNode (SVar s) g0
    STApp f args ->
        let (aids, g1) = foldr (\t (acc, h) -> let (a, h') = addSlottedTerm t h in (a : acc, h')) ([], g0) args
         in addSlottedNode (SApp f aids) g1
    STBind f b outer body ->
        let (outerAids, g1) = foldr (\t (acc, h) -> let (a, h') = addSlottedTerm t h in (a : acc, h')) ([], g0) outer
            (bodyAid, g2) = addSlottedTerm body g1
         in addSlottedNode (SBind f b outerAids bodyAid) g2

-- | Add a 'SlottedTerm' with an optional root sort (subterms unsorted unless added individually).
addSlottedTermWithSort ::
    (Hashable s, Hashable f) =>
    Maybe (Term s) ->
    SlottedTerm f ->
    SlottedEGraph s f ->
    (AppliedId, SlottedEGraph s f)
addSlottedTermWithSort mbSort term g0 = case term of
    STVar s -> addSlottedNodeWithSort mbSort (SVar s) g0
    STApp f args ->
        let (aids, g1) = foldr (\t (acc, h) -> let (a, h') = addSlottedTerm t h in (a : acc, h')) ([], g0) args
         in addSlottedNodeWithSort mbSort (SApp f aids) g1
    STBind f b outer body ->
        let (outerAids, g1) = foldr (\t (acc, h) -> let (a, h') = addSlottedTerm t h in (a : acc, h')) ([], g0) outer
            (bodyAid, g2) = addSlottedTerm body g1
         in addSlottedNodeWithSort mbSort (SBind f b outerAids bodyAid) g2

{- | Merge two 'AppliedId's, pruning redundant slots and recording self-symmetries, then rebuild.
Returns 'Nothing' if the two e-classes have different sorts.
-}
mergeAppliedMaybe :: (Hashable f) => AppliedId -> AppliedId -> SlottedEGraph s f -> Maybe (SlottedEGraph s f)
mergeAppliedMaybe a b g0 = case unionApplied a b g0 of
    Nothing -> Nothing
    Just (_, g1) -> Just (rebuildSlotted g1)

-- | Convenience wrapper around 'mergeAppliedMaybe' that leaves the graph unchanged on a sort mismatch.
mergeApplied :: (Hashable f) => AppliedId -> AppliedId -> SlottedEGraph s f -> SlottedEGraph s f
mergeApplied a b g0 = fromMaybe g0 (mergeAppliedMaybe a b g0)

-- | Union two 'AppliedId's without rebuilding yet. Returns 'Nothing' on sort mismatch, or @Just (changed, g')@.
unionApplied :: AppliedId -> AppliedId -> SlottedEGraph s f -> Maybe (Bool, SlottedEGraph s f)
unionApplied a0 b0 g0
    | a == b = Just (False, g0)
    | ca == cb = Just (handleSelfUnion ca ma mb g0)
    | otherwise = handleDistinctUnion ca ma cb mb g0
  where
    a@(AppliedId ca ma) = findApplied g0 a0
    b@(AppliedId cb mb) = findApplied g0 b0

handleSelfUnion :: ClassId -> SlotMap -> SlotMap -> SlottedEGraph s f -> (Bool, SlottedEGraph s f)
handleSelfUnion cid@(ClassId i) m1 m2 g0 = case IntMap.lookup i (sgClasses g0) of
    Nothing -> (False, g0)
    Just sc ->
        let slots0 = scSlots sc
            kept = stableSubset slots0
            pruned = kept /= slots0
            m1Kept = restrictSM kept m1
            m2Kept = restrictSM kept m2
            perm = composeSM (invertSM m1Kept) m2Kept
            grp1 = if pruned then restrictGroup kept (scGroup sc) else scGroup sc
            grp2 =
                if domainSM perm == kept && codomainSM perm == kept
                    then addGenerator perm grp1
                    else grp1
            grpChanged = groupSize grp2 /= groupSize (scGroup sc)
         in if not pruned && not grpChanged
                then (False, g0)
                else
                    let sc' = sc{scSlots = kept, scGroup = grp2}
                        g1 =
                            g0
                                { sgClasses = IntMap.insert i sc' (sgClasses g0)
                                , sgPending = cid : sgPending g0
                                }
                     in (True, g1)
  where
    stableSubset s =
        let img1 = codomainSM (restrictSM s m1)
            img2 = codomainSM (restrictSM s m2)
            common = IntSet.intersection img1 img2
            s' =
                IntSet.filter
                    ( \k -> case (lookupSM (Slot k) m1, lookupSM (Slot k) m2) of
                        (Just (Slot v1), Just (Slot v2)) -> IntSet.member v1 common && IntSet.member v2 common
                        _ -> False
                    )
                    s
         in if s' == s then s else stableSubset s'

handleDistinctUnion ::
    ClassId ->
    SlotMap ->
    ClassId ->
    SlotMap ->
    SlottedEGraph s f ->
    Maybe (Bool, SlottedEGraph s f)
handleDistinctUnion c1@(ClassId i1) m1 c2@(ClassId i2) m2 g0 =
    case (IntMap.lookup i1 (sgClasses g0), IntMap.lookup i2 (sgClasses g0)) of
        (Just sc1, Just sc2)
            | scSort sc1 /= scSort sc2 -> Nothing
            | otherwise ->
                let shared = IntSet.intersection (codomainSM m1) (codomainSM m2)
                    (cBig@(ClassId iBig), scBig, mBig, iSmall, scSmall, mSmall) =
                        if scSize sc1 >= scSize sc2
                            then (c1, sc1, m1, i2, sc2, m2)
                            else (c2, sc2, m2, i1, sc1, m1)
                    keptBig =
                        IntSet.filter
                            (\k -> maybe False (\(Slot v) -> IntSet.member v shared) (lookupSM (Slot k) mBig))
                            (scSlots scBig)
                    relMap = composeSM (invertSM mSmall) (restrictSM keptBig mBig)
                    grpBig0 = restrictGroup keptBig (scGroup scBig)
                    invRel = invertSM relMap
                    grpBig1 =
                        foldl'
                            ( \grp gSmall ->
                                let conj = composeSM invRel (composeSM gSmall relMap)
                                 in if domainSM conj == keptBig && codomainSM conj == keptBig
                                        then addGenerator conj grp
                                        else grp
                            )
                            grpBig0
                            (groupElems (scGroup scSmall))
                    prunedSmall = IntSet.difference (scSlots scSmall) (domainSM invRel)
                    redundantRename =
                        IntMap.fromList
                            [ (s, Slot (-2 - idx))
                            | (idx, s) <- zip [0 :: Int ..] (IntSet.toAscList prunedSmall)
                            ]
                    SlotMap invRelMap = invRel
                    fullRename = SlotMap (IntMap.union invRelMap redundantRename)
                    renamedSmallNodes = map (renameNodeSlots fullRename) (scNodes scSmall)
                    joined =
                        SClass
                            { scSlots = keptBig
                            , scGroup = grpBig1
                            , scSort = scSort scBig
                            , scNodes = scNodes scBig ++ renamedSmallNodes
                            , scUsers = scUsers scBig ++ scUsers scSmall
                            , scSize = scSize scBig + scSize scSmall
                            }
                    g1 =
                        g0
                            { sgUF = IntMap.insert iSmall (AppliedId cBig relMap) (sgUF g0)
                            , sgClasses = IntMap.insert iBig joined (IntMap.delete iSmall (sgClasses g0))
                            , sgPending = cBig : sgPending g0
                            }
                 in Just (True, g1)
        _ -> Nothing

-- | Rename the public slots of a 'SlottedNode' according to a 'SlotMap' (leaving bound slot unchanged).
renameNodeSlots :: SlotMap -> SlottedNode f -> SlottedNode f
renameNodeSlots sm = \case
    SVar s -> SVar (renameOne s)
    SApp f args -> SApp f (map renameApp args)
    SBind f b outer body -> SBind f b (map renameApp outer) (renameApp body)
  where
    renameOne s
        | s == privateBoundSlot = privateBoundSlot
        | otherwise = fromMaybe s (lookupSM s sm)
    renameApp (AppliedId c (SlotMap m)) = AppliedId c (SlotMap (IntMap.map renameOne m))

-- | Restore hash-cons congruence, slot pruning, and orbit canonicalization after merges.
rebuildSlotted :: (Hashable f) => SlottedEGraph s f -> SlottedEGraph s f
rebuildSlotted g0 = case sgPending g0 of
    [] -> canonicalizeRows g0
    todo ->
        let roots = IntSet.toList (IntSet.fromList [unClassId (aiClass (findApplied g0 (AppliedId c emptySM))) | c <- todo])
            g1 = foldl' repairClass g0{sgPending = []} roots
         in rebuildSlotted g1
  where
    repairClass g i0 =
        let ClassId i = aiClass (findApplied g (AppliedId (ClassId i0) emptySM))
         in case IntMap.lookup i (sgClasses g) of
                Nothing -> g
                Just sc ->
                    let users = scUsers sc
                        g1 = g{sgClasses = IntMap.insert i sc{scUsers = []} (sgClasses g)}
                        (g2, users') = foldl' repairUser (g1, []) users
                        ClassId rAfter = aiClass (findApplied g2 (AppliedId (ClassId i) emptySM))
                     in g2
                            { sgClasses =
                                IntMap.adjust
                                    (\sc' -> sc'{scUsers = users' ++ scUsers sc'})
                                    rAfter
                                    (sgClasses g2)
                            }

    chaseOwner g cid@(ClassId i) = case IntMap.lookup i (sgUF g) of
        Nothing ->
            let ks = maybe IntSet.empty scSlots (IntMap.lookup i (sgClasses g))
             in AppliedId cid (idSM ks)
        Just (AppliedId parent relMap) ->
            let AppliedId root rootToParent = chaseOwner g parent
             in AppliedId root (composeSM relMap rootToParent)

    repairUser (g0', keptUsers) (sortId, oldNode, owner) =
        let cnode = canonNode g0' oldNode
            (shape, pubMap) = shapeOf cnode
            AppliedId ownerRoot ownerRelMap = chaseOwner g0' owner
            m = composeSM (invertSM pubMap) ownerRelMap
            (g, ownerRootAid) =
                let kept = domainSM m
                    ClassId rIdx = ownerRoot
                 in case IntMap.lookup rIdx (sgClasses g0') of
                        Just sc
                            | kept /= scSlots sc ->
                                let sc' = sc{scSlots = kept, scGroup = restrictGroup kept (scGroup sc)}
                                    gPruned =
                                        g0'
                                            { sgClasses = IntMap.insert rIdx sc' (sgClasses g0')
                                            , sgPending = ownerRoot : sgPending g0'
                                            }
                                 in (gPruned, findApplied gPruned (AppliedId ownerRoot m))
                        _ -> (g0', findApplied g0' (AppliedId ownerRoot m))
            memo1 = HashMap.delete (MemoKey sortId oldNode) (sgMemo g)
            mkey = MemoKey sortId shape
         in case HashMap.lookup mkey memo1 of
                Just existingAid ->
                    let g1 = maybe g{sgMemo = memo1} snd (unionApplied ownerRootAid existingAid g{sgMemo = memo1})
                     in (g1, (sortId, cnode, owner) : keptUsers)
                Nothing ->
                    let g1 = g{sgMemo = HashMap.insert mkey ownerRootAid memo1}
                     in (g1, (sortId, cnode, owner) : keptUsers)

    canonicalizeRows g =
        g
            { sgClasses =
                IntMap.map
                    (\sc -> sc{scNodes = dedupe [canonNode g n | n <- scNodes sc]})
                    (sgClasses g)
            }
    dedupe = go HashSet.empty []
      where
        go _ acc [] = reverse acc
        go seen acc (x : xs)
            | HashSet.member x seen = go seen acc xs
            | otherwise = go (HashSet.insert x seen) (x : acc) xs

-- ---------------------------------------------------------------------------
-- Slotted pattern matching (ematchSlotted) and declarative rules
-- ---------------------------------------------------------------------------

-- | Pattern over slotted e-graphs with optional sort patterns and binder slot variables.
data SlottedPattern s f
    = -- | Pattern variable matching any 'AppliedId'.
      SPVar !String
    | -- | Variable-occurrence pattern matching @SVar s@ and binding slot variable @name -> s@.
      SPSlotVar !String
    | -- | Symbol application pattern.
      SPApp !f ![SlottedPattern s f]
    | -- | Binder pattern @SPBind f slotVarName outerPats bodyPat@.
      SPBind !f !String ![SlottedPattern s f] !(SlottedPattern s f)
    | -- | Pattern annotated with a sort pattern.
      SPSorted !(EG.SortPattern s) !(SlottedPattern s f)
    deriving (Eq, Show)

-- | Result of matching a 'SlottedPattern' against a 'SlottedEGraph'.
data SlottedMatch = SlottedMatch
    { smTerms :: !(Map.Map String AppliedId)
    , smSlots :: !(Map.Map String Slot)
    , smSorts :: !(Map.Map String Int)
    }
    deriving (Eq, Show)

emptySlottedMatch :: SlottedMatch
emptySlottedMatch = SlottedMatch Map.empty Map.empty Map.empty

matchSortPat ::
    (Eq s) => SlottedEGraph s f -> EG.SortPattern s -> Int -> Map.Map String Int -> Maybe (Map.Map String Int)
matchSortPat _ (EG.SVar v) k b
    | k == 0 = Nothing
    | otherwise = case Map.lookup v b of
        Nothing -> Just (Map.insert v k b)
        Just k' | k' == k -> Just b
        _ -> Nothing
matchSortPat g (EG.SNode s ps) k b = case IntMap.lookup k (sgSortNodes g) of
    Just (SortNode s' ks) | s == s' && length ps == length ks -> foldM (\acc (p, k') -> matchSortPat g p k' acc) b (zip ps ks)
    _ -> Nothing

-- | Match a 'SlottedPattern' across all e-classes, returning @(matchedAppliedId, match)@ pairs.
ematchSlotted ::
    (Eq s, Eq f) =>
    SlottedEGraph s f ->
    SlottedPattern s f ->
    [(AppliedId, SlottedMatch)]
ematchSlotted g pat =
    [ (rootAid, m)
    | (i, sc) <- IntMap.toList (sgClasses g)
    , let rootAid = AppliedId (ClassId i) (idSM (scSlots sc))
    , m <- go pat rootAid 20000 emptySlottedMatch
    ]
  where
    go (SPSorted sp inner) aid nextBind m =
        let ClassId i = aiClass (findApplied g aid)
         in case IntMap.lookup i (sgClasses g) of
                Nothing -> []
                Just sc -> case matchSortPat g sp (scSort sc) (smSorts m) of
                    Nothing -> []
                    Just sorts' -> go inner aid nextBind m{smSorts = sorts'}
    go (SPVar name) aid0 _ m =
        let aid = findApplied g aid0
         in case Map.lookup name (smTerms m) of
                Nothing -> [m{smTerms = Map.insert name aid (smTerms m)}]
                Just prev -> [m | prev == aid]
    go (SPSlotVar sname) aid0 _ m =
        let aid = findApplied g aid0
            nodes = slottedNodesOf g (aiClass aid)
         in [ m'
            | SVar s <- nodes
            , Just actual <- [lookupSM s (aiMap aid)]
            , Just m' <- [bindSlot sname actual m]
            ]
    go (SPApp f pats) aid0 nextBind m =
        let aid = findApplied g aid0
            nodes = slottedNodesOf g (aiClass aid)
         in concat
                [ goList pats instArgs nextBind m
                | SApp f' args <- nodes
                , f == f'
                , length args == length pats
                , let instArgs = [AppliedId c (composeSM (aiMap aid) am) | AppliedId c am <- args]
                ]
    go (SPBind f bname outerPats bodyPat) aid0 nextBind m =
        let aid = findApplied g aid0
            nodes = slottedNodesOf g (aiClass aid)
            bFresh = Slot nextBind
         in concat
                [ do
                    m1 <- maybe [] (: []) (bindSlot bname bFresh m)
                    m2 <- goList outerPats instOuter (nextBind + 1) m1
                    go bodyPat instBody (nextBind + 1) m2
                | SBind f' b outer body <- nodes
                , f == f'
                , length outer == length outerPats
                , let SlotMap am = aiMap aid
                      bodyEnv = SlotMap (IntMap.insert (unSlot b) bFresh am)
                      instOuter = [AppliedId c (composeSM (aiMap aid) om) | AppliedId c om <- outer]
                      instBody = AppliedId (aiClass body) (composeSM bodyEnv (aiMap body))
                ]

    goList [] [] _ m = [m]
    goList (p : ps) (a : as) nextBind m = do
        m1 <- go p a nextBind m
        goList ps as nextBind m1
    goList _ _ _ _ = []

    bindSlot name slot m = case Map.lookup name (smSlots m) of
        Nothing -> Just m{smSlots = Map.insert name slot (smSlots m)}
        Just prev -> if prev == slot then Just m else Nothing

-- | Instantiate a 'SlottedPattern' under a 'SlottedMatch', returning its 'AppliedId'.
instantiateSlotted ::
    (Hashable s, Hashable f) =>
    SlottedMatch ->
    Int ->
    SlottedPattern s f ->
    SlottedEGraph s f ->
    Maybe (AppliedId, SlottedEGraph s f)
instantiateSlotted m rootSort pat g0 = go (Just rootSort) pat g0
  where
    go _ (SPSorted sp inner) g = do
        (k, g1) <- instSort sp g
        go (Just k) inner g1
    go _ (SPVar name) g = (\aid -> (aid, g)) <$> Map.lookup name (smTerms m)
    go mbSort (SPSlotVar sname) g = do
        s <- Map.lookup sname (smSlots m)
        pure (addSlottedNodeWithSortId (fromMaybe 0 mbSort) (SVar s) g)
    go mbSort (SPApp f pats) g = do
        (aids, g1) <- instMany pats g
        pure (addSlottedNodeWithSortId (fromMaybe 0 mbSort) (SApp f aids) g1)
    go mbSort (SPBind f bname outerPats bodyPat) g = do
        b <- Map.lookup bname (smSlots m)
        (outerAids, g1) <- instMany outerPats g
        (bodyAid, g2) <- go Nothing bodyPat g1
        pure (addSlottedNodeWithSortId (fromMaybe 0 mbSort) (SBind f b outerAids bodyAid) g2)

    instMany [] g = Just ([], g)
    instMany (p : ps) g = do
        (a, g1) <- go Nothing p g
        (as, g2) <- instMany ps g1
        Just (a : as, g2)

    instSort (EG.SVar v) g = (\k -> (k, g)) <$> Map.lookup v (smSorts m)
    instSort (EG.SNode s ps) g = do
        (ks, g1) <- instSorts ps g
        Just (internSortNode (SortNode s ks) g1)

    instSorts [] g = Just ([], g)
    instSorts (p : ps) g = do
        (k, g1) <- instSort p g
        (ks, g2) <- instSorts ps g1
        Just (k : ks, g2)

-- | Declarative slotted rewrite rule without side conditions.
slottedRewrite ::
    (Hashable s, Hashable f) =>
    SlottedPattern s f ->
    SlottedPattern s f ->
    SlottedRule s f
slottedRewrite lhs rhs = slottedRewriteWhen lhs rhs (const True)

{- | Declarative slotted rewrite rule with a side-condition predicate on the 'SlottedMatch'
(for example, checking O(1) slot freshness @not (slotInCodomain x (aiMap body))@).
-}
slottedRewriteWhen ::
    (Hashable s, Hashable f) =>
    SlottedPattern s f ->
    SlottedPattern s f ->
    (SlottedMatch -> Bool) ->
    SlottedRule s f
slottedRewriteWhen lhs rhs cond = SlottedRule $ \g0 ->
    let matches = [(aid, m) | (aid, m) <- ematchSlotted g0 lhs, cond m]
     in foldl' applyOne (False, g0) matches
  where
    applyOne (changed, g) (lhsAid, m) =
        let ClassId rIdx = aiClass (findApplied g lhsAid)
            rootSort = maybe 0 scSort (IntMap.lookup rIdx (sgClasses g))
         in case instantiateSlotted m rootSort rhs g of
                Nothing -> (changed, g)
                Just (rhsAid, g1) ->
                    case unionApplied lhsAid rhsAid g1 of
                        Just (didMerge, g2) -> (changed || didMerge, g2)
                        Nothing -> (changed, g1)

-- ---------------------------------------------------------------------------
-- Capture-avoiding substitution and higher-order rewriting (beta / eta / rules)
-- ---------------------------------------------------------------------------

-- | Allocate a fresh slot distinct from all previously generated slots.
freshSlot :: SlottedEGraph s f -> (Slot, SlottedEGraph s f)
freshSlot g = (Slot (sgFreshSlot g), g{sgFreshSlot = sgFreshSlot g + 1})

{- | Capture-avoiding substitution: substitute @targetSlot := replacement@ in @body@.
When @targetSlot@ is not in the public slots of @body@, returns @body@ in O(1) time.
Returns 'Nothing' only if every representation of @body@ cycles through @body@
without resolving @targetSlot@.
-}
substApplied ::
    (Hashable f) =>
    Slot ->
    AppliedId ->
    AppliedId ->
    SlottedEGraph s f ->
    Maybe (AppliedId, SlottedEGraph s f)
substApplied target replacement0 body0 g0 = go IntSet.empty (findApplied g0 body0) g0
  where
    replacement = findApplied g0 replacement0

    go visited body g
        | not (slotInCodomain target (aiMap body)) = Just (body, g)
        | IntSet.member (unClassId (aiClass body)) visited = Nothing
        | otherwise =
            let cid = aiClass body
                bMap = aiMap body
                sortId = maybe 0 scSort (IntMap.lookup (unClassId cid) (sgClasses g))
                visited' = IntSet.insert (unClassId cid) visited
                nodes = sortOn nodeRank (slottedNodesOf g cid)
             in firstJust (\n -> substNode sortId visited' bMap n g) nodes

    nodeRank = \case
        SVar _ -> (0 :: Int)
        SApp _ args -> 1 + length args
        SBind _ _ outer _ -> 2 + length outer

    firstJust _ [] = Nothing
    firstJust f (x : xs) = case f x of
        Just r -> Just r
        Nothing -> firstJust f xs

    substArgs _ [] g = Just ([], g)
    substArgs visited (a : as) g = do
        (a', g1) <- go visited a g
        (as', g2) <- substArgs visited as g1
        Just (a' : as', g2)

    substNode sortId visited bMap node g = case node of
        SVar s ->
            case lookupSM s bMap of
                Just actual | actual == target -> Just (replacement, g)
                Just actual -> Just (addSlottedNodeWithSortId sortId (SVar actual) g)
                Nothing -> Just (addSlottedNodeWithSortId sortId (SVar s) g)
        SApp f args -> do
            let instArgs = [AppliedId c (composeSM bMap m) | AppliedId c m <- args]
            (args', g1) <- substArgs visited instArgs g
            Just (addSlottedNodeWithSortId sortId (SApp f args') g1)
        SBind f b outer innerBody -> do
            let (bFresh, g1) = freshSlot g
                innerMap = extendWithBinder b bFresh bMap
                instOuter = [AppliedId c (composeSM bMap m) | AppliedId c m <- outer]
                instInner = AppliedId (aiClass innerBody) (composeSM innerMap (aiMap innerBody))
            (outer', g2) <- substArgs visited instOuter g1
            (inner', g3) <- go visited instInner g2
            Just (addSlottedNodeWithSortId sortId (SBind f bFresh outer' inner') g3)

    extendWithBinder (Slot b) fresh (SlotMap m) = SlotMap (IntMap.insert b fresh m)

-- | One step of beta-reduction: for any @appSym (bindSym b _ body) arg@, merge with @body[b := arg]@.
applyBetaStep ::
    (Hashable f) =>
    f ->
    f ->
    SlottedEGraph s f ->
    (Bool, SlottedEGraph s f)
applyBetaStep appSym bindSym g0 =
    let redexes =
            [ (appAid, bodyAid, argAid)
            | (i, sc) <- IntMap.toList (sgClasses g0)
            , SApp f [fnAid, argAid] <- scNodes sc
            , f == appSym
            , let appAid = AppliedId (ClassId i) (idSM (scSlots sc))
            , SBind bf _ _ bodyShape <- slottedNodesOf g0 (aiClass fnAid)
            , bf == bindSym
            , let bodyAid = (fnAid, bodyShape)
            ]
     in foldl' reduceOne (False, g0) redexes
  where
    reduceOne (changed, g) (appAid, (fnAid, bodyShape), argAid) =
        let (bFresh, g1) = freshSlot g
            SlotMap fnMap = aiMap fnAid
            fullMap = SlotMap (IntMap.insert (unSlot privateBoundSlot) bFresh fnMap)
            bodyInst = AppliedId (aiClass bodyShape) (composeSM fullMap (aiMap bodyShape))
         in case substApplied bFresh argAid bodyInst g1 of
                Nothing -> (changed, g)
                Just (reduced, g2) ->
                    case unionApplied appAid reduced g2 of
                        Just (didMerge, g3) -> (changed || didMerge, g3)
                        Nothing -> (changed, g2)

-- | One step of eta-reduction: for @bindSym b [] (appSym f (SVar b))@ where @b@ is not free in @f@, merge with @f@.
applyEtaStep ::
    (Hashable f) =>
    f ->
    f ->
    SlottedEGraph s f ->
    (Bool, SlottedEGraph s f)
applyEtaStep appSym bindSym g0 =
    let redexes =
            [ (lamAid, fInst)
            | (i, sc) <- IntMap.toList (sgClasses g0)
            , SBind bf b [] bodyAid <- scNodes sc
            , bf == bindSym
            , let lamAid = AppliedId (ClassId i) (idSM (scSlots sc))
            , SApp af [fAid, argAid] <- slottedNodesOf g0 (aiClass bodyAid)
            , af == appSym
            , SVar vSlot <- slottedNodesOf g0 (aiClass argAid)
            , lookupSM vSlot (composeSM (aiMap bodyAid) (aiMap argAid)) == Just b
            , let fInst = AppliedId (aiClass fAid) (composeSM (aiMap bodyAid) (aiMap fAid))
            , not (slotInCodomain b (aiMap fInst))
            ]
     in foldl'
            ( \(ch, g) (lhs, rhs) -> case unionApplied lhs rhs g of
                Just (m, g') -> (ch || m, g')
                Nothing -> (ch, g)
            )
            (False, g0)
            redexes

-- | Limits for slotted equality saturation.
data SlottedLimits = SlottedLimits
    { slIterations :: !Int
    , slMaxNodes :: !Int
    }
    deriving (Eq, Show)

-- | Default limits: 15 iterations, 4,000 nodes.
defaultSlottedLimits :: SlottedLimits
defaultSlottedLimits = SlottedLimits 15 4000

-- | A rewrite step on a sorted slotted e-graph (beta, eta, or declarative 'slottedRewriteWhen').
newtype SlottedRule s f = SlottedRule {runSlottedRule :: SlottedEGraph s f -> (Bool, SlottedEGraph s f)}

-- | Run slotted equality saturation until fixpoint or limits.
saturateSlotted :: (Hashable f) => SlottedLimits -> [SlottedRule s f] -> SlottedEGraph s f -> (SlottedEGraph s f, Int)
saturateSlotted limits rules = go 0 . rebuildSlotted
  where
    go iter g
        | iter >= slIterations limits || slottedNodeCount g > slMaxNodes limits = (g, iter)
        | otherwise =
            let (changed, g1) =
                    foldl'
                        (\(ch, h) (SlottedRule step) -> let (c, h') = step h in (ch || c, h'))
                        (False, g)
                        rules
                g2 = rebuildSlotted g1
             in if not changed && slottedNodeCount g2 == slottedNodeCount g
                    then (g2, iter + 1)
                    else go (iter + 1) g2

-- | Extract a smallest 'SlottedTerm' from an 'AppliedId' by iterative fixed-point cost calculation.
extractSlotted :: SlottedEGraph s f -> AppliedId -> Maybe (Int, SlottedTerm f)
extractSlotted g aid0 =
    let costs = computeCosts IntMap.empty
        aid = findApplied g aid0
     in buildTerm costs (aiMap aid) (aiClass aid) 100
  where
    computeCosts best =
        let best' = IntMap.foldlWithKey' relaxClass best (sgClasses g)
         in if best' == best then best else computeCosts best'

    relaxClass acc i sc =
        let candidates =
                [ (cost, node)
                | node <- scNodes sc
                , Just cost <- [nodeCost acc node]
                ]
         in case sortOn fst candidates of
                [] -> acc
                (bestCost, _) : _ ->
                    case IntMap.lookup i acc of
                        Just old | old <= bestCost -> acc
                        _ -> IntMap.insert i bestCost acc

    nodeCost acc = \case
        SVar _ -> Just 1
        SApp _ args -> (+ 1) . sum <$> traverse (\a -> IntMap.lookup (unClassId (aiClass a)) acc) args
        SBind _ _ outer body -> do
            cs <- traverse (\a -> IntMap.lookup (unClassId (aiClass a)) acc) outer
            cb <- IntMap.lookup (unClassId (aiClass body)) acc
            pure (1 + sum cs + cb)

    buildTerm _ _ _ (0 :: Int) = Nothing
    buildTerm costs slotMap cid depth = do
        sc <- IntMap.lookup (unClassId cid) (sgClasses g)
        let scored =
                [ (c, n)
                | n <- scNodes sc
                , Just c <- [nodeCost costs n]
                ]
        (bestCost, bestNode) <- case sortOn fst scored of
            [] -> Nothing
            x : _ -> Just x
        term <- case bestNode of
            SVar s -> Just (STVar (fromMaybe s (lookupSM s slotMap)))
            SApp f args -> do
                ts <- traverse (\a -> snd <$> buildTerm costs (composeSM slotMap (aiMap a)) (aiClass a) (depth - 1)) args
                Just (STApp f ts)
            SBind f b outer body -> do
                let freshB = Slot (10000 + depth)
                    SlotMap sm = slotMap
                    innerMap = SlotMap (IntMap.insert (unSlot b) freshB sm)
                ts <- traverse (\a -> snd <$> buildTerm costs (composeSM slotMap (aiMap a)) (aiClass a) (depth - 1)) outer
                tb <- snd <$> buildTerm costs (composeSM innerMap (aiMap body)) (aiClass body) (depth - 1)
                Just (STBind f freshB ts tb)
        Just (bestCost, term)
