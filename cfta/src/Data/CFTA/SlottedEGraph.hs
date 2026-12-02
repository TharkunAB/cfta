{- | Slotted e-graphs: first-class support for bound variables in e-graphs.

This module implements slotted e-graphs following Schneider, Rossel, Shaikhha,
Goens, Koehler, and Steuwer (PLDI 2025, "Slotted E-Graphs: First-Class Support
for (Bound) Variables in E-Graphs").

In a standard e-graph, alpha-equivalent terms such as @\\x -> f x y@ and
@\\z -> f z w@ have different e-nodes and cannot share structure. A slotted
e-graph parameterizes each e-class by a finite set of public 'Slot's that
abstract over the free variables of its terms:

* Every reference to an e-class is an 'AppliedId', pairing a 'ClassId' with a
  'SlotMap' from the e-class's public slots to the caller's slots.
* Every e-node factors uniquely via 'shapeOf' into a canonical shape (with
  public slots numbered @0, 1, ...@ in first-occurrence order and bound slots
  normalized to a private slot) and a renaming 'SlotMap'.
* The union-find stores an 'AppliedId' per merged e-class so slot maps compose
  through 'findApplied'.
* Merging two 'AppliedId's whose images differ prunes redundant slots (for
  example, merging @mul x 0@ with @0@ removes @x@'s slot) and propagates the
  pruned slot set upward during 'rebuildSlotted'.
* Merging an e-class with itself under a permuted 'SlotMap' (for example,
  @add x y = add y x@) records a permutation in the e-class's automorphism
  'PermGroup' and canonicalizes 'AppliedId's to the lexicographically smallest
  member of their group orbit.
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

    -- * Slotted e-graphs
    SlottedEGraph,
    emptySlottedEGraph,
    slottedClassCount,
    slottedNodeCount,
    slotsOf,
    symmetriesOf,
    findApplied,
    equivalentApplied,
    addSlottedNode,
    addSlottedTerm,
    mergeApplied,
    rebuildSlotted,
    slottedNodesOf,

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

import qualified Data.HashMap.Strict as HashMap
import qualified Data.HashSet as HashSet
import Data.Hashable (Hashable (..))
import qualified Data.IntMap.Strict as IntMap
import qualified Data.IntSet as IntSet
import Data.List (minimumBy, sortOn)
import Data.Maybe (fromMaybe)
import qualified Data.Set as Set

{- Note [Slotted canonicalization and private binder slot]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Every 'SlottedNode' stored in the hash-cons ('sgMemo') and in e-class rows is
in canonical shape:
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
-- Slotted e-graph data structure
-- ---------------------------------------------------------------------------

data SClass f = SClass
    { scSlots :: !IntSet.IntSet
    , scGroup :: !PermGroup
    , scNodes :: ![SlottedNode f]
    , scUsers :: ![(SlottedNode f, ClassId)]
    , scSize :: !Int
    }

-- | Persistent slotted e-graph over symbols @f@.
data SlottedEGraph f = SlottedEGraph
    { sgUF :: !(IntMap.IntMap AppliedId)
    -- ^ Non-root classes point to @(parent, relMap)@ with @relMap : slots(parent) -> slots(class)@.
    , sgClasses :: !(IntMap.IntMap (SClass f))
    , sgMemo :: !(HashMap.HashMap (SlottedNode f) AppliedId)
    -- ^ Maps each canonical shape to the root 'AppliedId' representing it.
    , sgPending :: ![ClassId]
    , sgNextClass :: !Int
    , sgFreshSlot :: !Int
    }

-- | Empty slotted e-graph.
emptySlottedEGraph :: SlottedEGraph f
emptySlottedEGraph =
    SlottedEGraph
        { sgUF = IntMap.empty
        , sgClasses = IntMap.empty
        , sgMemo = HashMap.empty
        , sgPending = []
        , sgNextClass = 0
        , sgFreshSlot = 1000
        }

-- | Number of active root e-classes.
slottedClassCount :: SlottedEGraph f -> Int
slottedClassCount = IntMap.size . sgClasses

-- | Total number of canonical slotted e-nodes across all e-classes.
slottedNodeCount :: SlottedEGraph f -> Int
slottedNodeCount g = sum [length (scNodes sc) | sc <- IntMap.elems (sgClasses g)]

-- | Public slot set of an e-class.
slotsOf :: SlottedEGraph f -> ClassId -> IntSet.IntSet
slotsOf g c =
    let ClassId r = aiClass (findApplied g (AppliedId c emptySM))
     in maybe IntSet.empty scSlots (IntMap.lookup r (sgClasses g))

-- | Automorphism symmetry group of an e-class.
symmetriesOf :: SlottedEGraph f -> ClassId -> PermGroup
symmetriesOf g c =
    let ClassId r = aiClass (findApplied g (AppliedId c emptySM))
     in maybe (trivialGroup IntSet.empty) scGroup (IntMap.lookup r (sgClasses g))

-- | Canonical e-nodes stored in an e-class.
slottedNodesOf :: SlottedEGraph f -> ClassId -> [SlottedNode f]
slottedNodesOf g c =
    let ClassId r = aiClass (findApplied g (AppliedId c emptySM))
     in maybe [] scNodes (IntMap.lookup r (sgClasses g))

-- | Chase union-find with slot-map composition and orbit-canonicalize modulo the root's 'PermGroup'.
findApplied :: SlottedEGraph f -> AppliedId -> AppliedId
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
equivalentApplied :: SlottedEGraph f -> AppliedId -> AppliedId -> Bool
equivalentApplied g a b = findApplied g a == findApplied g b

canonNode :: SlottedEGraph f -> SlottedNode f -> SlottedNode f
canonNode g = \case
    SVar s -> SVar s
    SApp f args -> SApp f (map (findApplied g) args)
    SBind f b outer body -> SBind f b (map (findApplied g) outer) (findApplied g body)

nodeChildClasses :: SlottedNode f -> [ClassId]
nodeChildClasses = \case
    SVar _ -> []
    SApp _ args -> map aiClass args
    SBind _ _ outer body -> map aiClass (outer ++ [body])

-- | Add a 'SlottedNode' and return its canonical 'AppliedId'.
addSlottedNode :: (Hashable f) => SlottedNode f -> SlottedEGraph f -> (AppliedId, SlottedEGraph f)
addSlottedNode raw g0 =
    let cnode = canonNode g0 raw
        (shape, pubMap) = shapeOf cnode
     in case HashMap.lookup shape (sgMemo g0) of
            Just (AppliedId c baseMap) ->
                -- shape has canonical slots; baseMap maps c's slots into shape's slots;
                -- pubMap maps shape's slots into caller's slots.
                let aid = findApplied g0 (AppliedId c (composeSM pubMap baseMap))
                 in (aid, g0)
            Nothing ->
                let cid@(ClassId i) = ClassId (sgNextClass g0)
                    pubSlots = domainSM pubMap
                    sc =
                        SClass
                            { scSlots = pubSlots
                            , scGroup = trivialGroup pubSlots
                            , scNodes = [shape]
                            , scUsers = []
                            , scSize = 1
                            }
                    baseAid = AppliedId cid (idSM pubSlots)
                    addUse (ClassId childIdx) =
                        IntMap.adjust (\c -> c{scUsers = (shape, cid) : scUsers c}) childIdx
                    classes1 = IntMap.insert i sc (sgClasses g0)
                    classes2 = foldr addUse classes1 (nodeChildClasses shape)
                    g1 =
                        g0
                            { sgClasses = classes2
                            , sgMemo = HashMap.insert shape baseAid (sgMemo g0)
                            , sgNextClass = i + 1
                            }
                 in (AppliedId cid pubMap, g1)

-- | Add a full 'SlottedTerm' bottom-up and return its 'AppliedId'.
addSlottedTerm :: (Hashable f) => SlottedTerm f -> SlottedEGraph f -> (AppliedId, SlottedEGraph f)
addSlottedTerm term g0 = case term of
    STVar s -> addSlottedNode (SVar s) g0
    STApp f args ->
        let (aids, g1) = foldr (\t (acc, h) -> let (a, h') = addSlottedTerm t h in (a : acc, h')) ([], g0) args
         in addSlottedNode (SApp f aids) g1
    STBind f b outer body ->
        let (outerAids, g1) = foldr (\t (acc, h) -> let (a, h') = addSlottedTerm t h in (a : acc, h')) ([], g0) outer
            (bodyAid, g2) = addSlottedTerm body g1
         in addSlottedNode (SBind f b outerAids bodyAid) g2

-- | Merge two 'AppliedId's, pruning redundant slots and recording self-symmetries, then rebuild.
mergeApplied :: (Hashable f) => AppliedId -> AppliedId -> SlottedEGraph f -> SlottedEGraph f
mergeApplied a b g0 = rebuildSlotted (snd (unionApplied a b g0))

-- | Union two 'AppliedId's without rebuilding yet. Returns 'True' when the graph changed.
unionApplied :: AppliedId -> AppliedId -> SlottedEGraph f -> (Bool, SlottedEGraph f)
unionApplied a0 b0 g0
    | a == b = (False, g0)
    | ca == cb = handleSelfUnion ca ma mb g0
    | otherwise = handleDistinctUnion ca ma cb mb g0
  where
    a@(AppliedId ca ma) = findApplied g0 a0
    b@(AppliedId cb mb) = findApplied g0 b0

handleSelfUnion :: ClassId -> SlotMap -> SlotMap -> SlottedEGraph f -> (Bool, SlottedEGraph f)
handleSelfUnion cid@(ClassId i) m1 m2 g0 = case IntMap.lookup i (sgClasses g0) of
    Nothing -> (False, g0)
    Just sc ->
        let slots0 = scSlots sc
            kept = stableSubset slots0
            pruned = kept /= slots0
            m1Kept = restrictSM kept m1
            m2Kept = restrictSM kept m2
            -- Induced automorphism on kept: perm(s) = m1^-1 (m2 s)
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
    -- Greatest subset S of slots0 such that m1(S) == m2(S).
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
    SlottedEGraph f ->
    (Bool, SlottedEGraph f)
handleDistinctUnion c1@(ClassId i1) m1 c2@(ClassId i2) m2 g0 =
    case (IntMap.lookup i1 (sgClasses g0), IntMap.lookup i2 (sgClasses g0)) of
        (Just sc1, Just sc2) ->
            let shared = IntSet.intersection (codomainSM m1) (codomainSM m2)
                -- Keep the larger class as root.
                (cBig@(ClassId iBig), scBig, mBig, iSmall, scSmall, mSmall) =
                    if scSize sc1 >= scSize sc2
                        then (c1, sc1, m1, i2, sc2, m2)
                        else (c2, sc2, m2, i1, sc1, m1)
                keptBig =
                    IntSet.filter
                        (\k -> maybe False (\(Slot v) -> IntSet.member v shared) (lookupSM (Slot k) mBig))
                        (scSlots scBig)
                -- relMap : keptBig -> slots(cSmall) such that mSmall . relMap == restrict keptBig mBig
                relMap = composeSM (invertSM mSmall) (restrictSM keptBig mBig)
                -- Transfer small class's symmetries conjugated by relMap onto keptBig.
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
                -- Rename cSmall's nodes via invRel (slots(cSmall) -> keptBig) before merging rows.
                -- Rename cSmall's nodes from cSmall's slot coordinates into cBig's
                -- coordinate system (keptBig). Any pruned slot of cSmall maps to a
                -- fresh negative redundant slot (<= -2) so it never collides with
                -- keptBig or privateBoundSlot (-1).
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
             in (True, g1)
        _ -> (False, g0)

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
rebuildSlotted :: (Hashable f) => SlottedEGraph f -> SlottedEGraph f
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
                        g1 = g{sgClasses = IntMap.insert i sc{scUsers = []} (pgEmptyUsers (sgClasses g))}
                        (g2, users') = foldl' repairUser (g1, []) users
                        ClassId rAfter = aiClass (findApplied g2 (AppliedId (ClassId i) emptySM))
                     in g2
                            { sgClasses =
                                IntMap.adjust
                                    (\sc' -> sc'{scUsers = users' ++ scUsers sc'})
                                    rAfter
                                    (sgClasses g2)
                            }
    pgEmptyUsers = id

    -- Chase union-find from an arbitrary (possibly non-root) class id with the full identity map.
    chaseOwner g cid@(ClassId i) = case IntMap.lookup i (sgUF g) of
        Nothing ->
            let ks = maybe IntSet.empty scSlots (IntMap.lookup i (sgClasses g))
             in AppliedId cid (idSM ks)
        Just (AppliedId parent relMap) ->
            let AppliedId root rootToParent = chaseOwner g parent
             in AppliedId root (composeSM relMap rootToParent)

    repairUser (g0', keptUsers) (oldNode, owner) =
        let cnode = canonNode g0' oldNode
            (shape, pubMap) = shapeOf cnode
            AppliedId ownerRoot ownerRelMap = chaseOwner g0' owner
            -- ownerRelMap : slots(ownerRoot) -> slots(owner)
            -- pubMap : shapeSlots -> slots(owner)
            -- m : surviving slots(ownerRoot) -> shapeSlots
            m = composeSM (invertSM pubMap) ownerRelMap
            -- Propagate redundant-slot pruning upward: if a child dropped slots,
            -- ownerRoot may no longer depend on all of its slots via this e-node.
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
            memo1 = HashMap.delete oldNode (sgMemo g)
         in case HashMap.lookup shape memo1 of
                Just existingAid ->
                    let (_, g1) = unionApplied ownerRootAid existingAid g{sgMemo = memo1}
                     in (g1, (cnode, owner) : keptUsers)
                Nothing ->
                    let g1 = g{sgMemo = HashMap.insert shape ownerRootAid memo1}
                     in (g1, (cnode, owner) : keptUsers)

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
-- Capture-avoiding substitution and higher-order rewriting (beta / eta / rules)
-- ---------------------------------------------------------------------------

-- | Allocate a fresh slot distinct from all previously generated slots.
freshSlot :: SlottedEGraph f -> (Slot, SlottedEGraph f)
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
    SlottedEGraph f ->
    Maybe (AppliedId, SlottedEGraph f)
substApplied target replacement0 body0 g0 = go IntSet.empty (findApplied g0 body0) g0
  where
    replacement = findApplied g0 replacement0

    go visited body g
        | not (slotInCodomain target (aiMap body)) = Just (body, g)
        | IntSet.member (unClassId (aiClass body)) visited = Nothing
        | otherwise =
            let cid = aiClass body
                bMap = aiMap body
                visited' = IntSet.insert (unClassId cid) visited
                -- Prefer base nodes (SVar, then SApp, then SBind) so cycles do not shadow leaves.
                nodes = sortOn nodeRank (slottedNodesOf g cid)
             in firstJust (\n -> substNode visited' bMap n g) nodes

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

    substNode visited bMap node g = case node of
        SVar s ->
            case lookupSM s bMap of
                Just actual | actual == target -> Just (replacement, g)
                Just actual -> Just (addSlottedNode (SVar actual) g)
                Nothing -> Just (addSlottedNode (SVar s) g)
        SApp f args -> do
            let instArgs = [AppliedId c (composeSM bMap m) | AppliedId c m <- args]
            (args', g1) <- substArgs visited instArgs g
            Just (addSlottedNode (SApp f args') g1)
        SBind f b outer innerBody -> do
            -- Fresh binder slot avoids capture with target and all free slots of replacement.
            let (bFresh, g1) = freshSlot g
                innerMap = extendWithBinder b bFresh bMap
                instOuter = [AppliedId c (composeSM bMap m) | AppliedId c m <- outer]
                instInner = AppliedId (aiClass innerBody) (composeSM innerMap (aiMap innerBody))
            (outer', g2) <- substArgs visited instOuter g1
            (inner', g3) <- go visited instInner g2
            Just (addSlottedNode (SBind f bFresh outer' inner') g3)

    extendWithBinder (Slot b) fresh (SlotMap m) = SlotMap (IntMap.insert b fresh m)

-- | One step of beta-reduction: for any @appSym (bindSym b _ body) arg@, merge with @body[b := arg]@.
applyBetaStep ::
    (Hashable f) =>
    f ->
    f ->
    SlottedEGraph f ->
    (Bool, SlottedEGraph f)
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
            -- Instantiate bodyShape under fnAid's slot map, mapping privateBoundSlot -> bFresh.
            SlotMap fnMap = aiMap fnAid
            fullMap = SlotMap (IntMap.insert (unSlot privateBoundSlot) bFresh fnMap)
            bodyInst = AppliedId (aiClass bodyShape) (composeSM fullMap (aiMap bodyShape))
         in case substApplied bFresh argAid bodyInst g1 of
                Nothing -> (changed, g)
                Just (reduced, g2) ->
                    let (didMerge, g3) = unionApplied appAid reduced g2
                     in (changed || didMerge, g3)

-- | One step of eta-reduction: for @bindSym b [] (appSym f (SVar b))@ where @b@ is not free in @f@, merge with @f@.
applyEtaStep ::
    (Hashable f) =>
    f ->
    f ->
    SlottedEGraph f ->
    (Bool, SlottedEGraph f)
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
            , -- Freshness check: O(1) lookup in the public slot map of f!
            not (slotInCodomain b (aiMap fInst))
            ]
     in foldl'
            (\(ch, g) (lhs, rhs) -> let (m, g') = unionApplied lhs rhs g in (ch || m, g'))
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

-- | A rewrite step on a slotted e-graph (beta, eta, or custom algebraic rewrite).
newtype SlottedRule f = SlottedRule {runSlottedRule :: SlottedEGraph f -> (Bool, SlottedEGraph f)}

-- | Run slotted equality saturation until fixpoint or limits.
saturateSlotted :: (Hashable f) => SlottedLimits -> [SlottedRule f] -> SlottedEGraph f -> (SlottedEGraph f, Int)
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
extractSlotted :: SlottedEGraph f -> AppliedId -> Maybe (Int, SlottedTerm f)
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
