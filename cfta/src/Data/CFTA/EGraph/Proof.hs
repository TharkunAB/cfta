{-# LANGUAGE PatternSynonyms #-}

{- | Proof-producing congruence closure and equality saturation.

This module adds proof generation to sorted e-graphs, following Nieuwenhuis
and Oliveras (RTA 2005, "Proof-Producing Congruence Closure") and Flatt et
al. (FMCAD 2022, "Small Proofs from Congruence Closure").

"Data.CFTA.EGraph" stays fast when the caller needs only equivalence or
extraction. When the caller needs a machine-checkable proof of why two terms
are equal, this module keeps a non-compressing proof forest over concrete
term nodes alongside the union-find. Each merge records either a named rule
application or a congruence step between two nodes with identical heads and
equivalent children.

'explain' computes the lowest common ancestor of two nodes in the proof
forest and builds a 'ProofTree' of reflexivity, symmetry, transitivity,
congruence, and exact rule instances. 'verifyProof' checks a 'ProofTree'
independently against the rules and returns its two endpoint terms.
-}
module Data.CFTA.EGraph.Proof (
    -- * Proof-producing e-graphs
    ProofEGraph,
    NodeId (..),
    emptyProofEGraph,
    addProofTerm,
    addProofTermWith,
    termOf,
    sortOfNode,
    findNode,
    equivalentNodes,
    mergeNodes,
    proofNodeCount,
    proofClassCount,

    -- * Named rules and saturation
    Direction (..),
    NamedRule,
    namedRule,
    namedEquation,
    namedRuleLabel,
    namedRuleDirection,
    namedRuleLeft,
    namedRuleRight,
    saturateWithProofs,
    saturateUntilEqualWithProof,

    -- * Proof trees and verification
    ProofTree (..),
    ProofError (..),
    explain,
    verifyProof,
    proofSize,
    proofRules,
    prettyProof,
) where

import Control.Monad (foldM)
import Data.Either (rights)
import qualified Data.HashMap.Strict as HashMap
import Data.Hashable (Hashable (..))
import qualified Data.IntMap.Strict as IntMap
import qualified Data.IntSet as IntSet
import Data.List (sortOn)
import qualified Data.Map.Strict as Map
import Data.Maybe (isJust)

import Data.CFTA.EGraph (
    Limits (..),
    Pattern (..),
    Report (..),
    RuleError (..),
    SortPattern (..),
    Stop (..),
 )
import Data.CFTA.Internal.UnionFind (UnionFind, intToUVar, uvarToInt)
import qualified Data.CFTA.Internal.UnionFind as UnionFind
import Data.CFTA.Term (Term, pattern Node)

{- Note [Proof forest termination]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Every concrete term added to 'ProofEGraph' receives a unique 'NodeId' whose
children are fixed concrete 'NodeId's (not mutable e-class representatives).
The union-find tracks equivalence classes of 'NodeId's, while the proof forest
('pfParent') keeps one spanning tree per equivalence class.

Each edge in the proof forest carries a strictly increasing timestamp:
  * A rule edge connects an exact LHS instance 'NodeId' to its matching RHS
    instance 'NodeId' at timestamp T.
  * A congruence edge connects two 'NodeId's u = f(c1..ck) and v = f(d1..dk)
    at timestamp T only AFTER every pair (c_i, d_i) is already equivalent
    (so every edge on the forest path between c_i and d_i has timestamp < T).

When merging two distinct proof trees, 'linkForest' re-roots the smaller tree
at its merge endpoint by reversing edges along the path to its root, then
connects it to the other endpoint. Re-rooting preserves timestamps. Therefore,
when 'explain' expands a congruence edge of timestamp T into child calls
'explain c_i d_i', every traversed edge has timestamp < T, guaranteeing
termination (Nieuwenhuis and Oliveras 2005, Lemma 1).
-}

{- Note [Exact LHS witness instantiation]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
When a pattern matches an e-class, a subpattern can match a different concrete
'NodeId' in an e-class than the child stored in the parent 'NodeId'. Following
Flatt et al. (FMCAD 2022, Section 3.2), after matching a rule with concrete
variable bindings 'subst' (mapping each variable to a concrete 'NodeId'), we
instantiate BOTH the left-hand side and the right-hand side with 'subst':

  1. Instantiating the LHS produces a concrete 'NodeId' n_lhs whose canonical
     key matches an existing node w in the matched e-class, so 'addExactNode'
     automatically links n_lhs to w with a congruence edge.
  2. Instantiating the RHS produces a concrete 'NodeId' n_rhs.
  3. Merging n_lhs and n_rhs adds a rule edge whose endpoints are exact
     syntactic instances subst(lhs) and subst(rhs).

This keeps every 'PRule' leaf in a 'ProofTree' an exact syntactic instance of
the rule without hidden congruence steps.
-}

-- | Identity of a concrete term node in a 'ProofEGraph'.
newtype NodeId = NodeId Int
    deriving (Eq, Ord, Show, Hashable)

-- | Direction in which a named rule or axiom is applied.
data Direction = Forward | Backward
    deriving (Eq, Ord, Show)

-- | Invert a rule direction.
flipDirection :: Direction -> Direction
flipDirection Forward = Backward
flipDirection Backward = Forward

-- | A concrete node: sort identity, symbol, and exact child 'NodeId's.
data ExactNode f = ExactNode !Int !f ![NodeId]
    deriving (Eq, Show)

instance (Hashable f) => Hashable (ExactNode f) where
    hashWithSalt salt (ExactNode k f cs) = salt `hashWithSalt` k `hashWithSalt` f `hashWithSalt` cs

-- | A canonical e-node key: sort identity, symbol, and root child 'NodeId's.
data CanonNode f = CanonNode !Int !f ![NodeId]
    deriving (Eq, Show)

instance (Hashable f) => Hashable (CanonNode f) where
    hashWithSalt salt (CanonNode k f cs) = salt `hashWithSalt` k `hashWithSalt` f `hashWithSalt` cs

-- | A hash-consed sort node. Identity 0 represents no sort.
data SortNode s = SortNode !s ![Int]
    deriving (Eq, Show)

instance (Hashable s) => Hashable (SortNode s) where
    hashWithSalt salt (SortNode s ks) = salt `hashWithSalt` s `hashWithSalt` ks

-- | Justification stored on a proof-forest edge from a child 'NodeId' to its parent.
data EdgeJust r
    = JustCong
    | JustRule !r !Direction !(Map.Map String NodeId) !(Map.Map String Int)
    deriving (Eq, Show)

-- | Invert the direction of an edge justification when re-rooting a proof tree.
invertJust :: EdgeJust r -> EdgeJust r
invertJust JustCong = JustCong
invertJust (JustRule r dir vs ss) = JustRule r (flipDirection dir) vs ss

-- | One directed edge in the proof forest.
data ForestEdge r = ForestEdge
    { feTarget :: !NodeId
    , feJust :: !(EdgeJust r)
    , feTime :: !Int
    }
    deriving (Eq, Show)

-- | Metadata stored for each root e-class.
data PClass f = PClass
    { pcMembers :: ![NodeId]
    , pcUsers :: ![NodeId]
    , pcSort :: !Int
    }

-- | Proof-producing sorted e-graph with rule labels @r@, sort symbols @s@, and term symbols @f@.
data ProofEGraph r s f = ProofEGraph
    { pgUnionFind :: !UnionFind
    , pgClasses :: !(IntMap.IntMap (PClass f))
    , pgNodes :: !(IntMap.IntMap (ExactNode f))
    , pgExactMemo :: !(HashMap.HashMap (ExactNode f) NodeId)
    , pgCanonMemo :: !(HashMap.HashMap (CanonNode f) NodeId)
    , pgSortIds :: !(HashMap.HashMap (SortNode s) Int)
    , pgSortNodes :: !(IntMap.IntMap (SortNode s))
    , pgForest :: !(IntMap.IntMap (ForestEdge r))
    , pgTreeSize :: !(IntMap.IntMap Int)
    , pgPending :: ![NodeId]
    , pgNextNode :: !Int
    , pgNextTime :: !Int
    }

-- | Empty proof-producing e-graph.
emptyProofEGraph :: ProofEGraph r s f
emptyProofEGraph =
    ProofEGraph
        { pgUnionFind = UnionFind.withInitialValues []
        , pgClasses = IntMap.empty
        , pgNodes = IntMap.empty
        , pgExactMemo = HashMap.empty
        , pgCanonMemo = HashMap.empty
        , pgSortIds = HashMap.empty
        , pgSortNodes = IntMap.empty
        , pgForest = IntMap.empty
        , pgTreeSize = IntMap.empty
        , pgPending = []
        , pgNextNode = 0
        , pgNextTime = 0
        }

-- | Number of concrete nodes in the e-graph.
proofNodeCount :: ProofEGraph r s f -> Int
proofNodeCount = pgNextNode

-- | Number of equivalence classes in the e-graph.
proofClassCount :: ProofEGraph r s f -> Int
proofClassCount = IntMap.size . pgClasses

-- | Canonical representative of a 'NodeId'.
findNode :: ProofEGraph r s f -> NodeId -> NodeId
findNode g (NodeId i) = NodeId (uvarToInt (UnionFind.root (intToUVar i) (pgUnionFind g)))

-- | Test whether two 'NodeId's are in the same equivalence class.
equivalentNodes :: ProofEGraph r s f -> NodeId -> NodeId -> Bool
equivalentNodes g a b = findNode g a == findNode g b

-- | Reconstruct the concrete term represented by a 'NodeId'.
termOf :: ProofEGraph r s f -> NodeId -> Maybe (Term f)
termOf g (NodeId i) = case IntMap.lookup i (pgNodes g) of
    Nothing -> Nothing
    Just (ExactNode _ f cs) -> Node f <$> traverse (termOf g) cs

-- | Reconstruct the sort of a 'NodeId', or 'Nothing' when unsorted.
sortOfNode :: ProofEGraph r s f -> NodeId -> Maybe (Term s)
sortOfNode g (NodeId i) = do
    ExactNode k _ _ <- IntMap.lookup i (pgNodes g)
    sortTermOf g k

sortTermOf :: ProofEGraph r s f -> Int -> Maybe (Term s)
sortTermOf g k = case IntMap.lookup k (pgSortNodes g) of
    Nothing -> Nothing
    Just (SortNode s ks) -> Node s <$> traverse (sortTermOf g) ks

internSort :: (Hashable s) => Term s -> ProofEGraph r s f -> (Int, ProofEGraph r s f)
internSort (Node s ts) g0 =
    let (ks, g1) = foldr (\t (acc, h) -> let (k, h') = internSort t h in (k : acc, h')) ([], g0) ts
     in internSortNode (SortNode s ks) g1

internSortNode :: (Hashable s) => SortNode s -> ProofEGraph r s f -> (Int, ProofEGraph r s f)
internSortNode n g = case HashMap.lookup n (pgSortIds g) of
    Just k -> (k, g)
    Nothing ->
        let k = maybe 1 ((+ 1) . fst) (IntMap.lookupMax (pgSortNodes g))
         in ( k
            , g
                { pgSortIds = HashMap.insert n k (pgSortIds g)
                , pgSortNodes = IntMap.insert k n (pgSortNodes g)
                }
            )

canonOf :: ProofEGraph r s f -> ExactNode f -> CanonNode f
canonOf g (ExactNode k f cs) = CanonNode k f (map (findNode g) cs)

-- | Add an unsorted term and return its concrete 'NodeId'.
addProofTerm :: (Hashable s, Hashable f) => Term f -> ProofEGraph r s f -> (NodeId, ProofEGraph r s f)
addProofTerm = addProofTermWith (\(Node f ts) -> (Nothing, f, ts))

-- | Add a term with a custom sort-and-child view and return its concrete 'NodeId'.
addProofTermWith ::
    (Hashable s, Hashable f) =>
    (t -> (Maybe (Term s), f, [t])) ->
    t ->
    ProofEGraph r s f ->
    (NodeId, ProofEGraph r s f)
addProofTermWith view t g0 =
    let (sort, f, ts) = view t
        (cs, g1) = foldr (\u (acc, h) -> let (c, h') = addProofTermWith view u h in (c : acc, h')) ([], g0) ts
        (k, g2) = maybe (0, g1) (`internSort` g1) sort
     in addExactNode (ExactNode k f cs) g2

addExactNode :: (Hashable f) => ExactNode f -> ProofEGraph r s f -> (NodeId, ProofEGraph r s f)
addExactNode exact@(ExactNode k _ cs) g0 = case HashMap.lookup exact (pgExactMemo g0) of
    Just nid -> (nid, g0)
    Nothing ->
        let nid@(NodeId i) = NodeId (pgNextNode g0)
            canonKey = canonOf g0 exact
            g1 =
                g0
                    { pgNodes = IntMap.insert i exact (pgNodes g0)
                    , pgExactMemo = HashMap.insert exact nid (pgExactMemo g0)
                    , pgClasses = IntMap.insert i (PClass [nid] [] k) (pgClasses g0)
                    , pgTreeSize = IntMap.insert i 1 (pgTreeSize g0)
                    , pgNextNode = i + 1
                    }
         in case HashMap.lookup canonKey (pgCanonMemo g1) of
                Just existing ->
                    let (_, g2) = unionWithJust nid existing JustCong g1
                     in (nid, g2)
                Nothing ->
                    let addUser (NodeId childRoot) =
                            IntMap.adjust (\pc -> pc{pcUsers = nid : pcUsers pc}) childRoot
                        canonKids = map (findNode g1) cs
                        g2 =
                            g1
                                { pgCanonMemo = HashMap.insert canonKey nid (pgCanonMemo g1)
                                , pgClasses = foldr addUser (pgClasses g1) canonKids
                                }
                     in (nid, g2)

-- | Merge two 'NodeId's with a named justification and restore congruence.
mergeNodes ::
    (Hashable f) =>
    r ->
    NodeId ->
    NodeId ->
    ProofEGraph r s f ->
    Maybe (ProofEGraph r s f)
mergeNodes label a b g0 =
    case unionWithJust a b (JustRule label Forward Map.empty Map.empty) g0 of
        (Nothing, _) -> Nothing
        (Just _, g1) -> Just (rebuildProof g1)

-- | Union two nodes with a proof-forest justification. Congruence waits for 'rebuildProof'.
unionWithJust ::
    NodeId ->
    NodeId ->
    EdgeJust r ->
    ProofEGraph r s f ->
    (Maybe Bool, ProofEGraph r s f)
unionWithJust a b just g0
    | ra == rb = (Just False, g0)
    | otherwise = case (IntMap.lookup ia (pgClasses g0), IntMap.lookup ib (pgClasses g0)) of
        (Just ca, Just cb)
            | pcSort ca /= pcSort cb -> (Nothing, g0)
            | otherwise ->
                let (bigVar, uf') = UnionFind.unionRoots (intToUVar ia) (intToUVar ib) (pgUnionFind g0)
                    iBig = uvarToInt bigVar
                    big = NodeId iBig
                    (iSmall, cBig, cSmall) = if iBig == ia then (ib, ca, cb) else (ia, cb, ca)
                    joined =
                        PClass
                            { pcMembers = pcMembers cSmall ++ pcMembers cBig
                            , pcUsers = pcUsers cSmall ++ pcUsers cBig
                            , pcSort = pcSort cBig
                            }
                    g1 = linkForest a b just g0
                    g2 =
                        g1
                            { pgUnionFind = uf'
                            , pgClasses = IntMap.insert iBig joined (IntMap.delete iSmall (pgClasses g1))
                            , pgPending = big : pgPending g1
                            }
                 in (Just True, g2)
        _ -> (Nothing, g0)
  where
    ra@(NodeId ia) = findNode g0 a
    rb@(NodeId ib) = findNode g0 b

-- | Link two distinct proof trees by re-rooting the smaller tree at its endpoint.
linkForest :: NodeId -> NodeId -> EdgeJust r -> ProofEGraph r s f -> ProofEGraph r s f
linkForest u v just g0 =
    let rootU@(NodeId rU) = forestRoot g0 u
        rootV@(NodeId rV) = forestRoot g0 v
        sizeU = IntMap.findWithDefault 1 rU (pgTreeSize g0)
        sizeV = IntMap.findWithDefault 1 rV (pgTreeSize g0)
        t = pgNextTime g0
     in if rootU == rootV
            then g0
            else
                if sizeU <= sizeV
                    then
                        let forest1 = reroot u (pgForest g0)
                            NodeId iu = u
                            forest2 = IntMap.insert iu (ForestEdge v just t) forest1
                            sizes' = IntMap.insert rV (sizeU + sizeV) (IntMap.delete rU (pgTreeSize g0))
                         in g0{pgForest = forest2, pgTreeSize = sizes', pgNextTime = t + 1}
                    else
                        let forest1 = reroot v (pgForest g0)
                            NodeId iv = v
                            forest2 = IntMap.insert iv (ForestEdge u (invertJust just) t) forest1
                            sizes' = IntMap.insert rU (sizeU + sizeV) (IntMap.delete rV (pgTreeSize g0))
                         in g0{pgForest = forest2, pgTreeSize = sizes', pgNextTime = t + 1}

forestRoot :: ProofEGraph r s f -> NodeId -> NodeId
forestRoot g = go
  where
    go n@(NodeId i) = case IntMap.lookup i (pgForest g) of
        Nothing -> n
        Just edge -> go (feTarget edge)

-- | Re-root a proof tree so that the given node becomes its root, preserving timestamps.
reroot :: NodeId -> IntMap.IntMap (ForestEdge r) -> IntMap.IntMap (ForestEdge r)
reroot start forest0 =
    let pathEdges = collectPath start
        NodeId iStart = start
        forest1 = IntMap.delete iStart forest0
     in foldl' reverseEdge forest1 pathEdges
  where
    collectPath n@(NodeId i) = case IntMap.lookup i forest0 of
        Nothing -> []
        Just edge -> (n, edge) : collectPath (feTarget edge)
    reverseEdge f (child, ForestEdge parent just time) =
        let NodeId iParent = parent
         in IntMap.insert iParent (ForestEdge child (invertJust just) time) f

-- | Restore congruence after 'unionWithJust' calls, recording congruence edges in the proof forest.
rebuildProof :: (Hashable f) => ProofEGraph r s f -> ProofEGraph r s f
rebuildProof g0 = case pgPending g0 of
    [] -> g0
    todo ->
        let roots = IntSet.toList (IntSet.fromList [i | n <- todo, let NodeId i = findNode g0 n])
            g1 = foldl' repairClass g0{pgPending = []} roots
         in rebuildProof g1
  where
    repairClass g i0 =
        let NodeId i = findNode g (NodeId i0)
         in case IntMap.lookup i (pgClasses g) of
                Nothing -> g
                Just pc ->
                    let users = pcUsers pc
                        g1 = g{pgClasses = IntMap.insert i pc{pcUsers = []} (pgClasses g)}
                        (g2, keptUsers) = foldl' repairUser (g1, HashMap.empty) users
                        NodeId rootAfter = findNode g2 (NodeId i)
                        users' = HashMap.elems keptUsers
                     in g2
                            { pgClasses =
                                IntMap.adjust
                                    (\pc' -> pc'{pcUsers = users' ++ pcUsers pc'})
                                    rootAfter
                                    (pgClasses g2)
                            }
    repairUser (g, seen) userNid@(NodeId ui) = case IntMap.lookup ui (pgNodes g) of
        Nothing -> (g, seen)
        Just exact ->
            let ckey = canonOf g exact
                g1 = case HashMap.lookup ckey (pgCanonMemo g) of
                    Just otherNid ->
                        if findNode g userNid == findNode g otherNid
                            then g
                            else snd (unionWithJust userNid otherNid JustCong g)
                    Nothing ->
                        g{pgCanonMemo = HashMap.insert ckey userNid (pgCanonMemo g)}
             in (g1, HashMap.insert ckey userNid seen)

-- ---------------------------------------------------------------------------
-- Compiled patterns and named rules
-- ---------------------------------------------------------------------------

data CSort s = CSVar !Int | CSNode !s ![CSort s]

data CPat s f = CVar !Int ![CSort s] | CNode !f ![CPat s f] ![CSort s]

-- | A rewrite rule with a label and direction for proof tracking.
data NamedRule r s f = NamedRule
    { nrLabel :: !r
    , nrDirection :: !Direction
    , nrLeftPat :: !(Pattern s f)
    , nrRightPat :: !(Pattern s f)
    , nrLeft :: !(CPat s f)
    , nrRight :: !(CPat s f)
    , nrVarNames :: !(IntMap.IntMap String)
    , nrSortVarNames :: !(IntMap.IntMap String)
    }

-- | Label of a 'NamedRule'.
namedRuleLabel :: NamedRule r s f -> r
namedRuleLabel = nrLabel

-- | Direction of a 'NamedRule'.
namedRuleDirection :: NamedRule r s f -> Direction
namedRuleDirection = nrDirection

-- | Original left-hand side pattern of a 'NamedRule'.
namedRuleLeft :: NamedRule r s f -> Pattern s f
namedRuleLeft = nrLeftPat

-- | Original right-hand side pattern of a 'NamedRule'.
namedRuleRight :: NamedRule r s f -> Pattern s f
namedRuleRight = nrRightPat

-- | Build a directional 'NamedRule'.
namedRule :: r -> Direction -> Pattern s f -> Pattern s f -> Either RuleError (NamedRule r s f)
namedRule label dir left right = do
    let (l, vars, sortVars) = compileLeft left
    r <- compileRight vars sortVars right
    let varNames = IntMap.fromList [(idx, name) | (name, idx) <- Map.toList vars]
        sortVarNames = IntMap.fromList [(idx, name) | (name, idx) <- Map.toList sortVars]
    pure (NamedRule label dir left right l r varNames sortVarNames)

-- | Build bidirectional rules ('Forward' and 'Backward') for an equation when well-scoped.
namedEquation :: r -> Pattern s f -> Pattern s f -> [NamedRule r s f]
namedEquation label a b =
    rights [namedRule label Forward a b, namedRule label Backward b a]

compileLeft :: Pattern s f -> (CPat s f, Map.Map String Int, Map.Map String Int)
compileLeft p0 = let (c, (vs, ss)) = go [] p0 (Map.empty, Map.empty) in (c, vs, ss)
  where
    go sorts (PSorted sp p) st = let (sp', st') = goSort sp st in go (sp' : sorts) p st'
    go sorts (PVar v) (vs, ss) = case Map.lookup v vs of
        Just i -> (CVar i sorts, (vs, ss))
        Nothing -> let i = Map.size vs in (CVar i sorts, (Map.insert v i vs, ss))
    go sorts (PNode f ps) st0 =
        let (cs, st') = foldl' (\(acc, st) p -> let (c, st1) = go [] p st in (acc ++ [c], st1)) ([], st0) ps
         in (CNode f cs sorts, st')
    goSort (SVar v) (vs, ss) = case Map.lookup v ss of
        Just i -> (CSVar i, (vs, ss))
        Nothing -> let i = Map.size ss in (CSVar i, (vs, Map.insert v i ss))
    goSort (SNode s ps) st =
        let (cs, st') = foldl' (\(acc, st0) p -> let (c, st1) = goSort p st0 in (acc ++ [c], st1)) ([], st) ps
         in (CSNode s cs, st')

compileRight :: Map.Map String Int -> Map.Map String Int -> Pattern s f -> Either RuleError (CPat s f)
compileRight vars sortVars = go []
  where
    go sorts (PSorted sp p) = goSort sp >>= \sp' -> go (sp' : sorts) p
    go sorts (PVar v) = maybe (Left (UnboundVariable v)) (\i -> Right (CVar i sorts)) (Map.lookup v vars)
    go sorts (PNode f ps) = (\cs -> CNode f cs sorts) <$> traverse (go []) ps
    goSort (SVar v) = maybe (Left (UnboundSortVariable v)) (Right . CSVar) (Map.lookup v sortVars)
    goSort (SNode s ps) = CSNode s <$> traverse goSort ps

-- | Match substitution: concrete 'NodeId' per pattern variable and sort id per sort variable.
data PSubst = PSubst !(IntMap.IntMap NodeId) !(IntMap.IntMap Int)

matchSort :: (Eq s) => ProofEGraph r s f -> CSort s -> Int -> IntMap.IntMap Int -> Maybe (IntMap.IntMap Int)
matchSort _ (CSVar v) k b
    | k == 0 = Nothing
    | otherwise = case IntMap.lookup v b of
        Nothing -> Just (IntMap.insert v k b)
        Just k' | k' == k -> Just b
        _ -> Nothing
matchSort g (CSNode s ps) k b = case IntMap.lookup k (pgSortNodes g) of
    Just (SortNode s' ks) | s == s' -> go ps ks b
    _ -> Nothing
  where
    go (p : ps') (k' : ks') acc = matchSort g p k' acc >>= go ps' ks'
    go [] [] acc = Just acc
    go _ _ _ = Nothing

matchPattern ::
    (Eq s, Eq f) =>
    ProofEGraph r s f ->
    [NodeId] ->
    CPat s f ->
    [(NodeId, PSubst)]
matchPattern g roots pat =
    [ (r, sub)
    | r <- roots
    , sub <- down pat r (PSubst IntMap.empty IntMap.empty)
    ]
  where
    sortsFrom (NodeId i) sorts ss = do
        pc <- IntMap.lookup i (pgClasses g)
        foldM (\b sp -> matchSort g sp (pcSort pc) b) ss sorts
    down (CVar v sorts) classRoot (PSubst vs ss) = case sortsFrom classRoot sorts ss of
        Nothing -> []
        Just ss' -> case IntMap.lookup v vs of
            Just prevNode ->
                if findNode g prevNode == classRoot
                    then [PSubst vs ss']
                    else []
            Nothing ->
                case IntMap.lookup (let NodeId i = classRoot in i) (pgClasses g) of
                    Just pc | rep : _ <- pcMembers pc -> [PSubst (IntMap.insert v rep vs) ss']
                    _ -> []
    down (CNode f kids sorts) classRoot (PSubst vs ss) = case sortsFrom classRoot sorts ss of
        Nothing -> []
        Just ss' ->
            let NodeId i = classRoot
                members = maybe [] pcMembers (IntMap.lookup i (pgClasses g))
             in concatMap (matchMember f kids (PSubst vs ss')) members
    matchMember f kids sub (NodeId mi) = case IntMap.lookup mi (pgNodes g) of
        Just (ExactNode _ f' cs)
            | f == f' && length cs == length kids ->
                matchKids kids cs sub
        _ -> []
    matchKids [] [] sub = [sub]
    matchKids (p : ps) (c : cs) sub = do
        sub' <- down p (findNode g c) sub
        matchKids ps cs sub'
    matchKids _ _ _ = []

instantiateExact ::
    (Hashable s, Hashable f) =>
    PSubst ->
    Int ->
    CPat s f ->
    ProofEGraph r s f ->
    Maybe (NodeId, ProofEGraph r s f)
instantiateExact (PSubst vs ss) rootSort pat g0 = case pat of
    CVar v _ -> (\nid -> (nid, g0)) <$> IntMap.lookup v vs
    CNode f kids sorts
        | all (\sp -> isJust (matchSort g0 sp rootSort ss)) sorts -> do
            (cs, g1) <- instKids kids g0
            Just (addExactNode (ExactNode rootSort f cs) g1)
        | otherwise -> Nothing
  where
    instKids [] g = Just ([], g)
    instKids (p : ps) g = do
        (c, g1) <- instNode p g
        (cs, g2) <- instKids ps g1
        Just (c : cs, g2)
    instNode (CVar v _) g = (\nid -> (nid, g)) <$> IntMap.lookup v vs
    instNode (CNode f kids sorts) g = do
        (cs, g1) <- instKids kids g
        (k, g2) <- case sorts of
            sp : _ -> instSort sp g1
            [] -> Just (0, g1)
        Just (addExactNode (ExactNode k f cs) g2)
    instSort (CSVar v) g = (\k -> (k, g)) <$> IntMap.lookup v ss
    instSort (CSNode s ps) g = do
        (ks, g1) <- instSorts ps g
        Just (internSortNode (SortNode s ks) g1)
    instSorts [] g = Just ([], g)
    instSorts (p : ps) g = do
        (k, g1) <- instSort p g
        (ks, g2) <- instSorts ps g1
        Just (k : ks, g2)

-- | Saturate the proof-producing e-graph under the given limits and named rules.
saturateWithProofs ::
    (Hashable s, Hashable f) =>
    Limits ->
    [NamedRule r s f] ->
    ProofEGraph r s f ->
    (ProofEGraph r s f, Report)
saturateWithProofs limits rules = runProofSat limits rules Nothing

-- | Saturate until two 'NodeId's become equivalent, a fixpoint is reached, or a limit stops it.
saturateUntilEqualWithProof ::
    (Hashable s, Hashable f) =>
    Limits ->
    [NamedRule r s f] ->
    NodeId ->
    NodeId ->
    ProofEGraph r s f ->
    (ProofEGraph r s f, Report)
saturateUntilEqualWithProof limits rules a b = runProofSat limits rules (Just (a, b))

runProofSat ::
    (Hashable s, Hashable f) =>
    Limits ->
    [NamedRule r s f] ->
    Maybe (NodeId, NodeId) ->
    ProofEGraph r s f ->
    (ProofEGraph r s f, Report)
runProofSat limits rules goal g0 = go 0 (rebuildProof g0)
  where
    startNodes = pgNextNode g0
    addedNodes g = pgNextNode g - startNodes
    reached g = maybe False (uncurry (equivalentNodes g)) goal

    go iter g
        | reached g = (g, Report iter (addedNodes g) Equal)
        | iter >= limitIterations limits = (g, Report iter (addedNodes g) IterationLimit)
        | addedNodes g > limitNodes limits = (g, Report iter (addedNodes g) NodeLimit)
        | otherwise =
            let roots = map NodeId (IntMap.keys (pgClasses g))
                matches =
                    [ (r, rootClass, sub)
                    | r <- rules
                    , (rootClass, sub) <-
                        let ms = matchPattern g roots (nrLeft r)
                         in if limitMatches limits > 0 then take (limitMatches limits) ms else ms
                    ]
                (g1, changed) = applyMatches g False matches
                g2 = rebuildProof g1
             in if reached g2
                    then (g2, Report (iter + 1) (addedNodes g2) Equal)
                    else
                        if not changed && pgNextNode g2 == pgNextNode g
                            then (g2, Report (iter + 1) (addedNodes g2) Saturated)
                            else go (iter + 1) g2

    applyMatches g changed [] = (g, changed)
    applyMatches g changed _
        | reached g || addedNodes g > limitNodes limits = (g, changed)
    applyMatches g changed ((r, rootClass, sub@(PSubst vs ss)) : rest) =
        let NodeId iRoot = findNode g rootClass
            rootSort = maybe 0 pcSort (IntMap.lookup iRoot (pgClasses g))
         in case instantiateExact sub rootSort (nrLeft r) g of
                Nothing -> applyMatches g changed rest
                Just (nLhs, g1) -> case instantiateExact sub rootSort (nrRight r) g1 of
                    Nothing -> applyMatches g1 changed rest
                    Just (nRhs, g2) ->
                        let namedVars =
                                Map.fromList
                                    [ (name, nid)
                                    | (idx, nid) <- IntMap.toList vs
                                    , Just name <- [IntMap.lookup idx (nrVarNames r)]
                                    ]
                            namedSorts =
                                Map.fromList
                                    [ (name, sid)
                                    | (idx, sid) <- IntMap.toList ss
                                    , Just name <- [IntMap.lookup idx (nrSortVarNames r)]
                                    ]
                            just = JustRule (nrLabel r) (nrDirection r) namedVars namedSorts
                         in case unionWithJust nLhs nRhs just g2 of
                                (Just didMerge, g3) -> applyMatches g3 (changed || didMerge) rest
                                (Nothing, g3) -> applyMatches g3 changed rest

-- ---------------------------------------------------------------------------
-- Proof trees, LCA explanation, and independent verification
-- ---------------------------------------------------------------------------

-- | An equational proof tree between two concrete terms.
data ProofTree r s f
    = PRefl !(Term f)
    | PSym !(ProofTree r s f)
    | PTrans !(ProofTree r s f) !(ProofTree r s f)
    | PCong !f ![ProofTree r s f]
    | PRule
        !r
        !Direction
        !(Term f)
        !(Term f)
        !(Map.Map String (Term f))
        !(Map.Map String (Term s))
    deriving (Eq, Show)

-- | Error returned by 'verifyProof' when a proof tree is malformed.
data ProofError r f
    = TransMismatch !(Term f) !(Term f)
    | UnknownRule !r !Direction
    | RuleInstanceMismatch !r !Direction !(Term f) !(Term f)
    deriving (Eq, Show)

-- | Extract a proof tree showing that two equivalent 'NodeId's are equal.
explain :: ProofEGraph r s f -> NodeId -> NodeId -> Maybe (ProofTree r s f)
explain g a b
    | not (equivalentNodes g a b) = Nothing
    | a == b = PRefl <$> termOf g a
    | otherwise = explainPath a b
  where
    ancestors n =
        n : case IntMap.lookup (let NodeId i = n in i) (pgForest g) of
            Nothing -> []
            Just edge -> ancestors (feTarget edge)

    findLca x y =
        let setX = IntSet.fromList [i | NodeId i <- ancestors x]
            findFirst [] = Nothing
            findFirst (n@(NodeId i) : rest)
                | IntSet.member i setX = Just n
                | otherwise = findFirst rest
         in findFirst (ancestors y)

    stepsUpTo stop n
        | n == stop = []
        | otherwise = case IntMap.lookup (let NodeId i = n in i) (pgForest g) of
            Nothing -> []
            Just edge -> (n, edge) : stepsUpTo stop (feTarget edge)

    explainPath x y
        | x == y = PRefl <$> termOf g x
        | otherwise = do
            lca <- findLca x y
            let upX = stepsUpTo lca x
                upY = stepsUpTo lca y
            proofsX <- traverse (\(from, edge) -> explainEdge from (feTarget edge) (feJust edge)) upX
            proofsY <- traverse (\(from, edge) -> PSym <$> explainEdge from (feTarget edge) (feJust edge)) (reverse upY)
            combineTrans x (proofsX ++ proofsY)

    explainEdge from to just = case just of
        JustRule label dir vs ss -> do
            tL <- termOf g from
            tR <- termOf g to
            vsTerms <- traverse (termOf g) vs
            ssTerms <- traverse (sortTermOf g) ss
            pure (PRule label dir tL tR vsTerms ssTerms)
        JustCong -> do
            let NodeId iFrom = from
                NodeId iTo = to
            ExactNode _ f csFrom <- IntMap.lookup iFrom (pgNodes g)
            ExactNode _ f' csTo <- IntMap.lookup iTo (pgNodes g)
            if length csFrom /= length csTo
                then Nothing
                else do
                    -- Both nodes share the same symbol f == f' by congruence invariant.
                    _ <- Just f'
                    childProofs <- traverse (uncurry explainPath) (zip csFrom csTo)
                    pure (PCong f childProofs)

    combineTrans start [] = PRefl <$> termOf g start
    combineTrans _ [p] = Just p
    combineTrans _ (p : ps) = Just (foldl' mkTrans p ps)

    mkTrans (PRefl _) q = q
    mkTrans p (PRefl _) = p
    mkTrans p q = PTrans p q

-- | Independently verify a 'ProofTree' against a rule lookup function, returning @(lhs, rhs)@.
verifyProof ::
    (Eq f) =>
    (r -> Direction -> Maybe (Pattern s f, Pattern s f)) ->
    ProofTree r s f ->
    Either (ProofError r f) (Term f, Term f)
verifyProof lookupRule = go
  where
    go (PRefl t) = Right (t, t)
    go (PSym p) = do
        (l, r) <- go p
        Right (r, l)
    go (PTrans p q) = do
        (l1, r1) <- go p
        (l2, r2) <- go q
        if r1 == l2
            then Right (l1, r2)
            else Left (TransMismatch r1 l2)
    go (PCong f ps) = do
        endpoints <- traverse go ps
        Right (Node f (map fst endpoints), Node f (map snd endpoints))
    go (PRule label dir lhs rhs subst _) = case lookupRule label dir of
        Nothing -> Left (UnknownRule label dir)
        Just (patL, patR) ->
            case (substPattern subst patL, substPattern subst patR) of
                (Just expectedL, Just expectedR)
                    | expectedL == lhs && expectedR == rhs -> Right (lhs, rhs)
                _ -> Left (RuleInstanceMismatch label dir lhs rhs)

substPattern :: Map.Map String (Term f) -> Pattern s f -> Maybe (Term f)
substPattern env = go
  where
    go (PSorted _ p) = go p
    go (PVar v) = Map.lookup v env
    go (PNode f ps) = Node f <$> traverse go ps

-- | Number of rewrite-rule and congruence steps in a 'ProofTree'.
proofSize :: ProofTree r s f -> Int
proofSize (PRefl _) = 0
proofSize (PSym p) = proofSize p
proofSize (PTrans p q) = proofSize p + proofSize q
proofSize (PCong _ ps) = 1 + sum (map proofSize ps)
proofSize PRule{} = 1

-- | All rule labels referenced in a 'ProofTree' (preserving order of appearance).
proofRules :: ProofTree r s f -> [(r, Direction)]
proofRules (PRefl _) = []
proofRules (PSym p) = [(r, flipDirection d) | (r, d) <- reverse (proofRules p)]
proofRules (PTrans p q) = proofRules p ++ proofRules q
proofRules (PCong _ ps) = concatMap proofRules ps
proofRules (PRule r d _ _ _ _) = [(r, d)]

-- | Render a 'ProofTree' as a readable equational chain.
prettyProof :: (r -> String) -> (f -> String) -> ProofTree r s f -> String
prettyProof showRule showSym = unlines . go 0
  where
    pad n s = replicate (2 * n) ' ' ++ s
    showTerm (Node f []) = showSym f
    showTerm (Node f cs) = showSym f ++ "(" ++ commaSep (map showTerm cs) ++ ")"
    commaSep [] = ""
    commaSep [x] = x
    commaSep (x : xs) = x ++ ", " ++ commaSep xs
    showDir Forward = "=>"
    showDir Backward = "<="
    go n (PRefl t) = [pad n ("refl " ++ showTerm t)]
    go n (PSym p) = pad n "sym:" : go (n + 1) p
    go n (PTrans p q) = go n p ++ go n q
    go n (PCong f ps) = pad n ("cong " ++ showSym f ++ ":") : concatMap (go (n + 1)) ps
    go n (PRule r dir lhs rhs vs _) =
        let substStr =
                if Map.null vs
                    then ""
                    else " [" ++ commaSep [k ++ " := " ++ showTerm t | (k, t) <- sortOn fst (Map.toList vs)] ++ "]"
         in [pad n (showTerm lhs ++ "  --[" ++ showRule r ++ " " ++ showDir dir ++ substStr ++ "]-->  " ++ showTerm rhs)]
