# 14. Proof-producing e-graphs, slotted e-graphs, and the egraph sublibrary

## Context

`Data.CFTA.EGraph` decides equality and extracts cheapest terms quickly, but two
uses need more than equivalence:

1. Certifying clients (such as a GHC typechecker plugin) need an equational
   proof tree of rule applications and congruences, not only a boolean verdict.
   Tracking concrete node history inside `Data.CFTA.EGraph` would slow down
   unsatisfied queries and ordinary saturation.
2. Higher-order languages with binders (`Lam`, `ForAll`, `DepFun`, `Let`) lose
   sharing in a first-order e-graph: alpha-equivalent subterms become distinct
   e-nodes, and freshness side conditions (such as eta-reduction) need full tree
   walks.
3. Consumers that use only the e-graph modules had to depend on the main `cfta`
   library, which pulls in `liquid-fixpoint` and its transitive closure.

## Decision

Add two sibling modules and a public sublibrary to `cfta`:

- `Data.CFTA.EGraph.Proof` implements proof-producing congruence closure and
  equality saturation (Nieuwenhuis and Oliveras, RTA 2005; Flatt et al., FMCAD
  2022). Each concrete term receives a `NodeId` with fixed child `NodeId`s, and
  a non-compressing proof forest (`pfForest`) stores timestamped rule and
  congruence edges with smaller-tree re-rooting. Rule application instantiates
  both sides concretely so every `PRule` leaf is an exact syntactic instance.
  `explain` extracts a `ProofTree` by lowest common ancestor, and `verifyProof`
  checks it independently.
- `Data.CFTA.SlottedEGraph` implements sorted slotted e-graphs (Schneider et
  al., PLDI 2025). Each e-class carries a set of public `Slot`s, an optional
  hash-consed sort, and a finite automorphism `PermGroup`. Every e-node factors
  through `shapeOf` into a canonical shape with a private binder slot. Merges
  prune redundant slots (propagating upward in `rebuildSlotted`) and record
  self-symmetries for orbit canonicalization. `ematchSlotted` and
  `slottedRewriteWhen` support declarative slotted rewrites with O(1) slot
  freshness checks, alongside capture-avoiding `substApplied`, `applyBetaStep`,
  and `applyEtaStep`.
- `library egraph` (`cfta:egraph`) exposes the automaton and e-graph modules
  without depending on `liquid-fixpoint`.

## Why

- Separating `Data.CFTA.EGraph.Proof` from `Data.CFTA.EGraph` keeps fast
  saturation free of concrete-node and proof-forest overhead on negative
  queries. On `egraph-proof-speed` (`-O1`, un-floated per-repeat fresh goals):
  - `ac-3vars` (500 repeats): 32 us (`EGraph`) vs 26 us (`Proof`, 3 steps, 0.81x).
  - `ac-4vars` (150 repeats): 53 us (`EGraph`) vs 67 us (`Proof`, 10 steps, 1.25x).
  - `len-append-ac-3` (200 repeats): 59 us (`EGraph`) vs 72 us (`Proof`, 6 steps, 1.23x).
  - `ac-5vars` (30 repeats): 290 us (`EGraph`) vs 480 us (`Proof`, 15 steps, 1.65x).
  - `ac-6vars` (10 repeats): 560 us (`EGraph`) vs 1,500 us (`Proof`, 23 steps, 2.66x).
  - `cong-f^2-x` / `cong-f^5-x` (2,000 repeats): 4.0 us / 7.7 us (`Proof`, 3 steps).
  A two-stage caller pays zero proof overhead on failed goals and ~1.25x on
  typical 3–4 variable proofs while `Data.CFTA.EGraph` stays 2.66x faster at
  6 AC variables.
- Keeping `Data.CFTA.SlottedEGraph` separate from first-order `Data.CFTA.EGraph`
  avoids paying `SlotMap` composition and `PermGroup` orbit canonicalization on
  binder-free first-order terms.
- `cfta:egraph` cuts transitive dependencies to eight standard packages
  (`array`, `base`, `containers`, `hashable`, `mtl`, `text`, `transformers`,
  `unordered-containers`), so GHC plugins build against GHC 10.1 without
  rebuilding `liquid-fixpoint`.

## Consequences

- `Data.CFTA.EGraph` is unchanged in API, memory layout, and performance.
- `Data.CFTA.EGraph.Proof` currently uses direct root matching without
  semi-naive delta indexing; if larger proof queries dominate later, adding
  stamps and rarest-symbol anchoring is localized to `matchPattern`.
- `Data.CFTA.SlottedEGraph` caps automorphism groups at 120 elements (5!) per
  e-class to bound orbit canonicalization cost.
- `substApplied` returns `Maybe` and prefers acyclic leaf nodes so a cyclic
  e-class (for example after beta-reducing `(\x -> x) y`) never returns an
  un-substituted node that would falsely prune a live slot.
