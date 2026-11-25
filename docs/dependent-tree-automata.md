# Dependent tree automata

Status: 2026-11-25. `Data.CFTA.Gen.Synthesis.Dependent` has the core of
index terms and normal forms, the search for equality goals and for goals
of relations and vectors (`search`, `candidates`), and case splits for whole
proofs by induction, also on evidence (`splits`). The example
`cfta-proof-search` runs it on holes from HaskLib and PLFH. Transport at
goals that are not equalities, indices that only an argument fixes, and the
GHC host are not implemented.
The working name is Π tree automata, PiTA for short (see
[Decisions](#decisions)).

This page designs a tree automaton for proof search and program synthesis
with dependent types. The target is a typed-hole plugin for the Dependent
Haskell fork of GHC (`~/Code/ghc`, branch `dependent-haskell`), on the model
of [`cfta-ghc`](../cfta-ghc/README.md). The compiler side waits for the
fork's fixes to typed holes with dependent types. The core of the design does
not depend on GHC.

## The problem

The fork adds `foreach (x :: A) -> B`: a function type whose result type
names the runtime argument. GHC writes ordinary functions in types as closed
type families (`T:size`, `T:plus`) and reduces them with their equations. A
proof is a value of `l :~: r`.

These holes are from a probe on compiler `844f309834` (`_build/current`),
with HaskLib in scope:

```haskell
zipLaw :: forall a b. foreach (xs :: [a]) -> foreach (ys :: [b])
       -> size (zip xs ys) :~: minSize (size xs) (size ys)
zipLaw xs ys = _            -- lengthZip xs ys

plusZeroAt :: foreach (k :: Nat) -> plus k 'Zero :~: k
plusZeroAt k = _            -- plusZero k
```

GHC's valid hole fits find no fit for either hole, also with
`-frefinement-level-hole-fits=2`. The fits in the comments typecheck. A
fit for a dependent goal needs three things that the existing automata do
not give:

- The arguments of a `foreach` binder are terms, and the result type
  contains them. In `lengthZip xs ys`, the result type is the type of the
  lemma with `xs` and `ys` in place of its binders.
- Two types are equal when their normal forms under the function equations
  are equal. `plus 'Zero m` is `m`. `plus m 'Zero` is a normal form for a
  rigid `m`, because the equations of `plus` match on the first argument.
- The proofs combine lemmas. A step case of an induction uses the proof for
  the smaller argument.

## What the proofs look like

A survey of HaskLib (`docs/dependent-haskell/hasklib`), its examples, and
the PLFH book (`~/Code/PLFH/hs/PLFH`) gives these shapes. The first column
is the rough order of frequency.

| Shape | Example |
| --- | --- |
| `Refl`, when the two sides have the same normal form | `plusZero Zero = Refl` |
| a congruence over the proof for the smaller argument | `plusZero (Succ m) = congSucc (plusZero m)`, `cong Succ (plusAssoc m n p)` |
| `trans` of a lemma and a congruence | `plusSucc m k `trans` congSucc (plusComm m k)` |
| a match that brings an equality into scope | `case shuntReverse xs (x : ys) of Refl -> Refl`, `rewrite p e` |
| `sym` of a lemma | `timesComm Zero n = sym (timesZeroR n)` |
| one lemma call | `plusComm m Zero = plusZero m` |

The arguments of the lemmas are variables (most often), constructor
applications (`x : acc`), and calls over subterms of the goal (`size xs`,
`zip xs ys`, `foldr plus Zero xs`). A step case uses zero to three lemmas.
Almost every step case calls the proof itself on a pattern-bound smaller
argument.

## Prior art

| Source | What this design takes from it |
| --- | --- |
| Koppel et al., *Searching Entangled Program Spaces*, ICFP 2022 | The terms and their types in one automaton. Equal subterms at two paths stand for one unified type variable. The types are simple or polymorphic. |
| Mishra and Jagannathan, *Liquid Tree Automata*, arXiv:2605.13456, 2026 | The model. An LTA (Definition 2) has states, final states, and transitions `f(q1, ..., qn) -ψ-> q` with a constraint ψ that can apply substitutions of actuals for formals (`θ.ψ`). Algorithm 1 grows the automaton by size, prunes, finds similar transitions by subtyping, and merges them. Theorems 1 and 2 give soundness and completeness up to the size bound. |
| Flatt et al., *Small Proofs from Congruence Closure*, FMCAD 2022 | A proof of `a = b` is a path in a spanning tree of the e-class. Each edge has a justification: an input equality, or a congruence of children. The DAG size of a proof is the number of distinct input equalities. |
| Janjić, *Program synthesis with dependent types*, TU Delft MSc thesis, 2024 | A search branch keeps its unsolved unification constraints. After each refinement, the search runs unification on them again. It prunes the branch at a violation and solves metavariables when a constraint becomes solvable. |
| Agsy, Mimer (Agda), Lean `exact?`, Aesop | The host's unifier and conversion check decide each candidate. Lean selects the candidate lemmas by the head of their conclusion before the check. (From summaries, not read in full.) |

These searches found no tree automaton or e-graph for proof search with Π
types. The closest is Rand et al. (EGRAPHS 2024). It encodes a Coq library
in egglog without the dependent types and lets Coq check the proofs.

## The automaton

### Index terms and normal forms

An **index term** is a term that the fork accepts as a `foreach` argument: a
variable, a literal, a constructor application, or a call of a function
that has published equations, built from index terms. A lemma call, a
`case`, or a lambda is not an index term.

The **normal form** of an index term follows the semantics of a closed type
family. The equations of a function are ordered. An equation applies when
its patterns match, and every earlier equation is apart from the call. A
substitution comes first, then the normal form. Two cases fix the behaviour
against the fork:

- `plus n 'Zero` is a normal form for a rigid `n`.
- `plus 'Zero m` has the normal form `m`.

### States

A **state** is a pair (τ, ι):

- τ is a type in normal form, without unification variables.
- ι is the normal form of the term, when the term is an index term. Else ι
  is absent.

The pair is the whole key of the state. In the calculus of this page, a type
contains only index terms. So the typing of a context depends on a subterm
only through its type and, for an index term, its normal form. Two terms
with one state can replace each other in every context. In particular, all
proofs of one equality are one state.

An LTA merges a state into a similar one by subtyping. Here the merge is
exact: two states are one state when their pairs are equal.

### Transitions

A component `c : (x1 : A1) -> ... -> (xn : An) -> B` has a binder for each
parameter. A `foreach` binder can occur in the later parameter types and in
`B`. For a substitution σ of index terms for the binders, the transition is

    c(q1, ..., qn) -> q

where τ(qi) is the normal form of `Ai σ`, ι(qi) is `σ(xi)` for a `foreach`
binder, and τ(q) is the normal form of `B σ`. ι(q) is the normal form of the
call when `c` is a constructor or a function with published equations, and
absent otherwise.

As an LTA constraint, this transition is a substitution followed by
equality of normal forms. The construction solves the constraint when it
builds the transition: there is one transition for each σ. A parameter type
that depends on an earlier argument then gives a different child state for
each value of that argument.

### Where the substitutions come from

1. **Matching.** The construction matches the normal form of `B`, with a
   variable for each binder, against the goal state's type, as Lean selects
   lemmas by their conclusion. For an equality goal it also matches each
   side of the conclusion against the subterms of the goal's sides, as the
   triggers of E-matching in an SMT solver do. The construction checks each
   match: the normal form of `B σ` must be the goal type.
2. **Rewrites.** For an equality goal, a step replaces a subterm of the left
   side by the other side of an equation that matches it, in normal form.
   So the terms between the two sides come from the equations, not from a
   guess. A side of an equation that is a bare variable does not start a
   rewrite, as a trigger of E-matching does not.

A use of an equation needs a binding for each of its dependent parameters.
The search for equality goals leaves out an equation whose dependent
parameters matching does not determine.

Each binding must have the type of its parameter. The types come from the
schemes of the constructors and functions and from the types of the
variables in scope. A use unifies the declared types of all its parameters
with the types of their bindings. Without this check the right side `m` of
`plusZero` matches every term, also a list. A binding of unknown type
passes, because GHC checks each candidate.

### Equality goals

An equality state is the pair `(l, r)` of the sides of `l :~: r`, in normal
form. Its transitions:

| Transition | Children | Condition |
| --- | --- | --- |
| `Refl` | none | `l` and `r` are equal; then no other transition |
| a use of a lemma, a hypothesis, or the induction hypothesis | the proofs of its ordinary parameters | the use concludes `l :~: r` forward, or `r :~: l` (then it stands for `sym`) |
| a rewrite step | the proofs of the use's ordinary parameters, and `(l', r)` | a use at a subterm of `l` gives `l'`, no larger than the larger side plus a slack |

An equational proof is a chain of rewrite steps from `l` to `r` (Birkhoff),
so only the left side moves, and the right side of a chain stays fixed. A
step at a subterm stands for a `cong` around the use, and the chain for a
`trans` of its steps; the search gives each derivation in that form. The
number of states grows with the terms that the steps reach, not with pairs
of terms. An earlier version moved both sides with `trans` middles and
`cong` decompositions: it needed 2000 states (truncated) and 3.1 s for
`timesInterchange`, against 61 states and 26 ms for the chains.

`sym` stands only at the leaves, as the backward use of an equation. The
induction hypothesis is a call of the enclosing definition whose dependent
arguments decrease lexicographically: some argument is a strict subterm of
the clause's argument, and each argument before it is the clause's
argument. So `plusComm m k` is one in `plusComm m (Succ k) = _`, and
`lengthReverseOnto xs (x : acc)` is one in `lengthReverseOnto (x : xs) acc
= _`.

The construction starts at the goal state and grows by depth, one round at a
time. The table is an explicit cfta automaton with cycles, and
`termsByCost` of cfta lists its terms by cost, cheapest first. The cost is
the number of uses, and `Refl` costs nothing. A derivation of cost `c` lies
within `c + 1` rounds, so the construction stops when the cheapest
derivation costs less than the number of rounds. This is congruence closure
with a proof for each equality: the first term of the goal state is the
proof with the fewest uses, counted in a tree. Flatt et al. minimize DAG
size instead. The cfta e-graph has no explanations, so the automaton gives
the proofs as its terms.

### Goals of other types

A state of a type that is not an equality, as `LE ('Succ m) ('Succ n)` or
`Vec a ('Succ n)`, has a transition for each variable of the scope with the
type, and for each use of a component (a constructor, a function, or a
lemma) or of the induction hypothesis whose result type is the type. A call
in a result type, as the `plus m n` of `vappend :: Vec a m -> Vec a n ->
Vec a (plus m n)`, binds nothing in the match; the ordinary parameters then
bind the rest from variables of the scope, and the normal form of the result
must be the goal. Such a derivation is written as an application, with its
arguments in the order of the parameters: `SleS (plusMonoR n pq)`,
`VCons x (replicateV n x)`.

The variables of a problem's scope are terms. An index variable of a type
that is not a term, as the `m` of `leTrans :: LE m n -> LE n p -> LE m p`,
is not one of them, so a split cannot match on it.

A split can match on a value of a relation, as `pmn :: LE m n`, and on an
index variable that a constructor of the goal's type fixes, as the `n` of
`leRefl :: foreach (n :: Nat) -> LE n n`. The constructor's result unifies
with the variable's type, with the index variables of the types flexible.
A clash drops the branch as impossible, and the unifier refines the goal,
the scope, and the clause arguments of the branch. A branch can split again,
two levels deep:

    case pmn of { ZleN -> ZleN; SleS pmn' -> (case pnp of { SleS pnp' -> SleS (leTrans pmn' pnp') }) }

The clause arguments of the induction hypothesis cover every parameter. A
call can pass a variable of the scope that is the clause's ordinary argument
or inside it, as `leTrans pmn' pnp'` above. The definition that holds the
hole is only the induction hypothesis, not an ordinary component.

For a proof, each inhabitant of the goal is as good as another. For a
program of an indexed type the type does not fix the meaning: the second
split of `vappend` is `... VCons x (vappend xs' (VCons x ys'))`, which has
the type but repeats `x`. The first candidate is the right one, and a rule
as Hectare's, that a program uses each argument once, would remove such
candidates.

### What the automaton does not decide

The automaton over-approximates the fits:

- Matching is syntactic, on normal forms. A substitution that would make an
  equation fire after instantiation can be missed.
- The fork checks some arguments by their syntax. A board note reports that
  it rejects `Fst morePair` as a `foreach` argument and accepts a name for
  the same term.

So the goal state gives a stream of candidates, smallest first, and the host
checks each one, as mode (b) of `cfta-ghc` does. The stream keeps a call of
the definition that holds the hole only as an induction hypothesis.

## Relation to the existing modes

`cfta-ghc` has two modes. Mode (a) lists Hectare's programs over erased types.
Mode (b) builds states from GHC's own goals. Each state is a goal type up to
the names of its unification variables. The host gives the refinements of a
goal (`Goals` in `Data.CFTA.Gen.Synthesis.States`).

Mode (b) builds a child state from the child goal before its siblings unify.
A middle term of `trans` is a unification variable in both child goals, so
each child would stand for every proof with one free side. The construction
on this page puts the index terms in the state key instead, and it gives one
transition for each value of an undetermined binder.

The core uses its own representation of types and index terms, as Hectare
uses its erased types. A GHC host translates the hole's scope into
components, and the equations of the `T:` families into the equations of the
core. Then it checks the candidates in `TcM`.

## Output

The automaton gives derivations: uses with their arguments and directions,
`Trans`, and `Cong` with positions. A separate step writes a derivation as
a Haskell expression that can replace the hole. The corpus has several forms
for one derivation: `trans p q`, `cong @(plus m) p`, `cong Succ p` (PLFH's
visible `cong`), `congSucc p`, `case p of Refl -> e`, and `rewrite p e`.

The writer gives each derivation in two forms:

- A case chain. One forward use is the call itself, as `lengthZip xs ys`.
  Another derivation is a chain of matches on its uses, each once:
  `case plusSucc m k of Refl -> case plusComm m k of Refl -> Refl`. The
  matches give GHC the equations as givens, and GHC's solver rewrites with
  them. It needs only `Refl` in scope.
- A term, which follows the steps of the derivation: `sym` for a backward
  use, `trans` for a chain, and `cong` with a type application for a step at
  the last argument of a call, as
  `trans (cong @(plus x) (foldrPlusSeed xs z)) (sym (plusAssoc x (foldr plus Zero xs) z))`.

GHC gives each given one orientation, and it does not decide every equation
that the givens imply. The case chain of the step case of `foldrPlusSeed`
needs the given of the induction hypothesis from right to left, and the fork
rejects it; the term form compiles, and it is PLFH's own proof. The fork
also rejects a call as a retained argument in a case scrutinee unless the
binder's type is given, as `appendNilR @a (rev ys)` (entry 5 of
`pita-notes.md`). So the host checks the forms in order and keeps those that
GHC accepts.

A derivation whose uses include all the uses of an earlier candidate is not
a candidate: the earlier candidate proves the goal with fewer equations.

A hole that holds a whole proof by induction, as `plusComm m n = _`, gets
split candidates. The search matches on a variable that blocks a call of the
goal and searches each branch on its own, with the constructor in the
clause arguments of the induction hypothesis:

    case n of { Zero -> plusZero m; Succ n' -> (case plusSucc m n' of Refl -> case plusComm m n' of Refl -> Refl) }

A split is a candidate when each branch has one. Splits go one level deep.

The first candidates and splits of the example compile on compiler
`844f309834` of the fork at `-O0`, as the bodies of their definitions, and a
candidate without `plusSucc` in the step case of `plusComm` does not. At
`-O2` the fork rejects a proof that uses the equations of `++` while its
rewrite rules are on (GHC-83605), as for any proof; HaskLib turns the rules
off in such a module.
The example `cfta-proof-search` finds the corpus proof first for each of
its HaskLib and PLFH holes, with the lemmas of the Induction and Lists
chapters of PLFH in scope. With all 25 lemmas of both chapters in scope at
once, as a module that imports both has them, each hole of the example
takes at most 30 ms at `-O0`. For the rearrangement `plus (plus m n) (plus p q) :~: plus (plus
m (plus n p)) q` it finds two uses of `plusAssoc`, where PLFH uses three.

## The GHC host

This section is a design. The host waits for the fork's fixes to typed holes
(Wave 6B), and its API calls are not yet checked.

A hole-fit plugin in `cfta-ghc` takes GHC's `TypedHole`, builds a `Problem`,
runs `candidates` and `splits`, checks each candidate in `TcM`, and adds the
ones that GHC accepts after GHC's own fits.

| Part of the problem | From GHC |
| --- | --- |
| goal | the hole's type, zonked: a type constructor application is `TCon`, a promoted constructor `ICon`, a source-table family `T:f` applied to arguments `ICall f`, `TermVarTy x` the variable `x`, `TermAppTy f x` a call of `f` |
| equations | the branches of each `T:f` family that the goal and the components name, from its `CoAxiom`: a promoted constructor in a left side is a constructor pattern, a variable a variable pattern |
| schemes | the types of the data constructors and of the source-table functions |
| datatypes | the data constructors of each type constructor that the problem names |
| scope | the local term variables of the hole, with their types |
| components | the candidates of the hole whose result type is an equality, or has the head of the goal's type: lemmas, constructors of relations, and functions; a `foreach` binder is a dependent parameter, and an invisible variable an implicit one. A definition of the same module that depends on the definition that holds the hole is not a component: a candidate that uses it type-checks and loops |
| induction | the definition that holds the hole and the clause's argument for each parameter, from the patterns of the clause in the renamed source, found by the hole's span. The givens of the hole's implications do not name the pattern of an ordinary argument, as the `SleS p` of `leTrans (SleS p) (SleS q) = _` |

Each candidate text is parsed as an expression, renamed in the hole's local
environment, and checked against the hole's type under its implications, as
`tcCheckHoleFit` checks an identifier. A derivation has several texts: the
case chain, the term form, and both with type applications for the type
variables of each use (entry 5 of `pita-notes.md`). The host tries them in
this order and keeps the first that GHC accepts. A split keeps a branch's
first accepted candidate. The names `Refl`, `sym`, `trans`, and `cong` must
be in scope for a form that uses them.

The core gives text today. For the host it must give structure instead,
and the host renders at the edge: the forms of one derivation as
alternatives, the alternatives of each branch of a split (the base branch of
`revAppend` fails on its first form), and the instantiation of the type
variables of each use, for the type applications. Which dependency data and
which source patterns a plugin can reach in the fork is not yet checked.

## Plan

Each step is one change that can be reviewed:

1. Done. The core in `cfta-generator`, without GHC: index terms, normal
   forms with closed-family semantics, matching, and telescopes.
2. Done. The automaton for equality goals, with typed bindings and the
   induction hypothesis. The example `cfta-proof-search` checks each
   derivation with a checker of its own.
3. Done. Case splits: a candidate for `plusComm m n = _` that matches on a
   `foreach` argument and proves each branch, with the induction hypothesis
   of the branch.
4. Partly done. Goals of relations and vectors: component applications,
   splits on evidence with refined indices, and the induction hypothesis on
   ordinary arguments. Left: transport at a goal that is not an equality
   (`case plusZero n of Refl -> v`), an index that only an argument fixes
   (`vappend (VCons x VNil) ys` at `Vec a ('Succ n)`), and the rule that a
   program uses each argument once.
5. The GHC host, after the fork's typed-hole fixes land. The fork's Wave 6B
   fixes the valid hole fits for dependent goals (`524ac38a48`).

The checker of the example uses the same normal forms as the automaton, so
it tests only the bookkeeping of the automaton. In step 5 GHC checks the
candidates and the normal forms.

## Decisions

Matti decided these on 2026-11-25:

1. **The name.** DTA reads as *deterministic* tree automaton in TATA, which
   the glossary cites, and PTA already names pushdown and probabilistic tree
   automata. The working name is Π tree automata, PiTA in ASCII. It is not
   final.
2. **The induction hypothesis.** The search uses it, with structurally
   smaller arguments. The goal is a search that finds the proofs that people
   want to write, so it must be strong.
3. **The proof terms.** A candidate is an expression that can replace the
   hole.
4. **The scope.** Equality goals first, then `Vec`, `Fin`, and other indexed
   goals.
