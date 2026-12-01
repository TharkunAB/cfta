# Dependent tree automata

Status: 2026-11-26. `Data.CFTA.Gen.Dependent.Index` has the core of index
terms and normal forms (it was part of the search module until 2026-12-01).
`Data.CFTA.Gen.Synthesis.Dependent` has the search for equality goals and for goals
of relations and vectors (`search`, `candidates`), proofs from types with no
value, matches on `Refl`, and case splits for whole proofs by induction, on
evidence, and on a recursive call (`splits`). The plugin also searches at a
hole of a function type, and gives a lambda. The example
`cfta-proof-search` runs it on holes from HaskLib and PLFH. The plugin
`Data.CFTA.GHC.Dependent` of `cfta-ghc` gives its candidates as fits for the
typed holes of the fork, and GHC checks each candidate (see [The GHC
host](#the-ghc-host)). Indices that only an ordinary argument fixes are
not implemented.
The working name is Π tree automata, PiTA for short (see
[Decisions](#decisions)).

This page designs a tree automaton for proof search and program synthesis
with dependent types. The target is a typed-hole plugin for the Dependent
Haskell fork of GHC (`~/Code/ghc`, branch `dependent-haskell`), on the model
of [`cfta-ghc`](../cfta-ghc/README.md). The core of the design does not
depend on GHC.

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
| Mimer (`Agda/Mimer/Mimer.hs`, Agda 2.8), Idris 2 expression search (`TTImp/Interactive/ExprSearch.idr`, `Core/AutoSearch.idr`), Norman and Avigad, *Canonical for Automated Theorem Proving in Lean*, ITP 2025 | Read on 2026-11-27. Each makes a metavariable for each argument of a head symbol and solves it by unification. Idris 2 searches the explicit arguments from right to left, because a later argument can solve an earlier one. The witnesses of this design are a restricted form of that: a function or a variable of the scope of the witness's type, or the other side of an equality argument. Mimer does no case split (its source has a TODO). Idris 2 splits only in a helper definition that it generates. The files read show no split inside a lambda, so the LambdaSplit of this design has no model in them. Mimer orders its search by the sum of the costs of the components. Canonical uses iterative deepening on an entropy bound. |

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
hole is only the induction hypothesis, not an ordinary component. An
equation lemma from evidence, as `bumpDeterm :: BumpFin c x y1 -> BumpFin c
x y2 -> y1 :~: y2`, takes a variable of the scope for each ordinary
parameter that is not an equality, as the induction hypothesis does. When
such an argument fixes a dependent parameter (`o :: One ('X1 b)` fixes the
`b` of `toFromOne`), the instance of the lemma is in normal form, as the
states are.

A definition that calls the definition of the hole back is a recursive call
too, and GHC does not check that such a recursion ends. The host reads the
body of the other definition and gives the search its calls of the hole's
definition, each argument as a parameter of the other definition or a field
of one. A call of the other definition is a candidate when each of these
calls, with the call's arguments, is lexicographically smaller than the
clause (the size-change principle for cycles of two definitions):

    toFromOne (X0 b) o = case o of { OneX0 o' -> toFromDoubleOne b o' }

where `toFromDoubleOne b o` calls `toFromOne b o`. The other definition
must call no third definition of the cycle, and it must call itself only
with its parameters or their fields at the positions that its calls of the
hole's definition take.

A type with no value proves every goal, and a function from it proves a
negation. A type has no value when it is an equality whose sides have
different constructors at one place (`'Zero :~: 'Succ n`), or a data type
where no constructor's result unifies with it (`LE ('Succ m) 'Zero`). So a
function state with such an argument has the leaf `\case {}`, and a
variable or a hypothesis of such a type gives each state the leaf `case x
of {}`. A data type with no constructors, as `Void`, has no value too. A
lemma or a function of the scope with such a result type gives each other
state a step with one child, the result type: `case remIrrefl r of {}`, for
`remIrrefl :: RemoveFin c c y -> Void`.

A variable of the scope with a function type proves the result of its type,
with a child for each argument: `neq :: Not (m :~: n)` proves `Void` from a
proof of `m :~: n`. The negation of an equality whose sides unify, as `Not
('Succ m :~: 'Succ n)`, needs a function that matches on `Refl`. The unifier
of the two sides (`m := n`) refines the scope and the result, and the body
is its own search in the refined problem:

    No (\Refl -> neq Refl)

A nested search has a quarter of the states, so that the searches nest at
most three deep.

A recursive call can need a type argument that GHC does not infer. In the
`ULam` clause of `congRename :: forall m n (r1 :: Rename m n) (r2 :: Rename m
n). RenEq r1 r2 -> foreach (t :: UTerm m) -> renameU r1 t :~: renameU r2 t`,
the induction hypothesis binds `r1 := extU r1`, and GHC does not solve `r1' x
~ extU r1 x`. A use of the induction hypothesis whose binding of a type
variable is a call writes type applications in the order of the signature,
with a wildcard for the others. Its argument of a dependent function type is
a child of the use, and a lambda proves it. A rewrite takes a binding that
the matched subterm does not give from the right side of the goal at the
same position, and a variable that only the type of a dependent parameter
has (the `m` of `t :: UTerm m`) takes its binding from the type of the
binding (`b :: UTerm ('Succ m)`). The termination check leaves out the
parameters of a dependent function type, which have no structural order:

    case congRename @_ @_ @(extU r1) @(extU r2) (\x -> congExt eq x) b of Refl -> Refl

An argument of a function type whose argument is not an equality and has a
value gets a lambda: the argument is a new variable of the scope, or a pair
gives a variable for each field, and the body is a nested search for the
result. So the decisions of an implication and of a conjunction are

    Yes (\x -> case notP x of {})    No (\x -> notQ (x p))    No (\(x, y) -> notP x)

The goal itself gets no lambda from the search: the plugin introduces the
binders of a goal of a function type (see [The GHC host](#the-ghc-host)).

A split can also match on a call of the induction hypothesis whose result is
a data type and not an equality, as the step case of a decision procedure
does. Each constructor of the result type gives a branch, a field of an
equality type is a hypothesis of the branch, and the splits whose branches
do not split come first:

    case decEqSize m n of { Yes r1 -> Yes (case r1 of Refl -> Refl); No r1 -> No (\Refl -> r1 Refl) }

A call whose result is an equality of two constructor terms, as `synthUnique
l1 l2 :: TArr a1 b1 :~: TArr a2 b2`, gives a split with the one branch
`Refl`, under the unifier of the two sides. A rewrite does not use the
injectivity of `TArr`, and the goal `b1 :~: b2` needs it:

    case synthUnique l1 l2 of { Refl -> Refl }

A lemma from evidence whose equality refines a type of the scope gives such
a split too (`case normalPar nm p of { Refl -> normalParSteps nm ps }`), and
so does a hypothesis whose sides unify (`case eq of { Refl -> mkArrSubFactor
a b lt1 lt2 }`). The unifier keeps the names of the variables of the scope,
which a candidate can write. A variable on one side of an equality in the
goal, with a constructor on the other side, is a variable to split on, as
the `b` of `decEqTy TNat b = _` at `Either (Not ('TNat :~: b)) ('TNat :~:
b)`.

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

A split is a candidate when each branch has one. GHC can reject a candidate
that the search accepts, so each branch gives its first three candidates,
and the splits of a variable are the combinations of one candidate of each
branch, the first candidates first, at most six. A branch can split again,
two levels deep in all, and the splits whose branches do not split come
first.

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

The plugin `Data.CFTA.GHC.Dependent` in `cfta-ghc` is the host. It builds
only with the fork (GHC 10.1), and it works on `_build/current`:

```haskell
{-# OPTIONS_GHC -fplugin=Data.CFTA.GHC.Dependent #-}
```

For each hole, the plugin translates the hole to a `Problem`, runs
`candidates`, and runs `splits` when `candidates` finds nothing. It checks
each text in GHC, as GHC's own hole fits check an identifier: it parses the
text, renames it in the hole's local environment (its reader environment,
its local variables, and the givens of its implications, as the fork's own
hole fits restore them), checks it against the hole's type, and solves the
wanteds under the hole's implications. The definition of the hole is not a
local variable of the check, because a recursive call has the polymorphic
type of the signature. The fork runs the plugin in the local environment of
the hole, which names the definition by its monomorphic binder, so the check
removes that name. The plugin gives the texts that GHC accepts as fits,
before GHC's own valid fits, and drops a fit of GHC that writes one of them,
also with a type application (`lengthAppend @a` for `lengthAppend`).
With Dependent Haskell, GHC also computes refinement fits by default and
gives the plugin each list; the plugin searches once for each hole and adds
its fits to the valid fits only. A hole that does not translate gets GHC's
fits only. A derivation has two forms, the case chain and the term form, so
that a form that GHC rejects leaves the other one.

A hole can have a function type, as the hole of `lengthReverseLaw = _` with
the type `foreach (xs :: [a]) -> size (reverse xs) :~: size xs`. The search
has no type for a `foreach` binder. When the search of the hole gives no fit
that GHC accepts, the plugin searches again with the visible binders of the
hole's type as local variables, as for the clause `lengthReverseLaw xs = _`.
The binders are also arguments of the induction hypothesis, after the
clause's patterns, so that a split on a binder has the induction
hypothesis. A fit of this search is the body of a lambda of the binders. An
application of names that ends in the binders loses them (eta reduction):
`\xs -> lengthReverse xs` is `lengthReverse`. GHC checks the whole fit
against the hole's type. A goal of a function type that the first search
has, as a negation, keeps its fits.

| Part of the problem | From GHC |
| --- | --- |
| goal | the hole's type, zonked: a type constructor application is `TCon`, a promoted constructor `ICon`, a source-table family `T:f` applied to arguments `ICall f`, `TermVarTy x` the variable `x`, and a call of a variable (`TermAppTy f x`, or an `AppTy` of a variable) `ICall f`. A cast changes only the kind, and the translation removes it. Invisible arguments (the kind of `:~:`) do not translate |
| names | GHC tidies the hole's type before the plugin sees it, so that the `m` of a clause can be `m1` in the hole's type. Tidying keeps the uniques, and the plugin names each variable of the goal by the local variable with the same unique |
| equations | the branches of the axioms of the closed families that the problem reaches: a promoted constructor in a left side is a constructor pattern, a variable a variable pattern. A family with a branch that does not translate has no equations |
| schemes | the kinds of the families, and the types of the promoted constructors |
| datatypes | the data constructors of each data type that the problem reaches |
| scope and hypotheses | the local variables of the hole (`ctl_bndrs` of the hole's location): a variable of an equality type is a hypothesis, and another variable is in the scope. A dependent function type is a type constructor `foreach` with its binder, the binder's type, and the body, so that a variable of such a type is in the scope and is a component too. A polymorphic type inside a type, as the `f :: forall x. p x -> q x` of `mapAll`, is a type constructor `forall` with its binder and the body, in the same way. A section of the equality, as the `(:~:) x` of `In x xs = Any ((:~:) x) xs`, is the index term `ICon ":~:" [x]`, and the normal form of a type writes `ICon ":~:" [x, y]` as the equality `x :~: y`. A numeral at a Peano type, as the `1` of `foldr times 1 xs`, is the family application `FromNatural Nat 1` in the type of a variable or a candidate, and the plugin normalises such a type with the family instances. A variable of a variable pattern on a `foreach` argument is not in the binder stack, and the goal has a copy of it: the plugin finds it by its name. The binder stack can also hold the top-level definitions of the module, with their polymorphic types (seen on `7fd0ca5ce2`). Such a type does not translate, and the definition is a component, from GHC's candidates. At a hole whose type is a type variable, GHC gives only the local variables (entry 13), and the plugin adds the global names of the module's scope. Another local variable whose type does not translate, as a hypothesis `gf :: foreach (x :: a) -> g (f x) :~: x` or a function `g :: foreach (x :: a) -> b x -> c x`, is a component with the hole's names, whatever its result |
| givens | the equalities of a match on evidence (`m ~ 'Succ m1` for `leAntisym (SleS p) (SleS q) = _`), and of the context of a constructor (`lookupEnv e x ~ 'MkClos m d`, of the class `~`), unified, and substituted in the goal and in the types of the local variables. A call has one value: two givens with equal calls unify their other sides |
| components | GHC's candidates of the hole whose types translate and whose results are an equality, have the type constructor of the goal, or are a data type with no constructors (`Void`). A class constraint of a candidate's type does not translate, because GHC solves it at the use (`decEq :: DecEq a => foreach (x :: a) (y :: a) -> Dec (x :~: y)`). A candidate with an equality constraint (`~`, `~~`, `Coercible`) does not translate. Not components: the local variables, the definition that holds the hole, the definitions of the module that use it (from the module's definitions and uses, `tcg_dus`), because a fit that uses one can loop (such a definition can be a recursive call through its body instead, see above), and equalities between two variables from equalities only (`Refl`, `sym`, `trans`), because the search has these steps itself |
| induction | the definition that holds the hole and the patterns of its clause. When the fork writes the clauses as one clause with a case on each `foreach` argument (entry 10), the case alternatives around the hole give the arguments of the source clause, as `UApp l r` for `congRename eq t` with `case t of UApp l r -> _`. GHC 10.1 keeps the renamed `Match` of the clause in the error context of the hole's location (`MatchInCtxt`), so the plugin needs no source lookup. A wildcard is the variable `_`, as the hole's type names the binder of a wildcard on a `foreach` argument. The other definitions of the hole's cycle, with their calls of the hole's definition from the renamed source of the module (`keepRenamedSource`), are recursive calls through their bodies |

The plugin is in an `OPTIONS_GHC` pragma of the module with the holes.
Since `85e78c2779` (Wave 12), a plugin does not change which modules
typecheck (entry 6 of `pita-notes.md`), so the module with the holes can
also define the functions of its proofs. The plugin keeps the renamed source
of the module (`keepRenamedSource`) for the calls of a cycle. It writes the
term form of `cong` as the `cong` in scope takes its function: as a visible
argument for the `cong` of dependent-base and of PLFH (`forall (f :: a ->
b) -> ...`), and as a type application for a `cong` with a type argument. It
does not try both, because GHC rejects one of them and each candidate costs
a check.

`cfta-ghc/test/dependent/check.sh` compiles the hole modules with the
plugin, with dependent-base from its checkout. It compares the fits with a
golden file for each module, and it compiles each module with the first fit
of each hole in its place. It compiles at `-O0`, because with `-fno-code`
the interfaces of dependent-base lack the equations of some functions (entry
12). Each hole of `PiTAHoles.hs` gets a correct first fit: a lemma of
dependent-base (`lengthZip xs ys`), a step case with its hypothesis, another definition of
the module with the goal's type (`plusZeroR' m`), a proof by cases with a
split (`case m of { Zero -> Refl; Succ m' -> Refl }`), a constructor of a
relation with the induction hypothesis (`SleS (leRefl n)`), a transport
(`case plusZeroL n of Refl -> v`), the induction hypothesis on evidence
(`case leAntisym p q of Refl -> Refl`), a negation (`No (\case {})`), the
split on the recursive call of a decision, a clause with a wildcard, and a
recursive call through another definition (`case minSizeSelf' m of Refl ->
Refl`), and two holes of a `foreach` type: a lemma without its binders
(`lengthAppend`), and a lambda with a split and the induction hypothesis
(`\m -> case m of { Zero -> Refl; Succ m' -> ... minSizeSucc m' ... }`),
and an application of local variables of dependent function types
(`g x (f x)`). Four holes cover the round of 2026-11-27: a negation that
splits on its argument (`No (\x -> case x of { Left x1 -> notP x1; Right x1
-> notQ x1 })`), a witness that an equality argument fixes (`Same (plus n
Zero) Refl`), functions as the witnesses of a record (`MkIso flipBool flipBool
flipBoolTwice flipBoolTwice`), and a membership in the empty list
(`\case {}` for `Elem x '[] -> Void`). The search knows the fields of a
constructor only from a candidate, so the last hole needs `Here` and
`There` in scope. Three definitions of a cycle whose calls would loop are not fits:
`minSizeUp`, which calls the hole's definition with a larger argument,
`tokenGrow`, which grows that argument in a call of itself, and `tokenSame`,
which passes a variable of a case on its parameter. In `PiTANoRefl.hs`,
`Refl` is not in scope, so that GHC rejects the case chain of the step case
of PLFH's `foldrPlusSeed`, and the plugin gives its term form. The `cong` of
that module takes its function as a type argument (`TypeCong.hs`), so the
check covers both forms of `cong`.

An evaluation punches a hole into each clause of each definition of PLFH
whose signature mentions `:~:`, at a copy of the book pinned on 2026-11-25:
291 clauses, in 11 modules of Part 1, 6 of Part 2, and 2 of Part 3. Proofs
whose result is evidence (`LE`, typing derivations) and programs of indexed
types (`Vec`, `Fin`) are not in it. The book imports HaskLib, so the
evaluation uses HaskLib and `examples/open-evaluation` of `85e78c2779`. On
`945ea7a737` (Wave 16), GHC reports every hole. With the plugin at
`0ca087776`, 257 holes got a fit that GHC accepts, and 185 of these fits
were the book's own proof. Lambda goals (see [The GHC host](#the-ghc-host))
add the fit `lengthReverse` of `lengthReverseLaw = _`, the book's proof.
Retained matches (see [The GHC host](#the-ghc-host)) add the `UApp` clauses
of `congRename` and `congSubst`, as `case congRename eq l of Refl -> case
congRename eq r of Refl -> Refl`. Type arguments of recursive calls add their
`ULam` clauses and `renameCompEq`, as `case congRename @_ @_ @(extU r1)
@(extU r2) (congExt eq) b of Refl -> Refl`. That gave 263 fits. The changes
of the round of 2026-11-27 add nine fits, and no hole loses its fit:

* A hypothesis of a dependent function type of a lemma, as the
  `SubEq s1 s2` of `congSubst`, is a child proof. With type arguments of
  lemma uses where GHC cannot infer them, this adds four proofs of
  Substitution, as `subSub tw uw m` for `subSubW tw uw (MkHasTerm m) = _`
  and `congSubst @_ @_ @(singleSubstU w) @(consSubst w ids)
  (singleAsConsAt @_ @w) b` for `substSingleAsCons b = _`.
* A witness that an equality fixes adds `Pair (plus m n) Refl` for
  `plusExists m n = _`, the book's proof.
* Sections of the equality add `No (\case {})` for `decIn _ _ [] = _`, the
  book's proof. Splits on the decisions of the parts, with lambdas that
  split inside a negation, add the step case of `decIn`.
* Numerals of a Peano type give `foldrTimesSeed` and `foldrTimesAppend`
  their induction hypothesis, and that adds their step cases.

| part | holes | fits | the book's proof |
| --- | --- | --- | --- |
| 1 | 168 | 163 | 117 |
| 2 | 109 | 98 | 61 |
| 3 | 14 | 11 | 10 |

`cfta-ghc/test/dependent/evaluate.sh` is the evaluation (see [Building on
the Dependent Haskell
fork](dependent-haskell-fork.md#evaluating-the-plugin-on-a-corpus)). Its
first version did not read a clause whose body starts on the next line, and
it had 248 holes. On these holes, the plugin got 227 fits on `85e78c2779`
(Wave 12, the plugin at `d8567764d`) and 229 on `945ea7a737` (the plugin at
`7a13cea51`). The two new fits are the clauses of entry 10, which Wave 16
fixes.

The plugin's changes for PLFH came from the misses of Part 1 and of the
chapters of Part 2 that GHC reported on `7fd0ca5ce2`. BigStep,
Substitution, and Part 3 were a held-out test until Wave 12: of the 248
holes, with the plugin at `48dc9fce3`, before the changes since then,
BigStep got 10 of 12, Substitution 11 of 23, and Part 3 10 of 14. Of the
291 holes, they now get 12 of 12, 22 of 30, and 11 of 14.

The 19 misses:

* Eight proofs of Substitution: `subId`, `renameSubst`, `subSub`,
  `extsSeqAt`, `extsRenSeqAt`, `commuteAt`, `substCommute`, and
  `substitution`. The `ULam` branch of `subId` needs a rewrite by
  `congSubst` from `substU (extsU ids) b` to `substU s2 b`, and only the
  proof of its hypothesis, `extsIds`, fixes `s2 := ids`. A rewrite gets the
  bindings of the other side only from the right side of the goal. The
  causes of the others are not yet known. `substitution` takes 50 s of CPU
  time.
* Four proofs of AnyWitnessIso: the book's proofs need the type argument
  `@p` (`membershipRoundTrip @p @d r`), and only a kind fixes `p`. Kinds do
  not translate.
* Splits three levels deep (`decEqTy (TArr a1 a2) b`, `subInvDist`), a cycle
  of more than two definitions (`subInvJoinR1` and `subInvJoinR2` through
  `subInv`), a `where` definition (`swapTyping`), and matches on the result
  of a lemma with an existential field (`toFromDoubleOne`,
  `uniqueNormalForm`).

An evaluation of dependent-base (`3431c94`) punches a hole into each clause
of each definition with a signature: 384 holes, in 20 modules. The modules
compile at -O0 (entry 12). On `945ea7a737`, with the plugin at `0ca087776`,
329 holes got a fit that GHC accepts, and 275 of these fits were the
library's own proof. No change to the plugin came from this corpus. Lambda
goals add four fits and change no other hole. Two are proofs: a split under
the lambda for `lengthMap f = _`, and `eqSizeRefl` for `eqNatRefl = _`, the
library's proof. Two are programs, and a program of the right type can be
the wrong function: `\x -> Zero` before the library's `size` for
`lengthNat = _`, and `\x -> x` for `oppositeFin (Succ n) = _`. Local
variables of dependent function types add six fits, each the library's own
proof, as `g x (f x)` for `composeDep g f x = _` and `Pair x (g x px)` for
`mapSigmaSecond g (Pair x px) = _`. Lambdas inside arguments add six fits,
each a proof of the library up to the names of its variables, as
`No (\x -> notQ (x p))` for `decImp (Yes p) (No notQ) = _`. They also change
two first fits: `decNot (Yes p) = _` gets `No (\x -> x p)`, the library's
proof, and `replicateVec (Succ n) x = _` gets `tabulateVec (Succ n) (\x' -> x)`.
Witnesses of dependent pairs add two fits, each the library's own proof:
`k (Pair x px)` for `currySigma k x px = _` and `g (Pair x (f x))` for
`composeSigma g f x = _`. The witness `x` is a variable of the scope, and
the type constructor `Sigma` of an argument of the local function is
relevant. The hole's type is a type variable, so GHC gives the plugin only
the local candidates (entry 13), and the plugin adds the global names.
Dependent function types in the search add one fit, the library's own
proof `MkIso from to toFrom fromTo` for `isoSym (MkIso to from fromTo
toFrom) = _`, whose fields have such types. That gave 348 fits. The changes
of the round of 2026-11-27 add 19 fits, and no hole loses its fit:

* Functions as the witnesses of a dependent parameter of a function type
  add eight isomorphism records, six of them the library's proof, as
  `MkIso swapEither swapEither swapEitherInvolutive swapEitherInvolutive`
  for `sumCommIso = _`.
* A witness that an equality fixes adds `Reveal (f x) Refl` for
  `inspect f x = _`, the library's proof.
* Sections of the equality add `No (\case {})` for `decElem _ [] = _` and
  the two clauses of `lookupAll` with an `Elem` argument, as `case ix of {}`.
* Polymorphic types inside types add the step cases of `mapAll` and
  `mapAny`, as `AllCons (f px) (mapAll f pxs)`.
* Splits on the decisions of the parts, with lambdas that split inside a
  negation, add `decOr`, `decAll`, `decAny`, and `decElem`, as
  `No (\x -> case x of { Left x1 -> notP x1; Right x1 -> notQ x1 })` for
  `decOr (No notP) (No notQ) = _`. Class constraints do not translate, so
  `decEq` is a component, and `decElem` has its induction hypothesis.
* Type applications of the variables of a section give
  `AllCons (f @x (Here Refl)) (tabulateAll xs (\x' -> f (There x')))` for
  `tabulateAll (x : xs) f = _`, the library's proof up to the name of a
  variable.

| signature | holes | fits | the library's proof |
| --- | --- | --- | --- |
| mentions `:~:` | 156 | 153 | 141 |
| mentions `foreach`, not `:~:` | 48 | 41 | 30 |
| other | 180 | 173 | 127 |

The 17 misses: witnesses that only the derivation of a later argument fixes
(`packListVec`, `mapSigma`, and both clauses of `splitAtAppendVec`),
isomorphisms whose functions have no equations or are compositions
(`isoRefl` with the `id` of base, `isoTrans`), heterogeneous equality
(`appendVecNilR`, `appendVecAssoc`), number literals as results
(`natToInt`, `natToInteger`, `finToInt`), pairs (both clauses of
`splitAllAppend`), `shuntAppend`, `zipVec` at the time limit, and `rewrite`
and `withEquality`, whose definition is `gcastWith`.

One hole reaches the limit of 120 s of CPU time, `zipVec (VCons x xs)
(VCons y ys) = _`. `decLE (Succ m) (Succ n) = _` comes close to it (93 s):
retained matches give it the induction hypothesis on both arguments, its
first search reaches the limit of 2000 states, and the splits on the
decisions of the parts add searches.

On Wave 17 (`66f71ab0eb`), with the latest PLFH (`c391b01` of
`TharkunAB/PLFH`, which imports dependent-base) and the latest
dependent-base (`c4bdeec`), the plugin at `b8e837a83` gets these numbers:

| corpus | holes | fits | own proof | not reported |
| --- | --- | --- | --- | --- |
| PLFH `c391b01` | 301 | 240 | 163 | 29 |
| dependent-base `c4bdeec` | 385 | 368 | 298 | 0 |
| PLFH `c391b01`, Wave 18 | 301 | 268 | 183 | 0 |
| dependent-base `c4bdeec`, Wave 18 | 385 | 369 | 298 | 0 |
| PLFH `33791c5`, `4f37fd3c37` | 301 | 273 | 189 | 0 |
| dependent-base `c6cc557`, `4f37fd3c37` | 385 | 369 | 298 | 0 |
| PLFH `33791c5`, `b1b9a0d10b` | 301 | 273 | 189 | 0 |
| PLFH `33791c5`, `1c3e15b3ed` | 301 | 282 | 190 | 0 |
| dependent-base `c6cc557`, `b1b9a0d10b` | 385 | 369 | 316 | 0 |
| dependent-base `c6cc557`, `1c3e15b3ed` | 385 | 376 | 322 | 0 |
| PLFH `0352c8e`, `6e289fe712` | 301 | 282 | 190 | 0 |
| dependent-base `c6cc557`, `6e289fe712` | 385 | 376 | 322 | 0 |
| PLFH `3a0f1ed`, `27c5c24a1c` | 301 | 286 | 192 | 0 |
| dependent-base `c6cc557`, `27c5c24a1c` | 385 | 376 | 322 | 0 |
| PLFH `6cb2baf`, `154d529ba1` | 301 | 288 | 192 | 0 |
| dependent-base `c6cc557`, `154d529ba1` | 385 | 373 | 320 | 2 |
| PLFH `fee9d0d`, `f818a0f112` | 301 | 288 | 192 | 0 |
| dependent-base `c6cc557`, `f818a0f112` | 385 | 374 | 321 | 1 |
| PLFH `40b2b7f`, `e2901780fa` | 301 | 288 | 192 | 0 |
| dependent-base `d0d9551`, `e2901780fa` | 414 | 402 | 339 | 0 |
| PLFH `fea9f0a`, `f5bca44629` | 301 | 288 | 192 | 0 |
| dependent-base `d0d9551`, `f5bca44629` | 414 | 402 | 339 | 0 |

GHC reports no hole for 29 holes of PLFH: `Substitution.hs` and
`Denotational.hs` of `c391b01` do not compile on `66f71ab0eb`, also without
the plugin, and BigStep, BigStepFunctional, Confluence, and Compositional
import them. One hole reaches the time limit (`substitution n l t`). PLFH
`c391b01` and the copy of `85e78c2779` have 222 holes in common. Of these,
the 25 holes in the four modules lose their fits, and one gains a fit
(`membershipRoundTrip r` for `witnessRoundTrip (MkAnyWitness r d) = _`).
The 79 new holes get 54 fits. Of the 384 holes that dependent-base
`c4bdeec` and `3431c94` have in common, one gains a fit: `zipVec (VCons x xs)
(VCons y ys) = _` ends within the time limit now and gets `snocVec (zipVec xs ys)
((,) x y)`, a program of the right type that is the wrong function.

On Wave 18 (`d97fedfd48`), with the plugin at `0456301c1` and the fix of
retained matches after it, both chapters of PLFH compile, and the 29 holes
get 28 fits; no hole loses its fit. dependent-base gains
`case splitAllAppend xs rest of { (r1, r2) -> (,) (AllCons px r1) r2 }` for
`splitAllAppend (_ : xs) (AllCons px rest) = _`. Its row counts
`decLE (Succ m) (Succ n) = _`, which takes 94 s of CPU time alone and
reached the limit in the run of all holes under a load average of 10.

On `4f37fd3c37`, which has the fixes of entries 14, 15, and 16 of
`pita-notes.md`, the plugin at `624d18185` and after gets 273 fits of PLFH
`33791c5`. The four `(UVar _)` clauses of Substitution get `Refl` (entry
14), and `toFromCan (X1 b) (CanOne o) = _` and the three clauses of
`toFromOne` get the book's proofs (entry 15). Four holes lose their fits:
`synthUnique (SVar p1) (SVar p2) = _`, `normalPar (NNeu nm) p = _`,
`selfAppEval (SelfAppVar lk1 sa) (EVar lk2 ev) = _`, and
`normalNoBetaSteps nm (BCons s _) = _`. Their fits call another definition
of the module, as `lookupAtUnique p1 p2`. At the hole, that definition is
not in scope, because another definition uses the definition of the hole
(entry 17). The dependent-base row counts the fit of `splitAllAppend []
pys = _`, `(,) AllNil pys`, which the evaluator dropped before `177550d01`
because the fit starts with a parenthesis. The row is a count of the run's
stored fits with the fixed filter. The rows before it come from the old
filter, and the Wave 18 row counts `decLE (Succ m) (Succ n) = _` in its
place.

On `b1b9a0d10b`, the plugin at `e2ed949fe` gets the numbers of its rows. The
compiler of the next rows was built at 12:10 from the source at `1c3e15b3ed`;
with it, the plugin at `ad78db845` gets these changes:

* A saturated tuple constructor is a tuple, as `(f x, g y)`, so 18 more
  fits of dependent-base are the original proof.
* A witness can be the application of a local function to a variable (Note
  [Witnesses]): `mapSigma f g (Pair x px) = _` gets `Pair (f x) (g x px)`.
* The plugin translates the heterogeneous equality (Note [Heterogeneous
  equality] in Data.CFTA.GHC.Dependent): `appendVecNilR (VCons _x xs) = _`
  and `appendVecAssoc (VCons _x xs) ys zs = _` get `case appendVecNilR xs
  of HRefl -> HRefl` and its analogue.
* A numeric goal with no other fit gets the literal 0: `natToInt Zero = _`,
  `natToInteger Zero = _`, and `finToInt FZ = _`.
* A match on a hypothesis writes Refl for it in the branch:
  `membershipRoundTrip (Here equality) = _` of PLFH gets `case equality of {
  Refl -> Refl }`.
* A proof irrelevance, as `canIrr :: foreach (c1 c2 :: Can b) -> c1 :~:
  c2`, is a component, and it rewrites a subterm toward the right side
  (Note [Rewrites from a variable]): `canBinEq c1 c2 Refl = _`, `canIrr
  (CanOne p1) c2 = _`, and the two step cases of `oneIrr` get their proofs.
* A type variable that only the result of a lemma has gets a type
  application (Note [Type arguments of a use]): `membershipRoundTrip (There
  r) = _` gets `case membershipRoundTrip @_ @d r of Refl -> Refl`.
* An as-pattern of a clause stands for its alias: the step cases of
  `foldrMonoidSeed` and `foldrMonoidAppend` get the induction hypothesis,
  as `case foldrMonoidSeed f z m xs w of Refl -> case assoc x (foldr f z xs)
  w of Refl -> Refl`.
* The fields of a split do not take the names of hypotheses: `decEqTy (TArr
  a1 a2) (TArr b1 b2) = _` gets its proof, with the fields `r1` and `r1'`.

Some causes in the lists of misses above were wrong. The AnyWitnessIso
proofs needed a type application of a variable that only the result of the
lemma has, not a kind. The Quantifiers proofs needed `canIrr` and `oneIrr`
as components, which the plugin dropped as combinators. The step cases of
`foldrMonoidSeed` and `foldrMonoidAppend` had an as-pattern, which did not
translate. `decEqTy (TArr a1 a2) (TArr b1 b2) = _` was not too deep: a field
hid a hypothesis of the same name.

On `6e289fe712`, with PLFH `0352c8e`, the plugin at `4e6f4def3` gets the
same fits as on `1c3e15b3ed`, hole by hole.

On `27c5c24a1c`, which has the fix of entry 17, the four holes of PLFH
`3a0f1ed` whose lemma was not in scope get their fits again, two of them
the book's proof: `synthUnique (SVar p1) (SVar p2) = _` gets
`lookupAtUnique p1 p2`, and `normalPar (NNeu nm) p = _` gets `neutralPar
nm p`. The definitions after a hole are now components too, so `snocVec
VNil y = _` of dependent-base gets `replicateVec (Succ Zero) y` before
`VCons y VNil`, its original proof: the index arguments of a use add
nothing to its cost.

On `154d529ba1` and `f818a0f112`, the plugin is at `da991c542`, which binds
a rule's variable from the proof of a parameter (`cbba8df11`). The holes
that GHC does not report have an error of `cabal exec` (Cabal-7158, "not
enough bytes") when two workers run it at the same time. Since `fd3565b8d`,
the evaluation runs such a hole again. On `e2901780fa`, the plugin at
`fd3565b8d` also reduces a family whose equation gives a type (`963d72fd8`,
Note [Equations of a type]), so `packListVec xs = _` and
`splitAtAppendVec Zero xs = _` get their original proofs. dependent-base
`d0d9551` has 29 more holes than `c6cc557`. Five of them are new misses:
`compareNatTrans (Succ a) (Succ b) (Succ c) ab bc = _`, whose proof is a
recursive call with the two hypotheses, and four audited axioms of
`Data.Type.Ord.Dependent.Axioms` (`cmpNatFlip`, `cmpNatTrans`,
`cmpSymbolFlip`, `cmpSymbolTrans`), whose proofs are `unsafeCoerce`.
On `f5bca44629`, with the plugin at `c339bb42e`, each hole of both corpora
gets the same fits as on `e2901780fa`.

The 19 misses of PLFH on `1c3e15b3ed`:

* Four holes whose lemma is not in scope at the hole (entry 17):
  `synthUnique`, `normalPar`, `normalNoBetaSteps`, and `selfAppEval`.
  `27c5c24a1c` fixes them.
* Ten proofs of Substitution, as `subId (ULam b) = _`. `substitution n l
  t = _` reaches the time limit.
* `anyRoundTrip r = _` (a match on the result of a lemma), `samePlus` (a
  proof by function extensionality), `toFromDoubleOne` and
  `uniqueNormalForm` (matches on the result of a lemma with an existential
  field), and `swapTyping` (a `where` definition).

The 9 misses of dependent-base on `1c3e15b3ed`:

* Three goals of a `some` type: `packListVec` and both clauses of
  `splitAtAppendVec`. The lambda of the `some` type is a family whose
  equation gives a type, as `Vec a n`, and the plugin translates no such
  equation, so the goal does not reduce.
* `isoRefl` (the `id` of base has no equations) and `isoTrans` (its
  functions are compositions).
* `rewrite` and `withEquality`, whose definition is `gcastWith`, `fin (type
  k)` (a type argument), and `shuntAppend`.

`decLE (Succ m) (Succ n) = _` ends within the time limit in this run.

Not yet done:

* The term form uses `sym`, `trans`, and `cong` without a check that they
  are in scope.
* GHC's own fits can include definitions that use the definition of the
  hole, which loop. The plugin leaves them. At a hole of a function type,
  GHC gives the definition of the hole itself (`appendLaw` for
  `appendLaw = _`). (On `85e78c2779`, GHC gave
  `plusZeroL m` for `plusZeroLoop m = _`; on `945ea7a737` it does not.)
* A split on a recursive call can be on a call that decides nothing, as
  `decEqNat m m`, inside a later alternative.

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
   transport, splits on evidence with refined indices, and the induction
   hypothesis on ordinary arguments. An index that only the type of a
   dependent argument fixes, as the `m` of the induction hypothesis of
   `congRename`, is done. Left: an index that only an ordinary argument
   fixes (`vappend (VCons x VNil) ys` at `Vec a ('Succ n)`), and the rule
   that a program uses each argument once.
5. Done. The GHC host: the plugin `Data.CFTA.GHC.Dependent`, which checks
   its candidates in GHC, with alternatives for the branches of a split,
   and lambdas at holes of a function type (see The GHC host).
6. Partly done. Decisions and negations: types with no value, calls of
   lemmas with such a result type, matches on `Refl`, variables of function
   types, splits on a recursive call and on the decisions of the parts
   (`case decP x of ...`), lambdas that split on their argument inside a
   negation, a recursive call through another definition (a cycle of two),
   function arguments with `foreach` parameters (`decIn decEq`), witnesses of
   a Sigma type that an equality fixes (`Pair (plus m n) Refl`), and
   parameters of a dependent function type. Left: witnesses that only a
   later argument's derivation fixes (`Pair (size xs) (fromListVec xs)`,
   `Pair (f x) (g x px)`), and longer cycles.

The checker of the example uses the same normal forms as the automaton, so
it tests only the bookkeeping of the automaton. The plugin's check
typechecks the first fits with GHC.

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
