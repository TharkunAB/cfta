# Dependent tree automata

Status: research design, 2026-11-25. The core of index terms and normal forms
is in `Data.CFTA.Gen.Synthesis.Dependent`. The automaton is not implemented.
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
2. **The index universe.** A binder that matching does not determine, such
   as the middle term of `trans`, takes the index terms of its type from a
   bounded universe: the variables in scope, the subterms of the goal, and
   the sides of the lemma instances found so far.

### Equality goals

An equality state has the type `l :~: r`. Its transitions:

| Transition | Children | Condition |
| --- | --- | --- |
| `refl` | none | `l` and `r` have one normal form |
| a lemma instance `L σ` | the index states of `σ` | the instance concludes `l :~: r` |
| `sym` | `r :~: l` | |
| `trans` | `l :~: m`, `m :~: r` | `m` is in the index universe |
| `cong f i` | `li :~: ri` | `l` and `r` have the head `f` and differ only at argument `i` |
| the induction hypothesis | the index states of the smaller arguments | the `foreach` arguments decrease structurally |

The construction starts at the goal state and adds the states that the
transitions need, size by size. This is congruence closure with a proof for
each equality: the shortest term of the goal state is the shortest proof,
by tree size. Flatt et al. minimize DAG size instead. The cfta e-graph has
no explanations, so the automaton gives the proofs as its terms.

### What the automaton does not decide

The automaton over-approximates the fits:

- Matching is syntactic, on normal forms. A substitution that would make an
  equation fire after instantiation can be missed.
- The fork checks some arguments by their syntax. A board note reports that
  it rejects `Fst morePair` as a `foreach` argument and accepts a name for
  the same term.

So the goal state gives a stream of candidates, smallest first, and the host
checks each one, as mode (b) of `cfta-ghc` does. The stream leaves out a
leaf whose result type is a bare type variable. It keeps a call of the
definition that holds the hole only as an induction hypothesis: each
`foreach` argument in a decreasing position must be a variable that a
pattern of the clause binds inside the matching parameter, as the `m` of
`Succ m`.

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

The automaton gives derivations: lemma instances, directions, and
congruence positions. A separate step writes a derivation as a Haskell
expression that can replace the hole, with the names in the hole's scope.
The corpus has several forms for one derivation: `trans p q`,
`cong @(plus m) p`, `cong Succ p` (PLFH's visible `cong`), `congSucc p`,
`case p of Refl -> e`, and `rewrite p e`. The writer uses the forms whose
names are in scope, and GHC checks each candidate.

## Plan

Each step is one change that can be reviewed:

1. The core in `cfta-generator`, without GHC: index terms, normal forms with
   closed-family semantics and golden cases, telescopes, and an independent
   checker of derivations.
2. The automaton for equality goals, as an interned cfta automaton with the
   enumerator of cfta. Examples from the step cases of HaskLib and PLFH.
3. Goals of indexed types other than equality (`Vec a n`, `Fin n`).
4. The GHC host, after the fork's typed-hole fixes land.

A checker that uses the same normal forms as the automaton tests only the
bookkeeping of the automaton. The normal forms get their own golden cases,
and in step 4 the same cases run against GHC.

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
