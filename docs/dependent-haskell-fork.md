# Building on the Dependent Haskell fork

The branch `dependent-haskell` of this repository targets the Dependent
Haskell fork of GHC (`~/Code/ghc`, branch `dependent-haskell`). This page
records how the packages build there. [Dependent tree
automata](dependent-tree-automata.md) is the design that the branch works
on. The compiler findings of this work are in `pita-notes.md` at the root
of the fork's checkout.

## The project file

`cabal.project.dependent-haskell` imports `cabal.project` and selects the
fork's retained compiler, `~/Code/ghc/_build/current`. Each wave of the fork
updates that compiler. It reports GHC 10.1 with base 4.23.

```sh
cabal update --project-file=cabal.project.dependent-haskell
cabal build all --project-file=cabal.project.dependent-haskell
```

The project file lifts the bounds on the boot packages and adds the
head.hackage overlay with `:merge`. `:override` hides the newer Hackage
versions of a package that head.hackage also has (for example
`th-abstraction-0.7`).

## Status on 2026-11-25

The library does not build on compiler `844f309834`. With three local
patches for the upstream changes, every dependency except `th-orphans`
builds.

| Package | Problem | Kind |
| --- | --- | --- |
| `hashable-1.5.1.0` | base 4.23 does not export `GHC.Num.BigNat`. The head.hackage overlay has a patch. | upstream GHC 10.1 |
| `data-default-class-0.2` | Every module imports `GHC.Essentials` from base, and this version does not depend on base. The project pins `<0.2`. | upstream GHC 10.1 |
| `strict-0.5.1`, `semialign-1.4`, `rest-rewrite-0.4.5` | A noncanonical `mappend` or `return` is an error since GHC `7a631ff22d`. No released version fixes this. Deleting the one definition in each package works. | upstream GHC 10.1 |
| `th-orphans-0.13.17` | The fork's Template Haskell wraps a quoted forall type in `ForallMatchT` (entry 1 of `pita-notes.md`). `store` needs `th-orphans`, `liquid-fixpoint` needs `store`, and `cfta` needs `liquid-fixpoint`. | fork |

The three local patches are not in this repository. Each deletes one
definition, and the class default takes its place. A file
`cabal.project.dependent-haskell.local` lists the patched packages as local
packages and adds `allow-newer: rest-rewrite:*, semialign:*, strict:*`,
because a tarball has no Hackage revisions.

| Package | File | Deleted line |
| --- | --- | --- |
| `rest-rewrite-0.4.5` | `src/Language/REST/Internal/ListT.hs:26` | `return x = ListT (return [x])` |
| `strict-0.5.1` | `src/Data/Strict/Tuple.hs:124` | ``(x1 :!: y1) `mappend` (x2 :!: y2) = ...`` |
| `semialign-1.4` | `src/Data/Zip.hs:38` | `mappend (Zippy x) (Zippy y) = ...` |

## Checking candidates on the fork

`cfta-generator/examples/dependent-haskell/` has the first candidates of
`cfta-proof-search` as the bodies of their definitions, and `check.sh`
compiles them with the fork's compiler and HaskLib from the fork's checkout.
Cabal does not build these modules. Run the script after a wave updates
`_build/current`:

```sh
cfta-generator/examples/dependent-haskell/check.sh
```
