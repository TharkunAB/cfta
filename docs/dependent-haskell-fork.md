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

## Status on 2026-11-30

With four local patches, on compiler `e2901780fa` (promoted on 2026-11-30),
every package builds (`cabal build all`), and the tests of `cfta-ghc` pass.
So they did on `154d529ba1`, `27c5c24a1c`, `6e289fe712`, `1c3e15b3ed`, `b1b9a0d10b`, `4f37fd3c37`,
`d97fedfd48` (Wave 18), and `66f71ab0eb` (Wave 17, after a first build
`e066eaa57e` of the same changes). On `f2f67bfff6`, between Wave 18 and
`4f37fd3c37`, GHC panicked at a hole in a definition that another
definition calls (entry 16 of `pita-notes.md`). A promotion can change only the compiler
library (`libHSghc-*.so` under `_build/stage1/lib`): the `ghc` executable
links it dynamically, so its bytes stay the same. Wave 17 names the extension `DependentTypes` (it was
`ExperimentalDependentTypes`). Since `6df04e1a00`, the extension does not
imply `NoListTuplePuns`. A module that writes lists in types turns on
`NoListTuplePuns`: then, in a type, `[a]` is a promoted list, the list type
is `List a` (from `GHC.Types`), and the empty list is `[]` without a tick.
Since `e2901780fa`, an importer reduces a call of `f` in a type only when
the defining module exports `f (..)`. The examples of `cfta-generator`
export and import their definitions with `(..)`, and the list examples take
`(++)` from `Prelude.Dependent` of dependent-base (entry 19 of
`pita-notes.md`).
A promotion of `_build/current` keeps the compiler's version and the
`-inplace` unit ids of its packages, so cabal does not see that the
interfaces of the boot packages changed. After a promotion, move the store
`~/.cabal/store/ghc-10.1.20261115.1-inplace` and the fork's directory under
`dist-newstyle/build/x86_64-linux/` aside, and build again. The parts of the GHC
API that differ between GHC 9.14 and GHC 10.1 are in
`Data.CFTA.GHC.Internal.Compat` of `cfta-ghc`, behind `MIN_VERSION_ghc`, so
that the packages also build with GHC 9.14. The tests of `cfta-ghc` need the
fork's library directory:

```sh
GHC_LIBDIR=$(~/Code/ghc/_build/current/source/_build/stage1/bin/ghc --print-libdir) \
    cabal test cfta-ghc --project-file=cabal.project.dependent-haskell
```

The tests turn on the test suites, and cabal can then choose another plan
for some dependencies (`network-3.2.13.0` or `network-3.2.16.0`). On
2026-11-27, after the tests and a build without them, GHC could not load the
plugin: a library of the build directory needed one version of `network`,
and its search path had the other (`cannot open shared object file`). A
build from an empty fork directory under `dist-newstyle/build/x86_64-linux/`
fixed it. Run the tests after an evaluation, or build again from an empty
directory before one.

The plugin `Data.CFTA.GHC.Dependent` of `cfta-ghc` (proof search for typed
holes, see [Dependent tree automata](dependent-tree-automata.md#the-ghc-host))
builds with the fork only.

| Package | Problem | Kind |
| --- | --- | --- |
| `hashable-1.5.1.0` | base 4.23 does not export `GHC.Num.BigNat`. The head.hackage overlay has a patch. | upstream GHC 10.1 |
| `data-default-class-0.2` | Every module imports `GHC.Essentials` from base, and this version does not depend on base. The project pins `<0.2`. | upstream GHC 10.1 |
| `strict-0.5.1`, `semialign-1.4`, `rest-rewrite-0.4.5` | A noncanonical `mappend` or `return` is an error since GHC `7a631ff22d`. No released version fixes this. Deleting the one definition in each package works. | upstream GHC 10.1 |
| `th-orphans-0.13.17` | The fork's Template Haskell wraps a quoted forall type in `ForallMatchT`, by design (entry 1 of `pita-notes.md`). A one-line peel in `deriveQuasiTrans` works. `store` needs `th-orphans`, `liquid-fixpoint` needs `store`, and `cfta` needs `liquid-fixpoint`. | fork |
| `specftacular` | base 4.23 adds `nubOrd` to `Data.List`; `Specftacular.hs` now names `ListUtils.nubOrd`. | upstream GHC 10.1, fixed here |

The four local patches are not in this repository. A file
`cabal.project.dependent-haskell.local` lists the patched packages as local
packages and adds `allow-newer: rest-rewrite:*, semialign:*, strict:*,
th-orphans:*`, because a tarball has no Hackage revisions. Three patches
delete one definition each, and the class default takes its place. The
fourth adds one equation.

| Package | File | Deleted line |
| --- | --- | --- |
| `rest-rewrite-0.4.5` | `src/Language/REST/Internal/ListT.hs:26` | `return x = ListT (return [x])` |
| `strict-0.5.1` | `src/Data/Strict/Tuple.hs:124` | ``(x1 :!: y1) `mappend` (x2 :!: y2) = ...`` |
| `semialign-1.4` | `src/Data/Zip.hs:38` | `mappend (Zippy x) (Zippy y) = ...` |

In `th-orphans-0.13.17`, `src/Language/Haskell/TH/Instances/Internal.hs`
gets `decomposeType (ForallMatchT _ ty) = decomposeType ty` before the case
of `ForallT`.

## Checking candidates on the fork

`cfta-ghc/test/dependent/check.sh` runs the plugin on the holes of
`PiTAHoles.hs` and `PiTANoRefl.hs`, compares the fits with a golden file,
and compiles each module with the first fits in place of the holes. The
modules import dependent-base from its checkout (`~/Code/dependent-base`),
or from the source directory `PITA_BASE`. Other work changes the checkout,
so use a copy at a fixed revision when the checkout does not compile:

```sh
git -C ~/Code/dependent-base archive d0d9551 | tar -x -C COPY
PITA_BASE=COPY/src cfta-ghc/test/dependent/check.sh
```

`cfta-generator/examples/dependent-haskell/` has the first candidates of
`cfta-proof-search` as the bodies of their definitions, and `check.sh`
compiles them with the fork's compiler and dependent-base from its checkout.
Cabal does not build these modules. Run the script after a wave updates
`_build/current`:

```sh
cfta-generator/examples/dependent-haskell/check.sh
```

## Evaluating the plugin on a corpus

`cfta-ghc/test/dependent/evaluate.sh` punches a hole into each clause of the
proofs of the given modules, compiles each copy with the plugin, and records
the plugin's fits. A proof is a definition whose signature mentions `:~:`.
The corpus is the PLFH copy of the fork's documentation by default, with
HaskLib. The results in [Dependent tree automata](dependent-tree-automata.md)
come from a copy of that documentation at `85e78c2779` (`PITA_DOCS`). Since
then, PLFH imports modules of dependent-base, and the default source
directories do not have them. `evaluate.py` gives the variables that select
another corpus, as dependent-base:

```sh
PITA_TREE=~/Code/dependent-base/src PITA_INCLUDE= PITA_MODE=O0 PITA_KIND=all \
    cfta-ghc/test/dependent/evaluate.sh OUT_DIR Data/Nat/Dependent/Properties.hs ...
```

The script queues the evaluation as one job of the shared pueue group `ghc`
(`ghc-build-job`), and prints the job's id. Four workers compile the holes
inside the job's memory cap and CPUs. The queue stops the job's slice while
other groups have work, so the time limit of a hole is 120 s of CPU time and
not of wall-clock time. `evaluate.py` does not run outside a job. The job
uses the plugin of the build when it starts: build the plugin before you
queue the job, and queue the next build with `--after` the job's id. Each
result has the CPU time of its hole (`cpu`), and the summary line has the
sum: the wall-clock time of a run depends on the other jobs of the queue.
The dependent-base results of the round of 2026-11-27 in [Dependent tree
automata](dependent-tree-automata.md) come from a copy of `3431c94`
(`PITA_TREE`). That revision does not compile on Wave 17, which has no list
puns, so the results on Wave 17 come from copies of the latest PLFH
(`~/Code/PLFH/hs`, with dependent-base as `PITA_INCLUDE` and `PITA_MODE=O0`)
and dependent-base.
