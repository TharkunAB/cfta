#!/usr/bin/env bash
# The frontend plugin Data.CFTA.GHC.Relations reads the typing rules of the
# System F kernel of dependent-haskell-core (DHCore.Typing) and the equations
# of their functions from GHC. Kernel.hs gives them modes, and Bridge.hs runs
# the kernel on their derivations. With the empty signature: all of them up
# to MAX_SIZE, and every raw expression up to RAW_SIZE, to compare the number
# that the kernel accepts with the number of derivations. With the signature of the kernel's tests: all of them up to
# BASE_SIZE, SAMPLES uniform samples of SAMPLE_SIZE, and DRAWS derivations
# of at most size BOUND from the backtracking generator with FUEL. The
# kernel's checker must give each term the generated type, and its evaluator
# runs the term.
#
# Build cfta-generator and cfta-ghc with the fork first:
#
#   cabal build cfta-generator cfta-ghc --project-file=cabal.project.dependent-haskell
#   cfta-generator/examples/relations/bridge.sh MAX_SIZE RAW_SIZE BASE_SIZE SAMPLE_SIZE SAMPLES BOUND DRAWS FUEL
#
# PITA_STORE is the store directory of the build (default ~/.cabal/store),
# DHCORE the checkout of dependent-haskell-core, and DEPENDENT_BASE the source
# directory of dependent-base.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
ghc=${PITA_GHC:-$HOME/Code/ghc/_build/current/source/_build/stage1/bin/ghc}
version=$("$ghc" --numeric-version)
store=${PITA_STORE:-$HOME/.cabal/store}/ghc-$version-inplace/package.db
kernel=${DHCORE:-$HOME/Code/dependent-haskell-core}/src
base=${DEPENDENT_BASE:-$HOME/Code/dependent-base/src}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
packages=(-package-env - -package-db "$store" -package-db "$root/dist-newstyle/packagedb/ghc-$version"
    -package base -package ghc-experimental -package ghc-internal)
"$ghc" --frontend Data.CFTA.GHC.Relations "${packages[@]}" -package-id cfta-ghc-0.1.0.0-inplace \
    -i -i"$base" -i"$kernel" -O0 -v0 -w -outputdir "$out/rules" -ffrontend-opt HasType DHCore.Typing > "$out/kernel.rules"
# The package cfta-generator also has a sublibrary, so the flag names the unit.
"$ghc" "${packages[@]}" -package-id cfta-generator-0.1.0.0-inplace -package containers -package text -package QuickCheck \
    -i -i"$base" -i"$kernel" -i"$here" -O0 -v0 -outputdir "$out" --make "$here/Bridge.hs" -o "$out/bridge"
"$out/bridge" "$out/kernel.rules" "$@"
