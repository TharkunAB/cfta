#!/usr/bin/env bash
# Spike: RelGen.hs enumerates the System F typing derivations of the kernel
# of dependent-haskell-core, and Bridge.hs runs the kernel on each term: its
# checker must give the generated type, and its evaluator runs the term. For
# each size up to RAW_SIZE, Bridge.hs also counts the raw expressions that
# the kernel accepts, and compares the count with the generated count.
#
# Build cfta-generator with the fork first:
#
#   cabal build cfta-generator --project-file=cabal.project.dependent-haskell
#   cfta-generator/examples/relations/bridge.sh MAX_SIZE RAW_SIZE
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
# The package cfta-generator also has a sublibrary, so the flag names the unit.
"$ghc" -package-env - -package-db "$store" -package-db "$root/dist-newstyle/packagedb/ghc-$version" \
    -package base -package ghc-experimental -package ghc-internal \
    -package-id cfta-generator-0.1.0.0-inplace -package containers -package text -package transformers \
    -i -i"$base" -i"$kernel" -i"$here" -O0 -v0 -outputdir "$out" --make "$here/Bridge.hs" -o "$out/bridge"
"$out/bridge" "$@"
