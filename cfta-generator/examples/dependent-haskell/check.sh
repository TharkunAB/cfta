#!/usr/bin/env bash
# Compile the candidates of cfta-proof-search on the Dependent Haskell fork.
# Each module has candidates as the bodies of their definitions. A failure
# is a candidate that the fork rejects.
#
#   cfta-generator/examples/dependent-haskell/check.sh [GHC]
#
# GHC defaults to the fork's retained compiler. The modules of dependent-base
# come from its checkout.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
ghc=${1:-$HOME/Code/ghc/_build/current/source/_build/stage1/bin/ghc}
base=$HOME/Code/dependent-base/src
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
status=0
for module in PitaCandidates SplitPlusZero SplitPlusCommM SplitPlusCommN SplitLists SplitPlusAssoc PlfhInduction PlfhSplits EvidenceTargets EvidenceSplits ListChecks EnvChecks; do
    if "$ghc" -O0 -c --make -no-link -i"$here" -i"$base" \
        -outputdir "$out" -package ghc-experimental -package ghc-internal -XGHC2024 \
        "$here/$module.hs" > "$out/$module.log" 2>&1; then
        echo "ok   $module"
    else
        echo "FAIL $module"
        grep -A8 'error' "$out/$module.log" | head -20
        status=1
    fi
done
exit $status
