#!/usr/bin/env bash
# Typecheck PiTAHoles.hs with the PiTA plugin on the Dependent Haskell fork,
# compare the holes and their fits with PiTAHoles.golden, and typecheck the
# module with the first fit of each hole in its place. Build the plugin
# first:
#
#   cabal build cfta-ghc --project-file=cabal.project.dependent-haskell
#   cfta-ghc/test/dependent/check.sh [--accept]
#
# The module typechecks only (-fno-code), and the plugin is in its
# OPTIONS_GHC pragma, so that HaskLib compiles without it (pita-notes.md,
# entry 6). With --accept, the script writes the golden file.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
ghc=$HOME/Code/ghc/_build/current/source/_build/stage1/bin/ghc
dh=$HOME/Code/ghc/docs/dependent-haskell
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
status=0
cd "$root"
LC_ALL=C.UTF-8 cabal exec -v0 --project-file=cabal.project.dependent-haskell -- \
    "$ghc" -fno-code -fwrite-interface -fdiagnostics-color=never -package cfta-ghc \
    -i"$here" -i"$dh/hasklib" -i"$dh/examples/open-evaluation" -outputdir "$out" \
    -package ghc-experimental -package ghc-internal -XGHC2024 \
    "$here/PiTAHoles.hs" > "$out/messages" 2>&1 || true
# The type of each hole and its fits, without GHC's other text.
awk '/Found hole:/ { sub(/^ *• */, ""); print; next }
     /Valid hole fits include/ { fits = 1; sub(/^.*Valid hole fits include */, ""); if ($0 != "") print "        " $0; next }
     fits && /^ *\|/ { fits = 0; print ""; next }
     fits { print }' "$out/messages" > "$out/fits"
# The module with the first fit of each hole in its place, in the order of
# the holes, without the plugin. GHC must accept it.
awk -v fits="$out/fits" 'BEGIN {
         while ((getline line < fits) > 0)
             if (line ~ /^Found hole:/) { want = 1 }
             else if (want && line ~ /^        /) { sub(/^ */, "", line); first[++n] = line; want = 0 }
             else if (want && line == "") { first[++n] = "_"; want = 0 }
     }
     /OPTIONS_GHC -fplugin/ { next }
     /^module PiTAHoles/ { print "module PiTAFilled where"; next }
     / = _$/ { sub(/ = _$/, " = " first[++k]) }
     { print }' "$here/PiTAHoles.hs" > "$out/PiTAFilled.hs"
if "$ghc" -fno-code -fdiagnostics-color=never -i"$dh/hasklib" -i"$dh/examples/open-evaluation" -outputdir "$out" \
    -package ghc-experimental -package ghc-internal -XGHC2024 "$out/PiTAFilled.hs" > "$out/filled" 2>&1; then
    echo "ok   the first fits typecheck"
else
    echo "FAIL the first fits do not typecheck"
    grep -A6 'error' "$out/filled" | head -30
    status=1
fi
if [ "${1:-}" = --accept ]; then
    cp "$out/fits" "$here/PiTAHoles.golden"
    echo "wrote $here/PiTAHoles.golden"
elif diff -u "$here/PiTAHoles.golden" "$out/fits"; then
    echo "ok   the fits are as in PiTAHoles.golden"
else
    echo "FAIL the fits differ from PiTAHoles.golden"
    status=1
fi
exit $status
