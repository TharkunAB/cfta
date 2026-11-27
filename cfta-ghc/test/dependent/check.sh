#!/usr/bin/env bash
# Typecheck the hole modules (PiTAHoles.hs, PiTANoRefl.hs) with the PiTA
# plugin on the Dependent Haskell fork. For each module, compare the holes
# and their fits with the module's golden file, and typecheck the module with
# the first fit of each hole in its place. Build the plugin first:
#
#   cabal build cfta-ghc --project-file=cabal.project.dependent-haskell
#   cfta-ghc/test/dependent/check.sh [--accept]
#
# The plugin is in the OPTIONS_GHC pragma of a module, so that the plugin runs
# on the module and not on dependent-base. The modules of dependent-base come
# from its checkout, or from the source directory PITA_BASE. They compile at
# -O0, because with -fno-code their interfaces lack checked equations
# (pita-notes.md, entry 12). With --accept, the script writes the golden files.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
ghc=$HOME/Code/ghc/_build/current/source/_build/stage1/bin/ghc
base=${PITA_BASE:-$HOME/Code/dependent-base/src}
defs=$root/cfta-generator/examples/dependent-haskell
paths=(-i"$here" -i"$defs" -i"$base")
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
status=0
cd "$root"
for module in PiTAHoles PiTANoRefl; do
    LC_ALL=C.UTF-8 cabal exec -v0 --project-file=cabal.project.dependent-haskell -- \
        "$ghc" -O0 -c --make -no-link -fdiagnostics-color=never -package cfta-ghc \
        "${paths[@]}" -outputdir "$out" -package ghc-experimental -package ghc-internal -XGHC2024 \
        "$here/$module.hs" > "$out/$module.messages" 2>&1 || true
    # The type of each hole and its valid fits, without GHC's other text.
    awk 'wrapped && /^ *(Where:|•)/ { wrapped = 0; print hole }
         wrapped { sub(/^ */, " "); hole = hole $0; next }
         /Found hole:/ { sub(/^ *• */, ""); hole = $0; if (hole ~ /: *$/) { sub(/ *$/, "", hole); wrapped = 1 } else print; next }
         /Valid hole fits include/ { fits = 1; sub(/^.*Valid hole fits include */, ""); if ($0 != "") print "        " $0; next }
         fits && /^ *\|/ || fits && /Valid refinement hole fits include/ { fits = 0; print ""; next }
         fits { print }' "$out/$module.messages" | sed "s|$here/||g" > "$out/$module.fits"
    # The module with the first fit of each hole in its place, in the order
    # of the holes, without the plugin. GHC must accept it.
    awk -v fits="$out/$module.fits" -v module="$module" 'BEGIN {
             while ((getline line < fits) > 0)
                 if (line ~ /^Found hole:/) { if (want) first[++n] = "_"; want = 1 }
                 else if (want && line ~ /^        /) { sub(/^ */, "", line); first[++n] = line; want = 0 }
                 else if (want && line == "") { first[++n] = "_"; want = 0 }
         }
         /OPTIONS_GHC -fplugin/ { next }
         $0 ~ "^module " module " " { print "module " module "Filled where"; next }
         / = _$/ { sub(/ = _$/, " = " first[++k]) }
         { print }' "$here/$module.hs" > "$out/${module}Filled.hs"
    if "$ghc" -O0 -c --make -no-link -fdiagnostics-color=never "${paths[@]}" -outputdir "$out" \
        -package ghc-experimental -package ghc-internal -XGHC2024 "$out/${module}Filled.hs" > "$out/$module.filled" 2>&1; then
        echo "ok   $module: the first fits typecheck"
    else
        echo "FAIL $module: the first fits do not typecheck"
        grep -A6 'error' "$out/$module.filled" | head -30
        status=1
    fi
    if [ "${1:-}" = --accept ]; then
        cp "$out/$module.fits" "$here/$module.golden"
        echo "wrote $here/$module.golden"
    elif diff -u "$here/$module.golden" "$out/$module.fits"; then
        echo "ok   $module: the fits are as in $module.golden"
    else
        echo "FAIL $module: the fits differ from $module.golden"
        status=1
    fi
done
exit $status
