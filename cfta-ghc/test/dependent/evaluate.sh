#!/usr/bin/env bash
# Queue an evaluation of the PiTA plugin: evaluate.py punches a hole into
# each proof clause of the given modules and records the plugin's fits.
#
#   cfta-ghc/test/dependent/evaluate.sh [--after JOB_ID] OUT_DIR MODULE_PATH...
#
# The evaluation is one job of the shared pueue group ghc, from ghc-build-job
# (~/Code/heavy-management/bin, or the command PITA_JOB):
# a memory cap, CPUs 0-15, and a slice that stops while other groups of the
# queue have work. The script prints the job's id. Wait for the job with
# `env -u XDG_RUNTIME_DIR pueue wait ID`. The job writes OUT_DIR.log, the
# results in OUT_DIR/results.json, and the revisions of the compiler, of cfta,
# and of the corpus in OUT_DIR.rev. The PITA_* variables of evaluate.py pass
# to the job. Build the plugin first, and do not build it again until the job
# ends: the job uses the plugin of the build when it starts.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [ "${1:-}" = --run ]; then
    out=$2
    shift 2
    ghc_source=$HOME/Code/ghc/_build/current/source
    tree=${PITA_TREE:-${PITA_DOCS:-$HOME/Code/ghc/docs/dependent-haskell}/plfh/hs}
    cfta=${PITA_CFTA:-$(cd "$here/../../.." && pwd)}
    revision() { git -C "$1" rev-parse HEAD 2> /dev/null || echo "not a git tree"; }
    # The compiler's own record of its commit, when the source has no git metadata.
    compiler() {
        git -C "$ghc_source" rev-parse HEAD 2> /dev/null ||
            "$ghc_source/_build/stage1/bin/ghc" --info | sed -n 's/.*"Project Git commit id","\([0-9a-f]*\)".*/\1 (ghc --info)/p'
    }
    {
        echo "compiler $(compiler)"
        echo "cfta $(revision "$cfta")$(git -C "$cfta" diff --quiet HEAD -- 2> /dev/null || echo " with changes")"
        echo "corpus $tree $(revision "$tree")"
    } > "$out.rev"
    start=$(date +%s)
    status=0
    python3 -I "$here/evaluate.py" "$out" "$@" > "$out.log" 2>&1 || status=$?
    echo "compiler at the end $(compiler)" >> "$out.rev"
    echo "seconds $(($(date +%s) - start)) exit $status" >> "$out.rev"
    exit "$status"
fi
after=()
if [ "${1:-}" = --after ]; then
    after=(--after "$2")
    shift 2
fi
if [ $# -lt 2 ]; then
    echo "Usage: evaluate.sh [--after JOB_ID] OUT_DIR MODULE_PATH..." >&2
    exit 2
fi
out=$(realpath -m "$1")
shift
mkdir -p "$(dirname "$out")"
exec "${PITA_JOB:-$HOME/Code/heavy-management/bin/ghc-build-job}" "${after[@]}" \
    "pita-evaluate-$(basename "$out")" "$here/evaluate.sh" --run "$out" "$@"
