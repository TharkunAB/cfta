"""Punch a hole into each proof clause of the modules of a corpus and record the PiTA plugin's fits.

Usage: evaluate.sh OUT_DIR MODULE_PATH...   (paths relative to the corpus tree)

evaluate.sh queues the evaluation as one job of the shared pueue group ghc,
and the job runs this script. The script does not run outside such a job.

A proof is a top-level function whose signature mentions :~:. With
PITA_KIND=all, every top-level function with a signature counts, and each
result records whether the signature mentions :~: ("eq"), foreach
("foreach"), or neither ("other"). For each clause, the script writes a copy
of the module with the clause's body replaced by `_` and the plugin in an
OPTIONS_GHC pragma, compiles the copy, and records the fits that GHC prints
for that hole. GHC checks each fit, so a fit is a proof that GHC accepts.

The corpus is PLFH by default. PITA_TREE selects another tree, PITA_INCLUDE
its other source directories (separated by ":"), and PITA_MODE=O0 compiles at
-O0 in place of -fno-code (dependent-base needs it: entry 12 of the fork's
pita-notes.md).

PITA_JOBS workers (4 by default) compile the holes in parallel, inside the
memory cap, the CPUs, and the slice of the job. Each worker has its own copy
of the corpus and its own build directory, so that it compiles each
dependency once and no worker sees the hole of another.

A hole has a limit of 120 s of CPU time ("timeout"). The limit is of CPU time
and not of wall-clock time, because the job's slice stops while other groups
of the queue have work. A hole that does not end in 1800 s of wall-clock time
("stalled") gets up to two more runs after the others, alone. The script exits
with 1 when a hole is stalled after them or GHC does not report it. Each
result has its CPU time ("cpu"), so that two runs can compare the cost of the
search when the queue makes their wall-clock times differ.

With PITA_DEBUG=1, the plugin prints each hole's problem, and each result
keeps the plugin's lines and the problems ("debug"). PITA_NAMES (separated by ",") selects
the definitions to evaluate.
"""

import json
import multiprocessing
import os
import re
import resource
import shutil
import signal
import subprocess
import sys

HOME = os.path.expanduser("~")
# PITA_GHC, PITA_DOCS, PITA_CFTA, PITA_PROJECT, and PITA_STORE select another compiler and build.
GHC = os.environ.get("PITA_GHC", f"{HOME}/Code/ghc/_build/current/source/_build/stage1/bin/ghc")
DOCS = os.environ.get("PITA_DOCS", f"{HOME}/Code/ghc/docs/dependent-haskell")
PLFH = os.environ.get("PITA_TREE", f"{DOCS}/plfh/hs")
INCLUDE = [d for d in os.environ.get("PITA_INCLUDE", f"{DOCS}/hasklib:{DOCS}/examples/open-evaluation").split(":") if d]
MODE = (["-O0", "-c", "--make", "-no-link"] if os.environ.get("PITA_MODE") == "O0"
        else ["-fno-code", "-fwrite-interface", "-fomit-interface-pragmas", "-fno-write-if-simplified-core"])
KIND = os.environ.get("PITA_KIND", "eq")
CFTA = os.environ.get("PITA_CFTA", f"{HOME}/Code/cfta")
PROJECT = os.environ.get("PITA_PROJECT", "cabal.project.dependent-haskell")
STORE = [f"--store-dir={os.environ['PITA_STORE']}"] if "PITA_STORE" in os.environ else []
JOBS = int(os.environ.get("PITA_JOBS", "4"))
DEBUG = os.environ.get("PITA_DEBUG") == "1"
NAMES = [n for n in os.environ.get("PITA_NAMES", "").split(",") if n]
CPU_LIMIT = 120
WALL_LIMIT = 1800

# ghc-build-job sets CAPPED_LABEL in the environment of the job.
if "CAPPED_LABEL" not in os.environ:
    sys.exit("evaluate.py runs only in a job of the queue: use evaluate.sh")

out = sys.argv[1]
modules = sys.argv[2:]
tree = os.path.join(out, "hs")
if not os.path.exists(tree):
    shutil.copytree(PLFH, tree)

signature = re.compile(r"^([a-z][A-Za-z0-9_']*)\s*::")
# A name alone on its line, with the :: on the next line.
signature_name = re.compile(r"^([a-z][A-Za-z0-9_']*)\s*$")
clause = re.compile(r"^([a-z][A-Za-z0-9_']*)\b(.*?)\s=(?:\s(.*))?$")


def kind_of(text):
    """The kind of a signature: eq, foreach, or other."""
    return "eq" if ":~:" in text else "foreach" if "foreach" in text else "other"


def proofs(lines):
    """The functions to evaluate, with the kinds of their signatures."""
    names = {}
    i = 0
    while i < len(lines):
        m = signature.match(lines[i])
        if not m and i + 1 < len(lines) and lines[i + 1].lstrip().startswith("::"):
            m = signature_name.match(lines[i])
        if m:
            text = lines[i]
            j = i + 1
            while j < len(lines) and (lines[j].startswith(" ") or lines[j].startswith("\t")):
                text += lines[j]
                j += 1
            if KIND == "all" or ":~:" in text:
                names[m.group(1)] = kind_of(text)
            i = j
        else:
            i += 1
    return names


def clauses(lines, names):
    """The clauses of the proofs: (line index, end index, name, patterns, body)."""
    found = []
    for i, line in enumerate(lines):
        m = clause.match(line)
        if not m or m.group(1) not in names or "::" in line.split("=")[0]:
            continue
        j = i + 1
        while j < len(lines) and lines[j].strip() and (lines[j].startswith(" ") or lines[j].startswith("\t")):
            j += 1
        body = " ".join([m.group(3) or ""] + [l.strip() for l in lines[i + 1 : j]]).strip()
        found.append((i, j, m.group(1), m.group(2).strip(), body))
    return found


def pita_fits(fits):
    """The fits of the plugin: the fits with no type. Each fit is one entry with
    its continuation lines (see fits_of), so each of GHC's own fits has its
    type. The refinement fits come after their header."""
    out = []
    for f in fits:
        if "Valid refinement hole fits include" in f:
            break
        if "::" not in f:
            out.append(f)
    return out


def fits_of(messages, line_number):
    """The fits that GHC prints for the hole on a line of the copy: one entry
    for each fit, with its continuation lines joined."""
    blocks = re.split(r"\n(?=\S.*error: \[GHC-)", messages)
    for block in blocks:
        if f".hs:{line_number}:" not in block.split("\n")[0] or "Found hole" not in block:
            continue
        fits, indent = [], None
        for l in block.split("\n"):
            if "Valid hole fits include" in l and indent is None:
                indent = -1
                rest = l.split("Valid hole fits include", 1)[1].strip()
                if rest:
                    fits.append(rest)
                continue
            if indent is None:
                continue
            if re.match(r"^\s*\|", l) or re.match(r"^\s*[0-9]+ \|", l) or not l.strip():
                break
            depth = len(l) - len(l.lstrip())
            if "Valid refinement hole fits include" in l:
                fits.append(l.strip())
                break
            if indent == -1:
                indent = depth
            if depth > indent and fits:
                fits[-1] += " " + l.strip()
            else:
                fits.append(l.strip())
        return fits, True
    return [], False



def tasks_of(module):
    """The holes of a module: one for each clause of each definition to evaluate."""
    lines = [l for l in open(os.path.join(tree, module)).read().split("\n") if not l.startswith("{-# LINE")]
    names = proofs(lines)
    if NAMES:
        names = {name: kind for name, kind in names.items() if name in NAMES}
    return [(module, start, end, name, names[name], patterns, body) for start, end, name, patterns, body in clauses(lines, names)]


work = None


def start_worker(counter):
    """Give a worker its own copy of the corpus and its own build directory."""
    global work
    with counter.get_lock():
        counter.value += 1
        number = counter.value
    use_work(os.path.join(out, f"w{number}"))


def use_work(directory):
    """Use a worker directory, with a copy of the corpus in it."""
    global work
    work = directory
    if not os.path.exists(os.path.join(work, "hs")):
        shutil.copytree(tree, os.path.join(work, "hs"))


def run_hole(task):
    """Compile the module of a task with the hole in place of the clause's body."""
    module, start, end, name, kind, patterns, body = task
    path = os.path.join(work, "hs", module)
    original = open(path).read()
    # Without the LINE pragmas, GHC gives the locations of the copy.
    lines = [l for l in original.split("\n") if not l.startswith("{-# LINE")]
    copy = lines[:start] + [f"{name} {patterns} = _".replace("  ", " ")] + lines[end:]
    # The plugin pragma goes after the first LANGUAGE pragma.
    for k, l in enumerate(copy):
        if l.startswith("{-# LANGUAGE"):
            copy.insert(k + 1, "{-# OPTIONS_GHC -fplugin=Data.CFTA.GHC.Dependent #-}")
            hole_line = start + 2
            break
    open(path, "w").write("\n".join(copy))
    command = [
        "cabal", *STORE, "exec", "-v0", f"--project-file={PROJECT}", "--",
        GHC, *MODE, *(["-fplugin-opt=Data.CFTA.GHC.Dependent:debug"] if DEBUG else []), "-fdiagnostics-color=never", "-package", "cfta-ghc", "-package", "ghc-experimental",
        "-package", "ghc-internal", f"-i{os.path.join(work, 'hs')}", *[f"-i{d}" for d in INCLUDE],
        "-outputdir", os.path.join(work, "build"), path,
    ]
    # The CPU time of the children: the descendants that they wait for are in it.
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    # A session of its own, so that a stalled hole's GHC stops with cabal and
    # does not write to the worker's build directory later.
    run = subprocess.Popen(
        ["bash", "-c", f'ulimit -v 8000000 -t {CPU_LIMIT}; exec "$@"', "bash"] + command,
        cwd=CFTA, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
        env=dict(os.environ, LC_ALL="C.UTF-8"), start_new_session=True,
    )
    try:
        stdout, stderr = run.communicate(timeout=WALL_LIMIT)
        messages, status = stdout + stderr, "ran"
    except subprocess.TimeoutExpired:
        os.killpg(run.pid, signal.SIGKILL)
        run.communicate()
        messages, status = "", "stalled"
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    seconds = after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime
    if status == "ran" and seconds >= CPU_LIMIT - 1:
        status = "timeout"
    open(path, "w").write(original)
    fits, reported = fits_of(messages, hole_line)
    if status == "ran" and not reported:
        status = "no hole reported"
    normal = lambda t: re.sub(r"\s+", " ", t.strip())
    result = {
        "module": module, "name": name, "kind": kind, "patterns": patterns, "body": body,
        "status": status, "fits": fits, "pita": pita_fits(fits),
        "original": any(normal(f) == normal(body) for f in pita_fits(fits)),
        "cpu": round(seconds, 1),
    }
    if DEBUG:
        result["debug"] = [l for l in messages.split("\n") if l.startswith(("PiTA:", "Problem {"))]
    if status != "ran":
        result["messages"] = messages[-3000:]
    print(json.dumps({k: result[k] for k in ("module", "name", "patterns", "status")} | {"fits": fits[:2]}), flush=True)
    return result


if __name__ == "__main__":
    tasks = [task for module in modules for task in tasks_of(module)]
    # Contiguous chunks keep the holes of a module in few workers.
    chunk = max(1, len(tasks) // (JOBS * 4))
    with multiprocessing.Pool(JOBS, start_worker, (multiprocessing.Value("i", 0),)) as pool:
        results = pool.map(run_hole, tasks, chunksize=chunk)
    # A hole stalls when the queue stops the job's slice for a long time. Two
    # workers can also run `cabal exec` at the same time, and then cabal can read
    # a cache file before the other worker has written all of it (Cabal-7158,
    # "not enough bytes"). One worker runs these holes again, one at a time.
    again = lambda r: r["status"] == "stalled" or "[Cabal-7158]" in r.get("messages", "")
    use_work(os.path.join(out, "w1"))
    for _ in range(2):
        results = [run_hole(task) if again(result) else result for task, result in zip(tasks, results)]
    json.dump(results, open(os.path.join(out, "results.json"), "w"), indent=1)
    solved = sum(1 for r in results if r["pita"])
    statuses = {s: sum(r["status"] == s for r in results) for s in sorted({r["status"] for r in results})}
    print(f"{solved} of {len(results)} holes have a PiTA fit; {sum(r['original'] for r in results)} of them the original proof; statuses {statuses}; "
          f"{round(sum(r['cpu'] for r in results))} s of CPU time")
    sys.exit(1 if set(statuses) - {"ran", "timeout"} else 0)
