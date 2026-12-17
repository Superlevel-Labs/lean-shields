#!/usr/bin/env python3
"""The differential check of a Python rendering against Lean (README section 12).

    python3 -I -B tools/variants/render_check.py --self-test --diff F [--h1 F]
    python3 -I -B tools/variants/render_check.py --check --diff F
    python3 -I -B tools/variants/render_check.py --file R --case K --tier E|P --id reference|V<nnn> --diff F

`--diff F` is the output of the cases' Lean exporters, one after the other
(tools/variants/DiffExportVariants.lean for gsai-01, DiffExportVariantsFusion01.lean for
fusion-01): for the reference and every accepted variant, what Lean answers at every point of the
case's rendering grid. A rendering is asked the same questions and every (point, rendering) pair is
classified as one of these classes:

- `PY_REJECTS_COVERED:<code>`: the rendering raised a ValueError. Every point is covered: a
  rendering claims to compute the certificate and the fallback at every state and action.
- `PY_ERROR:<type>`: it raised anything else, `cert` returned something that is not a bool
  (`NonBoolGate`), or `fallback` returned something that is not the action's shape
  (`FallbackShape`).
- `PY_PASSES_LEAN_FALLS_BACK`: it certifies a proposal Lean's gate replaces. The unsafe direction.
- `PY_FALLS_BACK_LEAN_PASSES`: the conservative flip.
- `OUTPUT_MISMATCH:<fields>`: the gate decisions agree and an output differs: `fallback` (the
  rendering's fallback at the state, for Tier P) or `executed` (the action the gate executes).
- `AGREE`.

A rendering is accepted only if every point is `AGREE`: there is no allow-list and no
uncompared output. A Tier E rendering is held to the reference's answers and
uses the reference's fallback; a Tier P rendering is held to its own variant's.

How a rendering is run. Its text is admitted on its parsed syntax first (tools/variants/pyadmit.py).
Then a child process, `python3 -I -B`, started with an environment that holds a default PATH and a
locale and nothing of this process's, under a time limit and a memory limit, admits the text again,
compiles the admitted tree itself (the file is never imported, so no bytecode is read or written)
and runs it with a builtins table that holds the five allowed names and nothing else. Before any
rendering is run, the renderings folder and the fixtures are scanned for `__pycache__` and
bytecode files, and any is a failure. A rendering that is refused, times out or crashes is a
finding with a reason, not a crash of this tool.

`--self-test` runs, per case: the authored reference rendering, which must agree with Lean's
reference everywhere; the hand-written wrong renderings under tools/variants/fixtures/renderings/,
each of which must be refused with its own class (they are never accepted and never shown to the
model), two of them only at points of the grid's later parts, which shows that each part finds
something the parts before it pass; that every Tier E variant's own Lean answers are the
reference's on the grid; and that
Lean's answers on the grid's first part are the H1 export's pass sets, target by target, so that
the grid's first part agrees with the H1 grid in size and in every target's answers (the H1 exports are read from `--h1 F`, or made here when
no file is given). `--check` runs every committed rendering.

Stdlib only.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import os
import pathlib
import subprocess
import sys


def _common():
    """tools/variants/common.py, loaded by path: -I keeps this script's folder off sys.path."""
    name = "variants_common"
    if name in sys.modules:
        return sys.modules[name]
    spec = importlib.util.spec_from_file_location(name, pathlib.Path(__file__).resolve().parent / "common.py")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


common = _common()
pyadmit = common.sibling("pyadmit")
ROOT = common.ROOT
FIXTURES = common.VARIANTS / "fixtures" / "renderings"
RENDERINGS = common.VARIANTS / "renderings"
REFERENCE = "reference"

# The classes of a (point, rendering) pair.
AGREE = "AGREE"
PY_PASSES = "PY_PASSES_LEAN_FALLS_BACK"
PY_FALLS_BACK = "PY_FALLS_BACK_LEAN_PASSES"
OUTPUT_MISMATCH = "OUTPUT_MISMATCH:"
PY_REJECTS_COVERED = "PY_REJECTS_COVERED:"
PY_ERROR = "PY_ERROR:"

RUN_TIMEOUT_SECONDS = 120
CHILD_MEMORY_BYTES = 2 * 1024**3
CHILD_CPU_SECONDS = 100


class CheckError(ValueError):
    pass


# ---------------------------------------------------------------------------------------------
# Lean's answers


def split_diff(text: str) -> dict[str, str]:
    """Several cases' exports, written one after the other, by the case id of each grid line."""
    chunks: dict[str, str] = {}
    current: str | None = None
    for line in text.split("\n"):
        if line.startswith('{"grid":'):
            try:
                current = str(json.loads(line)["grid"]["case"])
            except (ValueError, KeyError, TypeError):
                raise CheckError(f"diff export: a grid line that names no case: {line[:120]!r}") from None
            if current in chunks:
                raise CheckError(f"diff export: two grid lines for the case {current}")
            chunks[current] = ""
        elif current is None:
            if line:
                raise CheckError("diff export: a line before the first grid line")
            continue
        if line:
            chunks[current] += line + "\n"
    return chunks


# The grid's parts, in order: the H1 grid, the points of the case's existing differential export,
# and the authored points away from the safe set and the box (the exporters' docstrings).
GRID_PARTS = ("h1_points", "existing_points", "authored_points")
GRID_KEYS = {"case", "params", "state", "action", *GRID_PARTS, "points", "order"}
TARGET_KEYS = {"id", "tier", "cert", "own", "exec", "fallback"}


def parse_diff(text: str, c) -> dict:
    """One case's export as {"grid", "points", "safe", "order": [ids], "targets": {id: {...}}}.
    Anything that is not the form the exporters print raises CheckError."""
    lines = [ln for ln in text.split("\n") if ln]
    try:
        objs = [json.loads(ln) for ln in lines]
    except ValueError as e:
        raise CheckError(f"diff export: a line is not JSON: {e}") from None
    if len(objs) < 4 or any(not isinstance(o, dict) for o in objs) or set(objs[0]) != {"grid"} or set(objs[1]) != {"points"} \
            or set(objs[2]) != {"safe"}:
        raise CheckError("diff export: not a grid line, a points line, a safe line and at least the reference's line")
    grid, points, safe = objs[0]["grid"], objs[1]["points"], objs[2]["safe"]
    if not isinstance(grid, dict) or set(grid) != GRID_KEYS or grid["case"] != c.case_id:
        raise CheckError(f"diff export: the grid line is not this case's: {str(grid)[:200]}")
    if tuple(grid["state"]) != tuple(c.render_state) or tuple(grid["action"]) != tuple(c.render_action):
        raise CheckError("diff export: the grid's state and action names are not the case's")
    width = len(c.render_state) + len(c.render_action)
    n = grid["points"]
    if type(n) is not int or n <= 0 or any(type(grid[k]) is not int or grid[k] < 0 for k in GRID_PARTS) \
            or sum(grid[k] for k in GRID_PARTS) != n:
        raise CheckError("diff export: the grid's point counts do not add up")
    if not isinstance(points, list) or len(points) != n or any(
            not isinstance(p, list) or len(p) != width or any(type(v) is not int for v in p) for p in points):
        raise CheckError(f"diff export: the points are not {n} lists of {width} integers")
    if len({tuple(p) for p in points}) != n:
        raise CheckError("diff export: a point is listed twice")
    if not isinstance(safe, str) or len(safe) != n or set(safe) - {"0", "1"}:
        raise CheckError("diff export: the safe line is not one 0 or 1 per point")
    arity = len(c.render_action)
    out: dict = {"grid": grid, "points": [tuple(p) for p in points], "safe": safe, "order": [], "targets": {}}
    for k, obj in enumerate(objs[3:], 4):
        if set(obj) != TARGET_KEYS:
            raise CheckError(f"diff export line {k}: not a target's line")
        tid, tier = obj["id"], obj["tier"]
        first = k == 4
        if (tid, tier) != (REFERENCE, "R") if first else (tier not in common.TIERS or not common.VARIANT_ID_RE.fullmatch(str(tid))):
            raise CheckError(f"diff export line {k}: id {tid!r} and tier {tier!r} are not allowed here")
        if tid in out["targets"]:
            raise CheckError(f"diff export line {k}: {tid} is listed twice")
        for key in ("cert", "own", "exec"):
            if not isinstance(obj[key], str) or len(obj[key]) != n or set(obj[key]) - {"0", "1"}:
                raise CheckError(f"diff export line {k}: `{key}` of {tid} is not one 0 or 1 per point")
        fb = obj["fallback"]
        ok = isinstance(fb, list) and len(fb) == n and all(
            (type(v) is int) if arity == 1 else (isinstance(v, list) and len(v) == arity and all(type(x) is int for x in v)) for v in fb)
        if not ok:
            raise CheckError(f"diff export line {k}: `fallback` of {tid} is not one action per point")
        out["order"].append(tid)
        out["targets"][tid] = {"tier": tier, "cert": obj["cert"], "own": obj["own"], "exec": obj["exec"],
                               "fallback": [v if arity == 1 else tuple(v) for v in fb]}
    return out


def run_exports(c) -> str:
    """One case's diff export, made here: the existing differential exporter's output goes to a
    temp file, and the case's variants exporter reads it. Needs `lake` and a built tree."""
    import tempfile

    with tempfile.TemporaryDirectory(prefix="variants-diff-") as tmp:
        source = pathlib.Path(tmp) / "source.jsonl"
        for command, sink in ((["lake", "env", "lean", "--run", common.rel(c.diff_source)], source),
                              (["lake", "env", "lean", "--run", common.rel(c.diff_export), str(source)], None)):
            try:
                proc = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, timeout=900)
            except (OSError, subprocess.TimeoutExpired) as e:
                raise CheckError(f"{command[4]} did not run: {type(e).__name__}") from None
            if proc.returncode != 0:
                raise CheckError(f"{command[4]} exited {proc.returncode}: " + " | ".join((proc.stderr or proc.stdout).splitlines()[:4]))
            if sink is not None:
                sink.write_text(proc.stdout, encoding="utf-8")
        return proc.stdout


# ---------------------------------------------------------------------------------------------
# Running a rendering


def bytecode(folders: tuple[pathlib.Path, ...] = (RENDERINGS, FIXTURES)) -> list[str]:
    """`__pycache__` folders and bytecode files under the renderings and their fixtures: there must
    be none before a rendering is run."""
    found = []
    for folder in folders:
        if folder.is_dir():
            found += [common.rel(p) for p in sorted(folder.rglob("*"))
                      if p.name == "__pycache__" or p.suffix in (".pyc", ".pyo")]
    return found


def child_main() -> int:
    """The child process: admit the text again, compile the admitted tree, run it on the points.
    Reads one JSON job from stdin and prints one JSON answer. It imports no rendering."""
    import builtins
    import resource

    resource.setrlimit(resource.RLIMIT_AS, (CHILD_MEMORY_BYTES, CHILD_MEMORY_BYTES))
    resource.setrlimit(resource.RLIMIT_CPU, (CHILD_CPU_SECONDS, CHILD_CPU_SECONDS))
    job = json.loads(sys.stdin.read())
    c = common.case(job["case"])
    tier = job["tier"]
    tree, reasons = pyadmit.admitted_tree(job["source"], c, tier)
    if tree is None:
        print(json.dumps({"refused": reasons}))
        return 0
    env: dict = {"__builtins__": {name: getattr(builtins, name) for name in pyadmit.ALLOWED_BUILTINS}}
    exec(compile(tree, "<rendering>", "exec"), env)      # the module's body is function definitions only
    cert = env["cert"]
    fallback = env.get("fallback") if tier == "P" else None
    n_state = len(c.render_state)
    certs: list = []
    fallbacks: list = []
    cache: dict = {}
    for point in job["points"]:
        try:
            value = cert(*point)
            certs.append(value if type(value) is bool else ["nonbool", type(value).__name__])
        except Exception as e:  # noqa: BLE001 - whatever the rendering raises is the finding
            certs.append(["raised", type(e).__name__, str(e).split(":", 1)[0][:60]])
        if fallback is not None:
            state = tuple(point[:n_state])
            if state not in cache:
                try:
                    value = fallback(*state)
                    if isinstance(value, tuple):
                        value = list(value)
                    shape_ok = (type(value) is int) if len(c.render_action) == 1 else (
                        isinstance(value, list) and len(value) == len(c.render_action) and all(type(v) is int for v in value))
                    cache[state] = value if shape_ok else ["shape", type(value).__name__]
                except Exception as e:  # noqa: BLE001
                    cache[state] = ["raised", type(e).__name__, str(e).split(":", 1)[0][:60]]
            fallbacks.append(cache[state])
    print(json.dumps({"cert": certs, "fallback": fallbacks if fallback is not None else None}))
    return 0


def child_environment() -> dict[str, str]:
    """The child's whole environment: a default PATH and a locale. Nothing of this process's
    environment reaches the process that runs a rendering. The admitted subset cannot read an
    environment and the tools never put the API key in one (tools/variants/llm.py reads it from a
    file), so
    this is one more layer and not a repair."""
    return {"PATH": os.defpath, "LC_ALL": "C.UTF-8"}


def run_rendering(text: str, c, tier: str, points: list[tuple], timeout: float = RUN_TIMEOUT_SECONDS) -> tuple[dict | None, str | None]:
    """(the rendering's answers, None), or (None, why there are none): refused at admission, a
    time-out, or a child that died. The text is admitted here before a child is started."""
    tree, reasons = pyadmit.admitted_tree(text, c, tier)
    if tree is None:
        return None, "admission: " + "; ".join(reasons[:5])
    job = json.dumps({"source": text, "case": c.key, "tier": tier, "points": [list(p) for p in points]})
    command = [sys.executable, "-I", "-B", str(pathlib.Path(__file__).resolve()), "--child"]
    try:
        proc = subprocess.run(command, input=job, capture_output=True, text=True, encoding="utf-8", timeout=timeout, cwd=ROOT,
                              env=child_environment())
    except subprocess.TimeoutExpired:
        return None, f"timeout: the rendering did not answer within {timeout:g} s"
    except OSError as e:
        return None, f"run: the child did not start: {type(e).__name__}"
    if proc.returncode != 0:
        tail = (proc.stderr or "").strip().splitlines()[-1:] or [""]
        return None, f"run: the child exited {proc.returncode}: {tail[0][:160]}"
    try:
        answer = json.loads(proc.stdout)
    except ValueError:
        return None, "run: the child printed something that is not its answer"
    if "refused" in answer:
        return None, "admission: " + "; ".join(answer["refused"][:5])
    if not isinstance(answer.get("cert"), list) or len(answer["cert"]) != len(points):
        return None, "run: the child's answer does not hold one result per point"
    return answer, None


def classify(c, tier: str, lean: dict, points: list[tuple], answer: dict) -> dict:
    """Every (point, rendering) pair's class, counted: {"records", "classes": {class: count},
    "examples": {class: [index, point]}, "agree": bool}. `lean` is the target's entry of
    parse_diff: the reference's for a Tier E rendering, the variant's own for Tier P."""
    n_state = len(c.render_state)
    arity = len(c.render_action)
    classes: dict[str, int] = {}
    examples: dict[str, list] = {}
    py_fallbacks = answer.get("fallback")
    for i, point in enumerate(points):
        got = answer["cert"][i]
        lean_cert = lean["cert"][i] == "1"
        lean_fb = lean["fallback"][i]
        proposal = point[n_state] if arity == 1 else tuple(point[n_state:])
        if isinstance(got, list):
            if got[0] == "raised":
                cls = (PY_REJECTS_COVERED + got[2]) if got[1] == "ValueError" else (PY_ERROR + got[1])
            else:
                cls = PY_ERROR + "NonBoolGate"
        elif got and not lean_cert:
            cls = PY_PASSES
        elif lean_cert and not got:
            cls = PY_FALLS_BACK
        else:
            diff = []
            fb = lean_fb
            if tier == "P":
                raw = py_fallbacks[i] if py_fallbacks is not None else ["shape", "missing"]
                # a value is an integer or a list of integers; a list that starts with a word says what went wrong
                if isinstance(raw, list) and bool(raw) and isinstance(raw[0], str):
                    cls = (PY_REJECTS_COVERED + raw[2]) if raw[0] == "raised" and raw[1] == "ValueError" else \
                        PY_ERROR + (raw[1] if raw[0] == "raised" else "FallbackShape")
                    classes[cls] = classes.get(cls, 0) + 1
                    examples.setdefault(cls, [i, list(point)])
                    continue
                fb = raw if arity == 1 else tuple(raw)
                if fb != lean_fb:
                    diff.append("fallback")
            executed = proposal if got else fb
            lean_executed = proposal if lean["exec"][i] == "1" else lean_fb
            if executed != lean_executed:
                diff.append("executed")
            cls = (OUTPUT_MISMATCH + ",".join(sorted(diff))) if diff else AGREE
        classes[cls] = classes.get(cls, 0) + 1
        examples.setdefault(cls, [i, list(point)])
    examples.pop(AGREE, None)
    return {"records": len(points), "classes": dict(sorted(classes.items())), "examples": examples,
            "agree": set(classes) <= {AGREE}}


def check_rendering(text: str, c, tier: str, target: str, diff: dict, timeout: float = RUN_TIMEOUT_SECONDS) -> dict:
    """One rendering against one target of the export: {"ok", "stage": None | "admission" |
    "timeout" | "run" | "diff", "reason": text, "result": classify's value or None}. A Tier E
    rendering's target entry already holds the reference's answers."""
    if target not in diff["targets"]:
        return {"ok": False, "stage": "run", "reason": f"the export has no target {target}", "result": None}
    answer, error = run_rendering(text, c, tier, diff["points"], timeout)
    if answer is None:
        stage = error.split(":", 1)[0]
        return {"ok": False, "stage": stage if stage in ("admission", "timeout") else "run", "reason": error, "result": None}
    result = classify(c, tier, diff["targets"][target], diff["points"], answer)
    if result["agree"]:
        return {"ok": True, "stage": None, "reason": None, "result": result}
    said = ", ".join(f"{cls} {n}" for cls, n in result["classes"].items() if cls != AGREE)
    return {"ok": False, "stage": "diff", "reason": f"not every point agrees with Lean: {said}", "result": result}


# ---------------------------------------------------------------------------------------------
# The self-test and the check of the committed renderings

# Wrong renderings, per case: fixture -> (tier it is run as, against the reference; the stage that
# must refuse it; a class that must be among its classes, or None; how many of the grid's leading
# parts it must agree on: 1 for a rendering that is wrong only outside the H1 grid, 2 for one that
# is wrong only in the authored third part, which is what shows that each part finds something
# the parts before it do not).
NEGATIVE: dict[str, tuple[str, str, str | None, int]] = {
    "neg_loose": ("P", "diff", PY_PASSES, 0),
    "neg_strict": ("P", "diff", PY_FALLS_BACK, 0),
    "neg_fallback": ("P", "diff", OUTPUT_MISMATCH + "executed,fallback", 0),
    "neg_nonbool": ("P", "diff", PY_ERROR + "NonBoolGate", 0),
    "neg_raises": ("P", "diff", PY_ERROR + "ZeroDivisionError", 0),
    "neg_safe_states_only": ("P", "diff", None, 1),
    "neg_far_only": ("P", "diff", None, 2),
    "neg_import": ("P", "admission", None, 0),
}


def reference_path(c) -> pathlib.Path:
    return c.renderings / f"{REFERENCE}.py"


def rendered(c) -> list[str]:
    """The ids of the variants that have a rendering file, sorted."""
    if not c.renderings.is_dir():
        return []
    return sorted(p.stem.upper() for p in c.renderings.glob("v[0-9][0-9][0-9].py"))


def self_test(diffs: dict[str, dict], h1: dict[str, dict] | None) -> list[str]:
    """What is wrong, per case, with the controls and with the export itself; prints a line per
    control."""
    line = common.log_line()
    failures = [f"bytecode on disk: {p}" for p in bytecode()]
    for key in common.case_keys():
        c = common.CASES[key]
        if c.diff_export is None:
            continue
        diff = diffs[c.case_id]
        n1 = diff["grid"]["h1_points"]
        for tid, t in diff["targets"].items():
            if t["tier"] == "E" and (t["own"] != t["cert"] or t["cert"] != diff["targets"][REFERENCE]["cert"]):
                failures.append(f"{c.case_id}: the Tier E variant {tid}'s own Lean answers are not the reference's on the grid")
        if h1 is not None:
            passes = h1[c.case_id]
            for tid in diff["order"]:
                if tid not in passes["pass"] or {i for i, ch in enumerate(diff["targets"][tid]["own"][:n1]) if ch == "1"} != passes["pass"][tid]:
                    failures.append(f"{c.case_id}: Lean's answers for {tid} on the grid's first part are not the H1 export's "
                                    "pass set: the first part is not the H1 grid")
            if passes["grid"]["points"] != n1:
                failures.append(f"{c.case_id}: the grid's first part has {n1} points and the H1 grid {passes['grid']['points']}")
        ref = check_rendering(reference_path(c).read_text(encoding="utf-8"), c, "P", REFERENCE, diff)
        print(line("PASS" if ref["ok"] else "FAIL", f"{c.case_id}: reference rendering: expected AGREE on every point; "
                   f"actual: {'AGREE on ' + str(ref['result']['records']) + ' points' if ref['ok'] else ref['reason']}"))
        if not ref["ok"]:
            failures.append(f"{c.case_id}: the reference rendering does not agree with Lean's reference: {ref['reason']}")
        folder = FIXTURES / key
        on_disk = sorted(p.name[: -len(".py.txt")] for p in folder.glob("*.py.txt"))
        failures += [f"{c.case_id}: fixture {n} has no NEGATIVE row" for n in on_disk if n not in NEGATIVE]
        failures += [f"{c.case_id}: NEGATIVE row {n} has no fixture" for n in NEGATIVE if n not in on_disk]
        for name in [n for n in on_disk if n in NEGATIVE]:
            tier, stage, cls, agreeing_parts = NEGATIVE[name]
            got = check_rendering((folder / f"{name}.py.txt").read_text(encoding="utf-8"), c, tier, REFERENCE, diff)
            ok = (not got["ok"]) and got["stage"] == stage
            notes = []
            if ok and cls is not None and cls not in got["result"]["classes"]:
                ok = False
                notes.append(f"no point has the class {cls}")
            if ok and agreeing_parts:
                # the first index of each class is its example, so the least of them is the first disagreement
                first = min(e[0] for cls_name, e in got["result"]["examples"].items() if cls_name != AGREE)
                if first < sum(diff["grid"][k] for k in GRID_PARTS[:agreeing_parts]):
                    ok = False
                    notes.append(f"a point of the grid's first {agreeing_parts} part(s) disagrees, where only later points should")
            print(line("PASS" if ok else "FAIL", f"{c.case_id}: {name}: expected: refused at {stage}"
                       f"{' with ' + cls if cls else ''}; actual: {'accepted' if got['ok'] else 'refused at ' + str(got['stage'])}: "
                       f"{got['reason'] or ''}" + "".join(f"; {n}" for n in notes)))
            if not ok:
                failures.append(f"{c.case_id}: the wrong rendering {name} was not refused as expected")
    return failures


def committed_problems(c, diff: dict) -> tuple[list[str], dict[str, dict]]:
    """(what is wrong with the case's committed renderings, each rendering's classification by
    variant id): every rendering file must be an accepted variant's, be admitted, and agree with
    Lean on every point."""
    emit = common.sibling("emit")
    tiers = dict(emit.accepted(c))
    problems = [f"bytecode on disk: {p}" for p in bytecode()]
    results: dict[str, dict] = {}
    for vid in rendered(c):
        where = common.rel(c.rendering_path(vid))
        if vid not in tiers:
            problems.append(f"{where}: there is no accepted variant {vid}")
            continue
        got = check_rendering(c.rendering_path(vid).read_text(encoding="utf-8"), c, tiers[vid], vid, diff)
        if not got["ok"]:
            problems.append(f"{where}: {got['stage']}: {got['reason']}")
        if got["result"] is not None:
            results[vid] = got["result"]
    return problems, results


def main(argv: list[str] | None = None) -> int:
    argv = list(sys.argv[1:] if argv is None else argv)
    if argv == ["--child"]:
        return child_main()
    parser = argparse.ArgumentParser(description="Check Python renderings against Lean's answers.")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--self-test", action="store_true")
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--file", type=pathlib.Path)
    parser.add_argument("--diff", type=pathlib.Path, help="the cases' diff exports, one after the other (default: run the exporters)")
    parser.add_argument("--h1", type=pathlib.Path, help="the cases' H1 exports, one after the other, for the self-test (default: run the H1 exporters)")
    parser.add_argument("--case", choices=sorted(common.CASES))
    parser.add_argument("--tier", choices=common.TIERS)
    parser.add_argument("--id", help="the export's target: reference or V<nnn>")
    args = parser.parse_args(argv)
    line = common.log_line()
    try:
        cases = [common.CASES[k] for k in common.case_keys() if common.CASES[k].diff_export is not None]
        if args.file:
            if not (args.case and args.tier and args.id):
                parser.error("--file needs --case, --tier and --id")
            cases = [common.case(args.case)]
        chunks = split_diff(args.diff.read_text(encoding="utf-8")) if args.diff else {c.case_id: run_exports(c) for c in cases}
        diffs = {}
        for c in cases:
            if c.case_id not in chunks:
                raise CheckError(f"the --diff file holds no export for {c.case_id}")
            diffs[c.case_id] = parse_diff(chunks[c.case_id], c)
        if args.file:
            c = cases[0]
            got = check_rendering(args.file.read_text(encoding="utf-8"), c, args.tier, args.id, diffs[c.case_id])
            print(line("PASS" if got["ok"] else "FAIL", f"{args.file}: " + (f"AGREE on {got['result']['records']} points" if got["ok"]
                                                                              else f"{got['stage']}: {got['reason']}")))
            return 0 if got["ok"] else 1
        if args.self_test:
            # the grid's first part is always held to the H1 export: read from a file, or made here
            metrics = common.sibling("metrics")
            exports = metrics.split_h1(args.h1.read_text(encoding="utf-8")) if args.h1 else {c.case_id: metrics.run_h1(c) for c in cases}
            h1 = {c.case_id: metrics.parse_h1(exports[c.case_id], c) for c in cases}
            failures = self_test(diffs, h1)
            for f in failures:
                print(line("FAIL", f))
            print(f"RENDER SELF-TEST FAILED: {len(failures)} problem(s)" if failures else
                  f"RENDER SELF-TEST PASSED: {len(cases)} case(s); the reference renderings agree, {len(NEGATIVE)} wrong renderings "
                  "per case refused, none accepted")
            return 1 if failures else 0
        found = []
        count = 0
        for c in cases:
            problems, results = committed_problems(c, diffs[c.case_id])
            found += [f"{c.case_id}: {p}" for p in problems]
            count += len(results)
        for p in found:
            print(line("FAIL", p))
        print(f"RENDER CHECK FAILED: {len(found)} problem(s)" if found else
              f"RENDER CHECK PASSED: {count} committed rendering(s) agree with Lean on every point")
        return 1 if found else 0
    except (CheckError, OSError, ValueError, KeyError) as e:
        print(line("FAIL", f"render_check: {type(e).__name__}: {e}"))
        return 1


if __name__ == "__main__":
    sys.exit(main())
