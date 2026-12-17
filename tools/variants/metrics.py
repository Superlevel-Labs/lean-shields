#!/usr/bin/env python3
"""The variants pilot's numbers: computed from Lean's exports and the attempt log, written as JSON,
and checked against the committed copy.

    python3 -I -B tools/variants/metrics.py write [--terms F] [--h1 F]
    python3 -I -B tools/variants/metrics.py --check [--terms F] [--h1 F]
    python3 -I -B tools/variants/metrics.py required
    python3 -I -B tools/variants/metrics.py status
    python3 -I -B tools/variants/metrics.py modules [--case gsai01]
    python3 -I -B tools/variants/metrics.py calibrate --write | --check [--case gsai01] [--terms F]

`write` computes the numbers of README sections 7 and 8 and writes tools/variants/metrics.json
(schema formal-variants-metrics/1). Per case it reads four things: the term dump of the reference,
the calibration rewrites and the accepted variants (tools/variants/VariantTerms.lean), the H1
export (the case's own tool: tools/variants/H1Export.lean for gsai-01), the attempt log
(tools/variants/attempts.jsonl) and the receipts. `--terms F` and `--h1 F` read the two Lean
outputs from files instead of running Lean (CI passes the outputs it has just made): F holds
every case's output, one after the other, the term dump of all the `modules` lines in one run and
the H1 exports concatenated. The top-level `provenance` object says, for every cited
key, how it was produced: a count over the log, a wall-clock measurement from the log's times, a
Lean evaluation (the axioms, the pass sets), a Python computation on a Lean dump (H1, H2-Lean), or, for gsai-01's `monitors` alone, a count of
theorems in the built library. No distance, count over the log or time is a theorem.

`--check` recomputes the file and fails if the committed copy differs. It also fails on: a
variant module without a receipt or a receipt without a module; generated files that are stale; a
receipt that is malformed or whose hashes or values differ from the module, the term dump, the
log or a recomputation; stored obligation types that are not the contract's; an accepted variant
at or below the threshold against the reference or an earlier variant of its tier; a Tier P
variant with H1 of 0 against the reference or another Tier P variant; for a case with a pass-set
floor (fusion-01), a Tier P variant below it; a Tier E pass set that
differs from the reference's; a pass set with a proposal outside the admissible actions; an axiom
outside `propext` and `Quot.sound`; a log line that is not of the schema; attempt ids that are
not 0001, 0002, ... per case and tier (so a removed line is found); a log line with a reply
longer than the cap it was made under, or made under a cap other than the one the case's history
of caps gives for its place in the log (`Case.reply_caps`);
a log line whose calibration
or grid sha256 is not the committed file's; an accepted attempt without its receipt; and a
results block in FormalVariants/README.md that is not the rendering of metrics.json.

`required` prints PASS or FAIL for each clause of the design's Required items R2 and R3 and exits
1 on any FAIL. It then prints the same clauses for each stretch case (fusion-01, item S1) against
that case's own targets, as MET or NOT MET: a stretch clause that is not met is reported and does
not change the exit status. It is not run in CI: counts that fall short are a result, not a CI
failure. `status` prints the counts so far and the tokens used against each ceiling, from the log
alone.

`calibrate` fixes the H2-Lean threshold of a case before any variant is generated. It has
VariantTerms.lean print the normalized tree of the reference certificate and of each cosmetic
rewrite in the case's calibration module (FormalVariants/<Case>/Calibration.lean, each proved
equal to the reference), measures the distance of each rewrite to the reference
(tools/variants/measures.py: `h2`), and takes the largest as the threshold. `--write` writes
tools/variants/calibration/<case>.json; `--check` recomputes it and fails if the committed file
differs.

The rule the threshold serves: a variant is accepted only if its distance to the
reference and to every earlier accepted variant of its tier is strictly greater than the
threshold. `modules` prints the `MODULE NAME TIER` arguments for VariantTerms.lean, in a fixed
order: the reference, the calibration rewrites, then every accepted variant.

Needs `lake` on PATH and a built tree unless `--terms` and `--h1` are given. Stdlib only.
"""
from __future__ import annotations

import argparse
import dataclasses
import importlib.util
import json
import pathlib
import statistics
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
measures = common.sibling("measures")
emit = common.sibling("emit")
ROOT = common.ROOT
TERMS_TOOL = "tools/variants/VariantTerms.lean"
LEAN_TIMEOUT_SECONDS = 900

CALIBRATION_RULE = (
    "A variant is accepted only if its H2-Lean distance to the reference certificate and to every earlier "
    "accepted variant of its tier is strictly greater than the threshold. The threshold is the largest "
    "distance of a calibration rewrite to the reference.")
ALGORITHM = (
    "Zhang-Shasha ordered tree edit distance with unit cost for insert, delete and relabel, divided by the "
    "node count of the larger tree and rounded to 6 places (tools/variants/measures.py: h2).")
COMMUTATIVE_DEFINITION = (
    "H2-Lean after the two operands of each commutative Boolean operator (&&, ||, the conjunction and the "
    "disjunction) are put in one canonical order in both trees (tools/variants/measures.py: h2_commutative). "
    "Reported beside H2-Lean; it decides nothing, the acceptance pipeline does not compute it, and no prompt or "
    "repair message holds it.")
SIZE_BOUND_DEFINITION = (
    "What H2-Lean to the reference is at least for a tree of n nodes and a reference of N, whatever the tree "
    "holds: |N - n| / max(N, n), rounded as H2-Lean is (tools/variants/measures.py: size_bound). "
    "`above_threshold` says whether that bound alone is above the case's threshold. Reported; it decides nothing.")
FLOOR_DEFINITION = (
    "A Tier P variant meets the floor when its pass set on the case's H1 grid has at least the fraction "
    "(numerator, denominator) of the number of points the reference's has: denominator * size >= numerator * "
    "reference size (tools/variants/metrics.py: meets_floor). `applied_at_acceptance` says whether the case's "
    "acceptance pipeline has the stage `pass_floor`; where it is false the stage does not exist for the case, "
    "no attempt was judged by it, and the values are reported only.")
NORMALIZATION = (
    "The value of the certificate as tools/variants/VariantTerms.lean prints it: every constant outside "
    "Init, Std and Lean unfolded, beta-reduced, let values substituted, metadata dropped, projections of "
    "constructor applications reduced; binder names and universe levels not printed.")


class MetricsError(ValueError):
    pass


# ---------------------------------------------------------------------------------------------
# The term dump


def terms_items(c) -> list[tuple[str, str, str]]:
    """(module, name, tier) for VariantTerms.lean: the reference, the calibration rewrites, every
    accepted variant in acceptance order, then the monitor module of each variant whose receipt
    names one (tier M)."""
    items = [(c.base_module, c.reference_cert, "R")]
    items += [(c.calibration_module, f"{c.calibration_module}.{short}", "R") for short, _ in c.calibration_rewrites]
    items += [(c.module(vid), c.module(vid), tier) for vid, tier in emit.accepted(c)]
    items += [(c.monitor_module(vid), c.monitor_module(vid), "M") for vid, r in emit.receipts(c).items() if r.get("monitor")]
    return items


def run_terms(items: list[tuple[str, str, str]]) -> str:
    """VariantTerms.lean's output for `items`. A nonzero exit is not an error here: the tool
    prints an ERROR line for the item at fault, and parse_terms keeps it with that item."""
    command = ["lake", "env", "lean", "--run", TERMS_TOOL, *[part for item in items for part in item]]
    try:
        proc = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, timeout=LEAN_TIMEOUT_SECONDS)
    except (OSError, subprocess.TimeoutExpired) as e:
        raise MetricsError(f"{TERMS_TOOL} did not run: {type(e).__name__}") from None
    if proc.returncode not in (0, 1) or not proc.stdout.startswith("VARIANT "):
        tail = (proc.stderr or proc.stdout or "").splitlines()[-5:]
        raise MetricsError(f"{TERMS_TOOL} exited {proc.returncode}: " + " | ".join(tail))
    return proc.stdout


def parse_terms(text: str) -> dict[str, dict]:
    """The term dump by item name: {"tier", "types": {constant: term}, "values": {constant: term},
    "axioms": [...], "nodes": n or None, "tree": tree or None, "tree_json": the TREE line's text or
    None, "errors": [...]}. A line it does not know, a record out of order or a NODES line that
    disagrees with its tree raises."""
    out: dict[str, dict] = {}
    cur: dict | None = None
    lines = text.split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    for n, line in enumerate(lines, 1):
        kind, _, rest = line.partition(" ")

        def fail(msg: str) -> MetricsError:
            return MetricsError(f"term dump line {n}: {msg}: {line[:120]!r}")

        if kind == "VARIANT":
            name, _, tier = rest.partition(" ")
            if cur is not None or not name or tier not in ("E", "P", "R", "M") or name in out:
                raise fail("VARIANT out of order, malformed or repeated")
            cur = {"name": name, "tier": tier, "types": {}, "values": {}, "axioms": None, "nodes": None, "tree": None,
                   "tree_json": None, "errors": []}
            out[name] = cur
        elif cur is None:
            raise fail("a line outside a VARIANT record")
        elif kind in ("TYPE", "VALUE"):
            constant, sep, term = rest.partition(" ")
            table = cur["types" if kind == "TYPE" else "values"]
            if not sep or constant in table:
                raise fail(f"malformed or repeated {kind}")
            table[constant] = term
        elif kind == "AXIOMS":
            if cur["axioms"] is not None:
                raise fail("second AXIOMS")
            cur["axioms"] = [] if rest == "-" else rest.split(",")
        elif kind == "NODES":
            if cur["nodes"] is not None or not rest.isdigit():
                raise fail("malformed or repeated NODES")
            cur["nodes"] = int(rest)
        elif kind == "TREE":
            if cur["tree"] is not None or cur["nodes"] is None:
                raise fail("TREE out of order")
            try:
                cur["tree"] = measures.tree_from_json(json.loads(rest))
            except ValueError as e:
                raise fail(f"not a tree: {e}") from None
            cur["tree_json"] = rest
            if measures.tree_size(cur["tree"]) != cur["nodes"]:
                raise fail(f"NODES {cur['nodes']} is not the tree's {measures.tree_size(cur['tree'])} nodes")
        elif kind == "ERROR":
            cur["errors"].append(rest)
        elif line == "END":
            if cur["axioms"] is None or (cur["tree"] is None and not cur["errors"] and cur["tier"] != "M"):
                raise fail("END of an incomplete record")
            cur = None
        else:
            raise fail("unknown line")
    if cur is not None:
        raise MetricsError(f"term dump: the record of {cur['name']} has no END")
    return out


def term(terms: dict[str, dict], name: str) -> dict:
    """The record of `name`, which must be there with a tree and no error."""
    if name not in terms:
        raise MetricsError(f"the term dump has no record of {name}")
    r = terms[name]
    if r["errors"] or r["tree"] is None:
        raise MetricsError(f"the term dump has no tree for {name}: {'; '.join(r['errors']) or 'no TREE line'}")
    return r


# ---------------------------------------------------------------------------------------------
# The H1 export


def run_h1(c) -> str:
    """The output of the case's H1 export (`Case.h1_export`)."""
    command = ["lake", "env", "lean", "--run", common.rel(c.h1_export)]
    try:
        proc = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, timeout=LEAN_TIMEOUT_SECONDS)
    except (OSError, subprocess.TimeoutExpired) as e:
        raise MetricsError(f"{common.rel(c.h1_export)} did not run: {type(e).__name__}") from None
    if proc.returncode != 0:
        tail = (proc.stdout or proc.stderr or "").splitlines()[:5]
        raise MetricsError(f"{common.rel(c.h1_export)} exited {proc.returncode}: " + " | ".join(tail))
    return proc.stdout


GRID_KEYS = {"case", "world", "x", "u", "points", "order"}                              # two ranges (gsai-01)
AXES_GRID_KEYS = {"case", "params", "axes", "states", "points", "states_ok", "order"}   # listed axes (fusion-01)


def grid_axes(grid: object, c) -> list[tuple[str, list[int]]]:
    """A grid line's axes, the outermost first, each with its values in order. A grid is either
    two ranges, states `x` and proposals `u`, or a list of named axes with their values, of which
    the first `states` points' worth are the state's and the rest the action's. The second kind
    must say that Lean found every grid state safe (`states_ok`). Anything else raises."""
    if not isinstance(grid, dict) or set(grid) not in (GRID_KEYS, AXES_GRID_KEYS) or grid["case"] != c.case_id:
        raise MetricsError(f"H1 export: the grid line is not this case's: {grid!r}")
    if set(grid) == GRID_KEYS:
        try:
            (x0, x1), (u0, u1) = grid["x"], grid["u"]
            points = (x1 - x0 + 1) * (u1 - u0 + 1)
        except (TypeError, ValueError):
            raise MetricsError(f"H1 export: malformed grid ranges: {grid!r}") from None
        if type(grid["points"]) is not int or grid["points"] != points or points <= 0:
            raise MetricsError(f"H1 export: the grid says {grid['points']!r} points; its ranges give {points}")
        if [name for name, _, _ in c.action_box] != ["u"]:
            raise MetricsError(f"H1 export: a grid of states x and proposals u, but the case's actions are {c.action_box!r}")
        return [("x", list(range(x0, x1 + 1))), ("u", list(range(u0, u1 + 1)))]
    axes = grid["axes"]
    ok = (isinstance(axes, list) and bool(axes)
          and all(isinstance(a, list) and len(a) == 2 and isinstance(a[0], str) and isinstance(a[1], list) and bool(a[1])
                  and all(type(v) is int for v in a[1]) and len(set(a[1])) == len(a[1]) for a in axes)
          and len({a[0] for a in axes}) == len(axes))
    if not ok:
        raise MetricsError(f"H1 export: malformed grid axes: {str(grid)[:200]}")
    absent = [name for name, _, _ in c.action_box if name not in {a[0] for a in axes}]
    if absent:
        raise MetricsError(f"H1 export: the grid has no axis for the action's {', '.join(absent)}")
    points = 1
    for _, values in axes:
        points *= len(values)
    if type(grid["points"]) is not int or grid["points"] != points:
        raise MetricsError(f"H1 export: the grid says {grid['points']!r} points; its axes give {points}")
    action = 1
    for name, values in axes:
        if name in {n for n, _, _ in c.action_box}:
            action *= len(values)
    if type(grid["states"]) is not int or grid["states"] * action != points:
        raise MetricsError(f"H1 export: the grid says {grid['states']!r} states; its axes give {points // action}")
    if grid["states_ok"] is not True:
        raise MetricsError("H1 export: the grid does not say that every grid state is safe")
    return [(name, list(values)) for name, values in axes]


def parse_h1(text: str, c) -> dict:
    """The H1 export as {"grid": {...}, "order": [ids], "tier": {id: tier}, "pass": {id: set of
    point indexes}}. The first line is the grid, the second the reference; every pass string has
    one 0 or 1 per grid point. Anything else raises. `grid_axes` reads the grid's axes."""
    lines = text.split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    try:
        objs = [json.loads(line) for line in lines]
    except ValueError as e:
        raise MetricsError(f"H1 export: a line is not JSON: {e}") from None
    if len(objs) < 2 or not isinstance(objs[0], dict) or set(objs[0]) != {"grid"}:
        raise MetricsError("H1 export: the first line is not the grid, or there is no reference line")
    grid = objs[0]["grid"]
    grid_axes(grid, c)     # raises on a grid that is not this case's or is malformed
    points = grid["points"]
    out: dict = {"grid": grid, "order": [], "tier": {}, "pass": {}}
    for n, obj in enumerate(objs[1:], 2):
        if not isinstance(obj, dict) or set(obj) != {"id", "tier", "pass"}:
            raise MetricsError(f"H1 export line {n}: not a pass-set line")
        vid, tier, bits = obj["id"], obj["tier"], obj["pass"]
        first = n == 2
        if (vid, tier) != ("reference", "R") if first else (tier not in common.TIERS or not common.VARIANT_ID_RE.fullmatch(str(vid))):
            raise MetricsError(f"H1 export line {n}: id {vid!r} and tier {tier!r} are not allowed here")
        if vid in out["pass"]:
            raise MetricsError(f"H1 export line {n}: {vid} is listed twice")
        if not isinstance(bits, str) or len(bits) != points or set(bits) - {"0", "1"}:
            raise MetricsError(f"H1 export line {n}: the pass string of {vid} is not {points} characters of 0 and 1")
        out["order"].append(vid)
        out["tier"][vid] = tier
        out["pass"][vid] = {i for i, ch in enumerate(bits) if ch == "1"}
    return out


def point_of(axes: list[tuple[str, list[int]]], index: int) -> dict[str, int]:
    """The grid point with this index, by axis name: the axes are the index's digits, the first
    axis the most significant."""
    point: dict[str, int] = {}
    for name, values in reversed(axes):
        index, k = divmod(index, len(values))
        point[name] = values[k]
    return point


def outside_the_box(c, h1: dict, passed: set[int]) -> list[tuple[int, ...]]:
    """The actions of a pass set that lie outside the case's admissible actions, each as its
    values on the action axes (`Case.action_box`), sorted."""
    box = c.action_box
    axes = grid_axes(h1["grid"], c)
    found = set()
    for i in passed:
        point = point_of(axes, i)
        if any(not lo <= point[name] <= hi for name, lo, hi in box):
            found.add(tuple(point[name] for name, _, _ in box))
    return sorted(found)


def proposal_of(grid: dict, index: int) -> int:
    """The proposal `u` of the grid point with this index (states outer, proposals inner)."""
    u0, u1 = grid["u"]
    return u0 + index % (u1 - u0 + 1)


def state_of(grid: dict, index: int) -> int:
    """The state `x` of the grid point with this index."""
    u0, u1 = grid["u"]
    return grid["x"][0] + index // (u1 - u0 + 1)


def meets_floor(floor: tuple[int, int], size: int, reference_size: int) -> bool:
    """The pass-set floor: does a pass set of `size` points have at least the fraction `floor`,
    (numerator, denominator), of the reference's `reference_size`? In whole numbers, so that a
    count exactly on the floor meets it: for a half, twice the size is at least the reference's."""
    numerator, denominator = floor
    return denominator * size >= numerator * reference_size


def fixed_hashes(c) -> dict[str, str]:
    """The sha256 of the two things fixed before the case's first attempt: its calibration file
    (the rewrites' distances and the threshold) and its H1 export (the grid). Every line of the
    attempt log carries both."""
    return {"calibration_sha256": common.sha256_file(c.calibration), "grid_sha256": common.sha256_file(c.h1_export)}


# ---------------------------------------------------------------------------------------------
# Calibration


def calibration(c, terms: dict[str, dict]) -> dict:
    """The calibration object of a case, from a term dump that holds the reference and every
    rewrite."""
    if not c.calibration_rewrites:
        raise MetricsError(f"{c.key} has no calibration rewrite")
    reference = term(terms, c.reference_cert)
    rewrites = []
    for short, description in c.calibration_rewrites:
        r = term(terms, f"{c.calibration_module}.{short}")
        rewrites.append({"id": short, "description": description, "nodes": r["nodes"],
                         "distance": measures.h2(r["tree"], reference["tree"])})
    return {
        "case": c.case_id,
        "rule": CALIBRATION_RULE,
        "algorithm": ALGORITHM,
        "normalization": NORMALIZATION,
        "reference_nodes": reference["nodes"],
        "rewrites": rewrites,
        "threshold": max(r["distance"] for r in rewrites),
    }


def dump_json(obj: object) -> str:
    return json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + "\n"


def warm_distances(c, terms: dict[str, dict], variants: dict[str, str] | None = None) -> None:
    """Have every tree distance the case's numbers need worked out ahead, several at a time
    (measures.ted_many): each calibration rewrite to the reference, and, for the accepted variants
    given as {id: tier}, each to the reference and each pair within a tier, as the trees stand and
    with operand order made canonical. It changes no value and decides nothing: a tree that is
    missing or broken is left for the code that needs it to report."""
    try:
        reference = term(terms, c.reference_cert)["tree"]
        rewrites = [term(terms, f"{c.calibration_module}.{short}")["tree"] for short, _ in c.calibration_rewrites]
        by_tier: dict[str, list] = {tier: [] for tier in common.TIERS}
        for vid, tier in (variants or {}).items():
            if tier in by_tier:
                by_tier[tier].append(term(terms, c.module(vid))["tree"])
    except (MetricsError, KeyError):
        return
    canonical = measures.canonical_commutative
    pairs = [(t, reference) for t in rewrites]
    c_reference = canonical(reference)
    pairs += [(canonical(t), c_reference) for t in rewrites]
    for trees in by_tier.values():
        c_trees = [canonical(t) for t in trees]
        pairs += [(t, reference) for t in trees] + [(t, c_reference) for t in c_trees]
        pairs += [(a, b) for i, a in enumerate(trees) for b in trees[i + 1:]]
        pairs += [(a, b) for i, a in enumerate(c_trees) for b in c_trees[i + 1:]]
    measures.ted_many(pairs)


def load_calibration(c) -> dict:
    """The committed calibration of a case."""
    try:
        return json.loads(c.calibration.read_text(encoding="utf-8"))
    except (OSError, ValueError) as e:
        raise MetricsError(f"{common.rel(c.calibration)}: {type(e).__name__}: {e}") from None


def cmd_calibrate(args: argparse.Namespace) -> int:
    line = common.log_line()
    failed = 0
    for key in [args.case] if args.case else common.case_keys():
        c = common.case(key)
        text = args.terms.read_text(encoding="utf-8") if args.terms else run_terms(terms_items(c))
        terms = parse_terms(text)
        warm_distances(c, terms)
        new = dump_json(calibration(c, terms))
        if args.write:
            c.calibration.parent.mkdir(parents=True, exist_ok=True)
            c.calibration.write_text(new, encoding="utf-8")
        elif not c.calibration.is_file() or c.calibration.read_text(encoding="utf-8") != new:
            failed += 1
            print(line("FAIL", f"{common.rel(c.calibration)} is not what the term dump gives; "
                               "it is fixed before the first attempt and is not regenerated to fit"))
            continue
        cal = json.loads(new)
        print(f"CALIBRATION {c.case_id}: threshold {cal['threshold']:.6f} over {len(cal['rewrites'])} rewrites "
              f"(reference {cal['reference_nodes']} nodes); sha256 {common.sha256_text(new)}")
        for r in cal["rewrites"]:
            print(f"  {r['id']}  distance {r['distance']:.6f}  nodes {r['nodes']}  {r['description']}")
    return 1 if failed else 0


# ---------------------------------------------------------------------------------------------
# metrics.json

METRICS_SCHEMA = "formal-variants-metrics/1"
RECEIPT_SCHEMA = "formal-variants-receipt/1"
ALLOWED_AXIOMS = ("propext", "Quot.sound")
README = common.LIBRARY / "README.md"
RESULTS_BEGIN = "<!-- results: generated by tools/variants/metrics.py readme --write; do not edit -->"
RESULTS_END = "<!-- end of results -->"
TIER_KEYS = {"E": "tier_e", "P": "tier_p"}


@dataclasses.dataclass
class Inputs:
    """Everything one case's numbers are computed from."""
    terms: dict[str, dict]            # parse_terms of the term dump
    h1: dict                          # parse_h1 of the H1 export
    log: list[dict]                   # the case's lines of the attempt log, in order
    receipts: dict[str, dict]         # variant id -> receipt, in acceptance order
    sources: dict[str, str]           # variant id -> sha256 of its module file
    calibration: dict                 # the committed calibration object
    hashes: dict[str, str]            # fixed_hashes: calibration_sha256, grid_sha256
    emit_problems: list[str] = dataclasses.field(default_factory=list)
    monitor_runs: dict[str, dict] = dataclasses.field(default_factory=dict)   # the committed monitor export, by id
    # Python renderings (stretch item 2)
    render_log: list[dict] = dataclasses.field(default_factory=list)          # the case's lines of the rendering log
    render_receipts: dict[str, dict] = dataclasses.field(default_factory=dict)   # variant id -> rendering receipt
    renderings: dict[str, str] = dataclasses.field(default_factory=dict)      # variant id -> the rendering's text
    reference_rendering: str | None = None                                    # the authored reference rendering's text
    diff: dict | None = None          # render_check.parse_diff of the case's diff export; None when no rendering needs it
    # The mutants of the renderings and H3 (stretch item 3): the case's part of tools/variants/h3.json
    # with the file's definition, or None; and what is wrong with the file as a whole.
    h3: dict | None = None
    h3_problems: list[str] = dataclasses.field(default_factory=list)


def gather(c, terms_text: str | None = None, h1_text: str | None = None, diff_text: str | None = None) -> Inputs:
    """Read a case's inputs, running the Lean exports unless their output is given. The diff
    export (what Lean answers on the rendering grid) is read when given, and made here only when
    the case has a rendering to check."""
    receipts = {}
    for vid in common.receipt_files(c):
        try:
            receipts[vid] = json.loads((c.receipts / f"{vid}.json").read_text(encoding="utf-8"))
        except ValueError as e:
            raise MetricsError(f"{common.rel(c.receipts / (vid + '.json'))}: not JSON: {e}") from None
    inputs = Inputs(
        terms=parse_terms(terms_text if terms_text is not None else run_terms(terms_items(c))),
        h1=parse_h1(h1_text if h1_text is not None else run_h1(c), c),
        log=[e for e in common.read_jsonl(common.ATTEMPTS) if e.get("case") == c.case_id],
        receipts=receipts,
        sources={vid: common.sha256_file(c.path(vid)) for vid in common.variant_files(c)},
        calibration=load_calibration(c),
        hashes=fixed_hashes(c),
        emit_problems=emit.problems(c),
        monitor_runs=emit.monitor_entries(c, reference=True),
    )
    if c.diff_export is not None:
        render_check = common.sibling("render_check")
        inputs.render_log = [e for e in common.read_jsonl(common.RENDER_ATTEMPTS) if e.get("case") == c.case_id]
        for vid in common.render_receipt_files(c):
            try:
                inputs.render_receipts[vid] = json.loads((c.render_receipts / f"{vid}.json").read_text(encoding="utf-8"))
            except ValueError as e:
                raise MetricsError(f"{common.rel(c.render_receipts / (vid + '.json'))}: not JSON: {e}") from None
        inputs.renderings = {vid: c.rendering_path(vid).read_text(encoding="utf-8") for vid in common.rendering_files(c)}
        reference = render_check.reference_path(c)
        inputs.reference_rendering = reference.read_text(encoding="utf-8") if reference.is_file() else None
        try:
            if diff_text is not None:
                inputs.diff = render_check.parse_diff(diff_text, c)
            elif inputs.renderings or inputs.render_receipts:
                inputs.diff = render_check.parse_diff(render_check.run_exports(c), c)
        except render_check.CheckError as e:
            raise MetricsError(str(e)) from None
        inputs.h3, inputs.h3_problems = read_h3(c, bool(inputs.renderings))
    # the tree distances these inputs call for, worked out ahead and several at a time; no value changes
    warm_distances(c, inputs.terms, {vid: r.get("tier") for vid, r in receipts.items() if isinstance(r, dict)})
    return inputs


def read_h3(c, has_renderings: bool) -> tuple[dict | None, list[str]]:
    """(the case's part of tools/variants/h3.json with the file's definition, what is wrong with the
    file). The file is written and recomputed by tools/variants/mutate.py; here it is only read."""
    where = common.rel(common.H3_FILE)
    if not common.H3_FILE.is_file():
        return None, ([f"{c.case_id} has renderings and {where} does not exist: run `mutate.py write`"] if has_renderings else [])
    try:
        obj = json.loads(common.H3_FILE.read_text(encoding="utf-8"))
        if obj["schema"] != common.H3_SCHEMA:
            return None, [f"{where}: schema is not {common.H3_SCHEMA}"]
        case = obj["cases"].get(c.case_id)
        if case is None:
            return None, ([f"{where} holds nothing for {c.case_id}, which has renderings: run `mutate.py write`"] if has_renderings else [])
        return {"definition": obj["definition"], "operators": obj["operators"], "dead_on_arrival_over": obj["dead_on_arrival_over"], **case}, []
    except (ValueError, KeyError, TypeError, AttributeError) as e:
        return None, [f"{where}: not an H3 file: {type(e).__name__}: {e}"]


H3_COUNTS = ("generated", "not_admitted", "no_answer", "admitted_and_run", "same_as_lean_on_the_grid", "behavior_changing",
             "dead_on_arrival", "transfer_to_none", "transfer_to_none_without_dead_on_arrival", "h3", "h3_with_dead_on_arrival")


def h3_summary(inp: Inputs) -> dict | None:
    """What metrics.json keeps of the case's part of h3.json: everything but the row of each mutant."""
    if inp.h3 is None:
        return None
    h = inp.h3
    return {
        "definition": h["definition"], "operators": h["operators"], "dead_on_arrival_over": h["dead_on_arrival_over"],
        "grid_points": h["grid_points"], "file": common.rel(common.H3_FILE),
        **{TIER_KEYS[tier]: {"renderings": t["renderings"], **{k: t[k] for k in H3_COUNTS},
                             "median_of_renderings": t["median_of_renderings"],
                             "median_of_renderings_with_dead_on_arrival": t["median_of_renderings_with_dead_on_arrival"]}
           for tier, t in h["tiers"].items()},
        "renderings": {vid: {"tier": r["tier"], **{k: r[k] for k in H3_COUNTS},
                             "by_operator": {name: {k: row[k] for k in ("generated", "not_admitted", "no_answer", "behavior_changing",
                                                                         "dead_on_arrival")}
                                             for name, row in r["by_operator"].items()}}
                       for vid, r in h["renderings"].items()},
    }


def h3_problems(c, inp: Inputs) -> list[str]:
    """Is h3.json about the renderings as they are? Its numbers are recomputed by `mutate.py --check`;
    here the file is held to the committed renderings, the exporter and the grid."""
    out = list(inp.h3_problems)
    if inp.h3 is None:
        return out
    where = common.rel(common.H3_FILE)
    try:
        now = {vid: (inp.render_receipts.get(vid, {}).get("tier"), common.sha256_text(text)) for vid, text in inp.renderings.items()}
        then = {vid: (r["tier"], r["rendering_sha256"]) for vid, r in inp.h3["renderings"].items()}
        if now != then:
            out.append(f"{where}: its renderings of {c.case_id} are not the committed ones: run `mutate.py write`")
        if inp.h3["export_sha256"] != common.sha256_file(c.diff_export):
            out.append(f"{where}: export_sha256 is not {common.rel(c.diff_export)}'s: run `mutate.py write`")
        if inp.diff is not None and inp.h3["grid_points"] != inp.diff["grid"]["points"]:
            out.append(f"{where}: grid_points is not the rendering grid's size")
        for vid, r in inp.h3["renderings"].items():
            rows = r["mutants"]
            if r["generated"] != len(rows) or sum(row["generated"] for row in r["by_operator"].values()) != len(rows):
                out.append(f"{where}: {c.case_id} {vid}: the counts are not those of its mutant rows")
    except (KeyError, TypeError, AttributeError) as e:
        out.append(f"{where}: malformed for {c.case_id}: {type(e).__name__}: {e}")
    return out


def median(values: list[float]) -> float | None:
    return round(statistics.median(values), measures.PLACES) if values else None


def least(values: list[float]) -> float | None:
    return min(values) if values else None


def variants_of(inp: Inputs, tier: str | None = None) -> list[str]:
    """The accepted variant ids, in acceptance order, of one tier or of both."""
    return [v for v, r in inp.receipts.items() if tier is None or r.get("tier") == tier]


def distances(c, inp: Inputs) -> dict:
    """Every distance the acceptance rule and the report use, recomputed from the dump and the
    export: per tier, H2-Lean of each variant to the reference and of each pair; for Tier P, H1
    likewise; for Tier E, H1 to the reference (which must be 0). Also H2-Lean with operand order
    ignored (`h2c_*`), which is reported and which no rule reads."""
    reference_tree = term(inp.terms, c.reference_cert)["tree"]
    reference_pass = inp.h1["pass"]["reference"]
    out: dict = {}
    for tier in common.TIERS:
        ids = variants_of(inp, tier)
        trees = {v: term(inp.terms, c.module(v))["tree"] for v in ids}
        for v in ids:
            if v not in inp.h1["pass"]:
                raise MetricsError(f"the H1 export has no pass set for {v}")
        h2_ref = {v: measures.h2(trees[v], reference_tree) for v in ids}
        h2_pair = {(a, b): measures.h2(trees[a], trees[b]) for i, a in enumerate(ids) for b in ids[i + 1:]}
        # reported only: no rule reads these two
        h2c_ref = {v: measures.h2_commutative(trees[v], reference_tree) for v in ids}
        h2c_pair = {(a, b): measures.h2_commutative(trees[a], trees[b]) for i, a in enumerate(ids) for b in ids[i + 1:]}
        h1_ref = {v: measures.jaccard_distance(inp.h1["pass"][v], reference_pass) for v in ids}
        h1_pair = {(a, b): measures.jaccard_distance(inp.h1["pass"][a], inp.h1["pass"][b])
                   for i, a in enumerate(ids) for b in ids[i + 1:]}
        out[tier] = {"ids": ids, "h2_ref": h2_ref, "h2_pair": h2_pair, "h1_ref": h1_ref, "h1_pair": h1_pair,
                     "h2c_ref": h2c_ref, "h2c_pair": h2c_pair}
    return out


def min_vs_earlier(pairs: dict, ids: list[str], v: str) -> float | None:
    """The smallest distance of `v` to a variant accepted before it in the same tier."""
    return least([pairs[(a, v)] for a in ids[: ids.index(v)]])


def cut_off_at_output_cap(entry: dict) -> bool:
    """Did the attempt's last reply stop at the output cap? Read from the log's `stop_reason`
    (`max_tokens`), whatever `rejection_reason` the line carries: a reply cut off before its
    module was complete is logged as `unparseable_reply`, and one cut off after a complete module
    carries the reason of the stage that refused that module."""
    replies = [r for r in entry.get("rounds", []) if isinstance(r, dict) and r.get("reply_sha256")]
    return bool(replies) and replies[-1].get("stop_reason") == "max_tokens"


def attempt_counts(log: list[dict], tier: str, reasons_known: tuple[str, ...] = common.REASONS) -> dict:
    """The counts of one tier's lines. `reasons_known` are the rejection reasons the case can have
    (common.reasons_of): each gets a count, so a case without the floor stage has no `pass_floor`
    key."""
    lines = [e for e in log if e.get("tier") == tier]
    accepted = [e for e in lines if e.get("outcome") == "accepted"]
    by_round = {str(k): 0 for k in range(4)}
    for e in accepted:
        if e.get("source") == "api":
            key = str(e.get("rounds_used"))
            by_round[key] = by_round.get(key, 0) + 1
    reasons = {r: 0 for r in reasons_known}
    for e in lines:
        if e.get("outcome") != "accepted":
            reasons[str(e.get("rejection_reason"))] = reasons.get(str(e.get("rejection_reason")), 0) + 1
    return {
        "attempted": len(lines),
        "api_attempts_with_a_reply": sum(1 for e in lines if e.get("source") == "api"
                                         and any(r.get("reply_sha256") for r in e.get("rounds", []))),
        "accepted": len(accepted),
        "accepted_by_assist": {a: sum(1 for e in accepted if e.get("assist") == a) for a in common.ASSIST},
        "accepted_by_round": by_round,
        "rejection_reasons": reasons,
        "rejected_at_output_cap": sum(1 for e in lines if e.get("outcome") != "accepted" and cut_off_at_output_cap(e)),
    }


def by_reply_cap(c, log: list[dict], tier: str) -> dict:
    """A tier's API attempts by the reply cap each was made under (`common.reply_cap_of`): how
    many, how many were accepted, and how many were rejected with the last reply stopped at the
    cap. A key for every cap the case has had (`Case.reply_caps`), whether or not an attempt was
    made under it. A module recorded outside the API has no cap and is not counted here."""
    lines = [e for e in log if e.get("tier") == tier and e.get("source") == "api"]
    caps = sorted({*[cap for cap, _ in c.reply_caps], *[common.reply_cap_of(e) for e in lines]})
    out = {}
    for cap in caps:
        under = [e for e in lines if common.reply_cap_of(e) == cap]
        out[str(cap)] = {
            "api_attempts": len(under),
            "accepted": sum(1 for e in under if e.get("outcome") == "accepted"),
            "rejected_at_output_cap": sum(1 for e in under if e.get("outcome") != "accepted" and cut_off_at_output_cap(e)),
        }
    return out


def timing(log: list[dict], tier: str) -> tuple[float | None, float | None]:
    """(the median seconds of an accepted API attempt, the seconds of all API attempts per accepted
    one) for a tier. An attempt's seconds run from its first prompt to its last verdict: the API
    calls and the pipeline's stages, repair rounds included."""
    api = [e for e in log if e.get("tier") == tier and e.get("source") == "api"]
    accepted = [e["seconds"] for e in api if e.get("outcome") == "accepted"]
    per_accepted = round(sum(e["seconds"] for e in api) / len(accepted), 3) if accepted else None
    return (round(statistics.median(accepted), 3) if accepted else None), per_accepted


def same_run_as_reference(inp: Inputs, ids: list[str]) -> int | None:
    """How many of the monitored variants' runs have the reference's rows, gate column and executed
    column: the variant gated that one run exactly as the reference did. None when the export has
    no reference run."""
    ref = inp.monitor_runs.get(emit.REFERENCE_RUN)
    if ref is None:
        return None
    keys = ("s0", "rows", "passed", "executed")
    return sum(1 for v in ids if v in inp.monitor_runs and all(inp.monitor_runs[v][k] == ref[k] for k in keys))


H2_PY_DEFINITION = (
    "H2-Py: the H2-Lean distance (Zhang-Shasha, unit costs, over the larger tree's node count, six places) on the "
    "canonical syntax trees of two Python renderings (tools/variants/measures.py: python_tree, h2_python), in which "
    "the names a rendering chose do not appear and helper functions are not unfolded. Reported for the renderings; "
    "it accepts nothing and no threshold goes with it.")


def rendering_metrics(c, inp: Inputs) -> dict:
    """The case's `renderings` object: the rendering attempts, the accepted renderings with their
    H2-Py distances, and the grid they were compared with Lean on. Every key is the renderings'
    own; nothing of the variants' numbers is read into or changed by it."""
    ids = [v for v in variants_of(inp) if v in inp.render_receipts and v in inp.renderings]
    trees = {v: measures.python_tree(inp.renderings[v]) for v in ids}
    reference_tree = measures.python_tree(inp.reference_rendering) if inp.reference_rendering is not None else None
    rows = []
    by_tier: dict[str, dict] = {}
    for tier in common.TIERS:
        tier_ids = [v for v in ids if inp.receipts[v].get("tier") == tier]
        to_reference = {v: measures.h2(trees[v], reference_tree) for v in tier_ids} if reference_tree is not None else {}
        pairs = {(a, b): measures.h2(trees[a], trees[b]) for i, a in enumerate(tier_ids) for b in tier_ids[i + 1:]}
        by_tier[TIER_KEYS[tier]] = {"median_pairwise": median(list(pairs.values())), "median_vs_reference": median(list(to_reference.values())),
                                    "min_all": least([*to_reference.values(), *pairs.values()])}
        for v in tier_ids:
            r = inp.render_receipts[v]
            rows.append({"variant_id": v, "tier": tier, "path": r.get("rendering"), "sha256": common.sha256_text(inp.renderings[v]),
                         "attempt_id": r.get("attempt_id"), "rounds": r.get("rounds"), "provenance": r.get("provenance"),
                         "nodes": measures.tree_size(trees[v]), "points": (r.get("grid") or {}).get("points"),
                         "h2_py": {"vs_reference": to_reference.get(v), "min_vs_earlier": min_vs_earlier(pairs, tier_ids, v)}})
    rows.sort(key=lambda row: row["variant_id"])
    log = inp.render_log
    accepted = [e for e in log if e.get("outcome") == "accepted"]
    reasons = {r: 0 for r in common.RENDER_REASONS}
    for e in log:
        if e.get("outcome") != "accepted":
            reasons[str(e.get("rejection_reason"))] = reasons.get(str(e.get("rejection_reason")), 0) + 1
    render_check = common.sibling("render_check")
    reference_path = render_check.reference_path(c)
    grid = None
    if ids and inp.diff is not None:
        g = inp.diff["grid"]
        grid = {"points": g["points"], **{k: g[k] for k in render_check.GRID_PARTS},
                "export_sha256": common.sha256_file(c.diff_export)}
    return {
        "accepted_variants": len(variants_of(inp)),
        "rendered": len(ids),
        "provenance": {p: sum(1 for row in rows if row["provenance"] == p) for p in common.RENDER_PROVENANCE},
        "reply_cap": common.RENDER_REPLY_CAP,
        "attempts": {"attempted": len(log), "accepted": len(accepted), "rejection_reasons": reasons,
                     "rejected_at_output_cap": sum(1 for e in log if e.get("outcome") != "accepted" and cut_off_at_output_cap(e)),
                     "tokens": {"input": sum(e.get("input_tokens") or 0 for e in log), "output": sum(e.get("output_tokens") or 0 for e in log)}},
        "reference": {"path": common.rel(reference_path),
                      "sha256": None if inp.reference_rendering is None else common.sha256_text(inp.reference_rendering),
                      "nodes": None if reference_tree is None else measures.tree_size(reference_tree)},
        "grid": grid,
        "h2_py": {"definition": H2_PY_DEFINITION, "gates_acceptance": False, **by_tier},
        "h3": h3_summary(inp),
        "variants": rows,
    }


def rendering_problems(c, inp: Inputs) -> list[str]:
    """What is wrong with the case's renderings: every rendering file must have a receipt and the
    reverse; a receipt must be well formed and be that of an accepted variant, of the file as it
    is, of the variant's module as it is and of the exporter as it is; the log must hold its
    accepted attempt; and the rendering must still be admitted and agree with Lean at every point."""
    if c.diff_export is None:
        return []
    render = common.sibling("render")
    render_check = common.sibling("render_check")
    out = [f"bytecode on disk: {p}" for p in render_check.bytecode()]
    if not render_check.reference_path(c).is_file():
        out.append(f"{common.rel(render_check.reference_path(c))} is missing")
    out += h3_problems(c, inp)
    if sorted(inp.renderings) != sorted(inp.render_receipts):
        out.append(f"the rendering files {sorted(inp.renderings)} and the rendering receipts {sorted(inp.render_receipts)} do not match")
    counters: dict[str, int] = {}
    for n, e in enumerate(inp.render_log, 1):
        where = f"rendering log line {n} of {c.case_id}"
        if not isinstance(e, dict) or tuple(sorted(e)) != tuple(sorted(common.RENDER_ATTEMPT_KEYS)) or e.get("schema") != common.RENDER_ATTEMPT_SCHEMA:
            out.append(f"{where}: not a {common.RENDER_ATTEMPT_SCHEMA} line")
            continue
        where = e["attempt_id"]
        vid = str(e["variant_id"])
        counters[vid] = counters.get(vid, 0) + 1
        if e["attempt_id"] != f"{c.key}-R-{vid}-{counters[vid]:02d}":
            out.append(f"{where}: expected the attempt id {c.key}-R-{vid}-{counters[vid]:02d}; a line was removed, added out of order or renumbered")
        if counters[vid] > common.RENDER_ATTEMPTS_PER_VARIANT:
            out.append(f"{where}: more than {common.RENDER_ATTEMPTS_PER_VARIANT} attempts at {vid}")
        if vid not in inp.receipts or inp.receipts[vid].get("tier") != e["tier"]:
            out.append(f"{where}: {vid} is not an accepted Tier {e['tier']} variant")
        if e["outcome"] not in ("accepted", "rejected") or (e["outcome"] == "accepted") != (e["rejection_reason"] is None):
            out.append(f"{where}: outcome {e['outcome']!r} with rejection_reason {e['rejection_reason']!r}")
        if e["outcome"] == "rejected" and e["rejection_reason"] not in common.RENDER_REASONS:
            out.append(f"{where}: unknown rejection_reason {e['rejection_reason']!r}")
        if not isinstance(e["rounds"], list) or any(not isinstance(r, dict) or tuple(sorted(r)) != tuple(sorted(common.ROUND_KEYS))
                                                    for r in e["rounds"]):
            out.append(f"{where}: malformed rounds")
        elif e["max_output_tokens"] != common.RENDER_REPLY_CAP or any((r["output_tokens"] or 0) > common.RENDER_REPLY_CAP for r in e["rounds"]):
            out.append(f"{where}: not made under the rendering reply cap of {common.RENDER_REPLY_CAP}, or a reply longer than it")
        if e["outcome"] == "accepted" and (inp.render_receipts.get(vid) or {}).get("attempt_id") != e["attempt_id"]:
            out.append(f"{where}: accepted, but the rendering receipt of {vid} does not name this attempt")
    by_attempt = {e.get("attempt_id"): e for e in inp.render_log if isinstance(e, dict)}
    export_sha256 = common.sha256_file(c.diff_export)
    for vid, r in inp.render_receipts.items():
        where = common.rel(c.render_receipts / f"{vid}.json")
        shape = render.receipt_problems(r)
        if shape or r.get("variant_id") != vid or r.get("case") != c.case_id or r.get("rendering") != common.rel(c.rendering_path(vid)):
            out.append(f"{where}: not a rendering receipt of {vid}: {'; '.join(shape) or 'variant_id, case or rendering'}")
            continue
        if vid not in inp.receipts or inp.receipts[vid].get("tier") != r["tier"]:
            out.append(f"{where}: {vid} is not an accepted Tier {r['tier']} variant")
            continue
        text = inp.renderings.get(vid)
        if text is None:
            continue
        if common.sha256_text(text) != r["rendering_sha256"]:
            out.append(f"{where}: rendering_sha256 is not the file's: the rendering changed after acceptance")
        if inp.sources.get(vid) != r["variant_source_sha256"]:
            out.append(f"{where}: variant_source_sha256 is not the variant module's")
        if r["export_sha256"] != export_sha256:
            out.append(f"{where}: export_sha256 is not {common.rel(c.diff_export)}'s: the exporter changed after this rendering was accepted")
        e = by_attempt.get(r["attempt_id"])
        if e is None or e.get("outcome") != "accepted" or e.get("variant_id") != vid:
            out.append(f"{where}: the rendering log has no accepted attempt {r['attempt_id']} for {vid}")
        else:
            for key, logged in (("model", e["model"]), ("prompt_id", e["prompt_id"]), ("prompt_sha256", e["prompt_sha256"]),
                                ("rounds", e["rounds_used"]), ("transcript_sha256", e["transcript_sha256"]),
                                ("rendering_sha256", e["rendering_sha256"])):
                if r[key] != logged:
                    out.append(f"{where}: {key} is not the log's")
        if inp.diff is None:
            out.append(f"{where}: no diff export to check the rendering against")
            continue
        got = render_check.check_rendering(text, c, r["tier"], vid, inp.diff)
        if not got["ok"]:
            out.append(f"{common.rel(c.rendering_path(vid))}: {got['stage']}: {got['reason']}")
        elif got["result"]["classes"] != r["classes"] or inp.diff["grid"]["points"] != r["grid"]["points"]:
            out.append(f"{where}: classes or grid are not what the check gives now")
    return out


def case_metrics(c, inp: Inputs) -> dict:
    """One case's object in metrics.json."""
    d = distances(c, inp)
    reference = term(inp.terms, c.reference_cert)
    threshold = inp.calibration["threshold"]
    variants = []
    reference_size = len(inp.h1["pass"]["reference"])
    for vid in variants_of(inp):
        r = inp.receipts[vid]
        tier = r["tier"]
        t = d[tier]
        record = term(inp.terms, c.module(vid))
        bound = measures.size_bound(record["nodes"], reference["nodes"])
        variants.append({
            "variant_id": vid, "tier": tier, "module": c.module(vid), "attempt_id": r.get("attempt_id"),
            "monitor": r.get("monitor"),
            "assist": r.get("assist"), "rounds": r.get("rounds"), "prompt_id": r.get("prompt_id"),
            "cert_tree_nodes": record["nodes"], "axioms": sorted(record["axioms"] or []),
            "pass_set_size": len(inp.h1["pass"][vid]),
            "h2_lean": {"vs_reference": t["h2_ref"][vid], "min_vs_earlier": min_vs_earlier(t["h2_pair"], t["ids"], vid)},
            "h2_lean_commutative": {"vs_reference": t["h2c_ref"][vid],
                                    "min_vs_earlier": min_vs_earlier(t["h2c_pair"], t["ids"], vid)},
            "h1": {"vs_reference": t["h1_ref"][vid], "min_vs_earlier": min_vs_earlier(t["h1_pair"], t["ids"], vid)},
            # two derived, reported values (see `h2_size_bound` and `pass_floor` below)
            "h2_size_bound": {"vs_reference": bound, "above_threshold": bound > threshold},
            "meets_pass_floor": (meets_floor(c.pass_floor or common.HALF, len(inp.h1["pass"][vid]), reference_size)
                                 if tier == "P" else None),
        })
    h2 = {"calibration": {"threshold": threshold, "count": len(inp.calibration["rewrites"]),
                          "sha256": inp.hashes["calibration_sha256"], "rewrites": inp.calibration["rewrites"]}}
    for tier, key in TIER_KEYS.items():
        t = d[tier]
        h2[key] = {"median_pairwise": median(list(t["h2_pair"].values())),
                   "median_vs_reference": median(list(t["h2_ref"].values())),
                   "min_all": least([*t["h2_ref"].values(), *t["h2_pair"].values()])}
    rewrites_c = [{"id": r["id"], "distance": measures.h2_commutative(term(inp.terms, f"{c.calibration_module}.{r['id']}")["tree"],
                                                                      reference["tree"])}
                  for r in inp.calibration["rewrites"]]
    h2c = {
        "definition": COMMUTATIVE_DEFINITION,
        "gates_acceptance": False,
        "calibration": {"max": max(r["distance"] for r in rewrites_c), "rewrites": rewrites_c},
    }
    for tier, key in TIER_KEYS.items():
        t = d[tier]
        h2c[key] = {"median_pairwise": median(list(t["h2c_pair"].values())),
                    "median_vs_reference": median(list(t["h2c_ref"].values())),
                    "min_all": least([*t["h2c_ref"].values(), *t["h2c_pair"].values()])}
    p, e = d["P"], d["E"]
    h1 = {
        "grid": {**inp.h1["grid"], "sha256": inp.hashes["grid_sha256"]},
        "tier_p": {"median_pairwise": median(list(p["h1_pair"].values())),
                   "median_vs_reference": median(list(p["h1_ref"].values())),
                   "min_all": least([*p["h1_ref"].values(), *p["h1_pair"].values()])},
        "tier_e": {"max_vs_reference": max(e["h1_ref"].values()) if e["h1_ref"] else None},
    }
    shown = sorted({(e_.get("prompt_id") or "", p_["part"], p_["path"] or "", p_["sha256"])
                    for e_ in inp.log for p_ in e_.get("shown", [])})
    times = {tier: timing(inp.log, tier) for tier in common.TIERS}
    monitors = {} if c.monitor_template is None else {
        "monitors": {"tier_p_variants": len(d["P"]["ids"]),
                     "with_log_certificate": sum(1 for v in variants if v["tier"] == "P" and v["monitor"]),
                     "theorem": emit.MONITOR_THEOREM,
                     "runs_equal_to_the_reference": same_run_as_reference(inp, [v["variant_id"] for v in variants if v["monitor"]])}}
    attempts = {key: attempt_counts(inp.log, tier, common.reasons_of(c)) for tier, key in TIER_KEYS.items()}
    if len(c.reply_caps) > 1:
        # only for a case whose attempts were not all made under one cap (fusion-01)
        for tier, key in TIER_KEYS.items():
            attempts[key]["by_reply_cap"] = by_reply_cap(c, inp.log, tier)
    return {
        "attempts": attempts,
        "generation": {
            "models": sorted({e_["model"] for e_ in inp.log if e_.get("model")}),
            "tokens": {"input": sum(e_.get("input_tokens") or 0 for e_ in inp.log),
                       "output": sum(e_.get("output_tokens") or 0 for e_ in inp.log),
                       "cap": c.token_ceiling},
            "shown": [{"prompt_id": a, "part": b, "path": c_ or None, "sha256": s} for a, b, c_, s in shown],
            "not_shown": list(c.not_shown),
        },
        "h2_lean": h2,
        "h2_lean_commutative": h2c,
        "h1": h1,
        "timing": {"median_accepted_attempt_seconds": {key: times[tier][0] for tier, key in TIER_KEYS.items()},
                   "loop_seconds_per_accepted": {key: times[tier][1] for tier, key in TIER_KEYS.items()}},
        "axioms": {"union": sorted({a for v in variants for a in v["axioms"]})},
        "h2_size_bound": {"definition": SIZE_BOUND_DEFINITION, "gates_acceptance": False,
                          "above_threshold": [v["variant_id"] for v in variants if v["h2_size_bound"]["above_threshold"]]},
        "pass_floor": {"definition": FLOOR_DEFINITION, "applied_at_acceptance": c.pass_floor is not None,
                       "fraction": list(c.pass_floor or common.HALF), "reference_pass_set_size": reference_size,
                       "tier_p_below": [v["variant_id"] for v in variants if v["meets_pass_floor"] is False]},
        **({"renderings": rendering_metrics(c, inp)} if c.diff_export is not None else {}),
        **monitors,     # no such key for a case the pilot builds no monitor module for
        "reference": {"name": c.reference_cert, "nodes": reference["nodes"],
                      "pass_set_size": len(inp.h1["pass"]["reference"])},
        "variants": variants,
        "pass_set_size": {vid: len(inp.h1["pass"][vid]) for vid in inp.h1["order"]},
    }


LOG = "tools/variants/attempts.jsonl"


def provenance_table(c) -> dict[str, tuple[str, str, str]]:
    """Key pattern -> (kind, the function of this script, what it read), for one case. The key
    `monitors` is there only for a case that has monitor modules."""
    h1_tool, h1_name = common.rel(c.h1_export), c.h1_export.name
    cap = ("cap is common.TOKEN_CEILING" if c.token_ceiling == common.TOKEN_CEILING
           else "cap is the case's own ceiling, Case.token_ceiling in tools/variants/common.py, which sits inside common.TOKEN_CEILING")
    not_shown = "common.NOT_SHOWN" if c.not_shown == common.NOT_SHOWN else "the case's Case.not_shown in tools/variants/common.py"
    table = {
        "attempts.<tier>.attempted": ("log_count", "attempt_counts", f"lines of {LOG} for the case and tier"),
        "attempts.<tier>.api_attempts_with_a_reply": ("log_count", "attempt_counts", f"lines of {LOG} with source api and at least one reply"),
        "attempts.<tier>.accepted": ("log_count", "attempt_counts", f"lines of {LOG} with outcome accepted; --check requires one receipt each"),
        "attempts.<tier>.accepted_by_assist": ("log_count", "attempt_counts", f"accepted lines of {LOG} by their assist value"),
        "attempts.<tier>.accepted_by_round": ("log_count", "attempt_counts", f"accepted API lines of {LOG} by repair rounds used"),
        "attempts.<tier>.rejection_reasons": ("log_count", "attempt_counts", f"rejected lines of {LOG} by rejection_reason"),
        "attempts.<tier>.rejected_at_output_cap": ("log_count", "cut_off_at_output_cap", f"rejected lines of {LOG} whose last reply has stop_reason max_tokens, whatever their rejection_reason"),
        "generation.models": ("log_count", "case_metrics", f"the distinct model ids in {LOG}"),
        "generation.tokens": ("log_count", "case_metrics", f"sums of input_tokens and output_tokens over {LOG}; {cap}"),
        "generation.shown": ("log_count", "case_metrics", f"the distinct parts in the shown lists of {LOG}, with the sha256 of each part's text"),
        "generation.not_shown": ("log_count", "case_metrics", f"{not_shown}, a fixed list; python/tests/test_variants.py checks the prompts against it"),
        "h2_lean.calibration": ("python_on_lean_dump", "calibration", f"{common.rel(c.calibration)}, which `metrics.py calibrate --check` recomputes"),
        "h2_lean.<tier>": ("python_on_lean_dump", "distances", "measures.h2 on the TREE lines of tools/variants/VariantTerms.lean"),
        "h2_lean_commutative": ("python_on_lean_dump", "distances", "measures.h2_commutative on the TREE lines of tools/variants/VariantTerms.lean, for the calibration rewrites and the accepted variants; reported only, it gates nothing"),
        "h1.grid": ("lean_evaluation", "parse_h1", f"the first line of {h1_tool}'s output"),
        "h1.tier_p": ("python_on_lean_dump", "distances", f"measures.jaccard_distance on the pass sets {h1_tool} prints"),
        "h1.tier_e.max_vs_reference": ("python_on_lean_dump", "distances", "the same, for Tier E against the reference; --check requires 0"),
        "timing.median_accepted_attempt_seconds": ("wall_clock", "timing", f"median of seconds over accepted API lines of {LOG}: first prompt to last verdict, on the machine that ran generate.py, one run each"),
        "timing.loop_seconds_per_accepted": ("wall_clock", "timing", f"seconds of all API lines of {LOG} for the tier, rejected ones included, per accepted one"),
        "axioms.union": ("lean_evaluation", "case_metrics", "Lean.collectAxioms over every constant of each accepted module (AXIOMS lines of VariantTerms.lean)"),
        "h2_size_bound": ("python_on_lean_dump", "case_metrics", "measures.size_bound on the NODES lines of tools/variants/VariantTerms.lean, for each accepted variant against the reference, compared with the case's threshold; reported only, it gates nothing"),
        "pass_floor": ("python_on_lean_dump", "meets_floor", f"the number of 1 characters in the pass strings {h1_tool} prints, each Tier P variant's against the reference's; "
                       + ("the acceptance pipeline applies the same rule at its stage pass_floor, and --check fails on an accepted Tier P variant below it" if c.pass_floor is not None
                          else "reported only: this case's acceptance pipeline has no such stage and no attempt was judged by it")),
        "reference": ("lean_evaluation", "case_metrics", f"NODES of the reference in VariantTerms.lean's output; its pass set in {h1_name}'s"),
        "variants": ("python_on_lean_dump", "case_metrics", "per accepted variant: the receipt's provenance fields, and distances recomputed as above"),
        "pass_set_size": ("lean_evaluation", "case_metrics", f"the number of 1 characters in each pass string of {h1_name}'s output"),
    }
    if c.diff_export is not None:
        render_log = common.rel(common.RENDER_ATTEMPTS)
        table["renderings.attempts"] = ("log_count", "rendering_metrics", f"counts and sums over the case's lines of {render_log}")
        table["renderings.variants"] = ("python_on_lean_dump", "rendering_metrics", f"per accepted rendering: its receipt under {common.rel(c.render_receipts)}/, the size of its canonical tree, and H2-Py; --check runs each rendering again and requires AGREE at every point of {common.rel(c.diff_export)}'s output")
        table["renderings.h2_py"] = ("python_on_lean_dump", "rendering_metrics", "measures.h2_python on the committed rendering files and the authored reference rendering; no Lean output is read for it; reported only, it accepts nothing")
        table["renderings.grid"] = ("lean_evaluation", "rendering_metrics", f"the grid line of {common.rel(c.diff_export)}'s output; null until the case has a rendering")
        table["renderings.h3"] = ("python_on_lean_dump", "h3_summary", f"{common.rel(common.H3_FILE)} without its row per mutant: "
                                  "tools/variants/mutate.py writes that file from the committed renderings and the diff export, and "
                                  "`mutate.py --check` computes it again; --check here holds the file to the renderings as they are; "
                                  "null until the file exists")
        table["renderings.reference"] = ("log_count", "rendering_metrics", "the authored reference rendering's path, sha256 and canonical tree size; render_check.py --self-test requires it to agree with Lean's reference at every point")
    if len(c.reply_caps) > 1:
        table["attempts.<tier>.by_reply_cap"] = (
            "log_count", "by_reply_cap",
            f"API lines of {LOG} for the case and tier by the reply cap each was made under (max_output_tokens; a line without "
            f"the key was made under {common.REPLY_CAP}), with the accepted ones and the rejected ones whose last reply has "
            "stop_reason max_tokens")
    if c.monitor_template is not None:
        table["monitors"] = ("kernel_theorem", "case_metrics", "the Tier P variants whose monitor module holds the theorem log_checks, proved by decide: --check requires its stored type (TYPE lines of VariantTerms.lean, tier M) to be the contract's, and CI's kernel replay covers the module; runs_equal_to_the_reference is a comparison of lines of " + common.rel(c.monitors) + ", which Lean printed")
    return table


# gsai-01's table, under the name the tests and the README's section 8 have always read.
PROVENANCE = provenance_table(common.CASES["gsai01"])


def provenance(cases: list) -> dict:
    """How each key of metrics.json was produced: kind, the function of this script, and what it
    read. One key has the kind `kernel_theorem`: a case's `monitors`, a count of theorems that are
    in the built library. No distance, count over the log or time is stated by a theorem."""
    out = {}
    for c in cases:
        for pattern, (kind, function, source) in provenance_table(c).items():
            for key in ([pattern.replace("<tier>", k) for k in TIER_KEYS.values()] if "<tier>" in pattern else [pattern]):
                out[f"cases.{c.case_id}.{key}"] = {"kind": kind, "produced_by": f"tools/variants/metrics.py: {function}",
                                                   "command": "python3 -I -B tools/variants/metrics.py write", "source": source}
    return out


def all_metrics(per_case: dict[str, Inputs]) -> dict:
    cases = {common.case(key).case_id: case_metrics(common.case(key), inp) for key, inp in sorted(per_case.items())}
    log = [e for inp in per_case.values() for e in inp.log]
    whole = {"tokens": {"input": sum(e.get("input_tokens") or 0 for e in log), "output": sum(e.get("output_tokens") or 0 for e in log),
                        "cap": common.TOKEN_CEILING}}
    render_log = [e for inp in per_case.values() for e in inp.render_log]
    # purely added for the renderings: their calls, and every call together, which is what the ceiling counts
    whole["rendering_tokens"] = {"input": sum(e.get("input_tokens") or 0 for e in render_log),
                                 "output": sum(e.get("output_tokens") or 0 for e in render_log)}
    whole["all_calls"] = {"input": whole["tokens"]["input"] + whole["rendering_tokens"]["input"],
                          "output": whole["tokens"]["output"] + whole["rendering_tokens"]["output"], "cap": common.TOKEN_CEILING}
    return {"schema": METRICS_SCHEMA, "log": whole, "cases": cases,
            "provenance": provenance([common.case(key) for key in sorted(per_case)])}


def log_problems(c, inp: Inputs) -> list[str]:
    """What is wrong with the case's lines of the attempt log."""
    out = []
    counters = {tier: 0 for tier in common.TIERS}
    expected_caps = common.expected_reply_caps(c, inp.log)
    for n, e in enumerate(inp.log, 1):
        where = f"log line {n} of {c.case_id}"
        keys = set(e) if isinstance(e, dict) else set()
        if (not set(common.ATTEMPT_KEYS) <= keys <= set(common.ATTEMPT_KEYS) | set(common.OPTIONAL_ATTEMPT_KEYS)
                or e.get("schema") != common.ATTEMPT_SCHEMA):
            out.append(f"{where}: not a {common.ATTEMPT_SCHEMA} line")
            continue
        where = e["attempt_id"]
        if e["tier"] not in common.TIERS:
            out.append(f"{where}: tier {e['tier']!r}")
            continue
        counters[e["tier"]] += 1
        want = f"{c.key}-{e['tier']}-{counters[e['tier']]:04d}"
        if e["attempt_id"] != want:
            out.append(f"{where}: expected the attempt id {want}; a line was removed, added out of order or renumbered")
        for key in ("calibration_sha256", "grid_sha256"):
            if e[key] != inp.hashes[key]:
                out.append(f"{where}: {key} is not the committed file's: the measuring tools changed after this attempt")
        if e["outcome"] not in ("accepted", "rejected") or (e["outcome"] == "accepted") != (e["rejection_reason"] is None):
            out.append(f"{where}: outcome {e['outcome']!r} with rejection_reason {e['rejection_reason']!r}")
        if e["outcome"] == "rejected" and e["rejection_reason"] not in common.reasons_of(c):
            out.append(f"{where}: unknown rejection_reason {e['rejection_reason']!r}")
        if e["assist"] not in common.ASSIST or e["human_assisted"] is not (e["assist"] == "human"):
            out.append(f"{where}: assist {e['assist']!r} with human_assisted {e['human_assisted']!r}")
        if e["source"] not in ("api", "record") or (e["source"] == "api") != (e["assist"] == "none"):
            out.append(f"{where}: source {e['source']!r} with assist {e['assist']!r}")
        if not isinstance(e["rounds"], list) or any(not isinstance(r, dict) or tuple(sorted(r)) != tuple(sorted(common.ROUND_KEYS))
                                                    for r in e["rounds"]):
            out.append(f"{where}: malformed rounds")
        else:
            cap, expected = common.reply_cap_of(e), expected_caps[n - 1]
            if expected is None:
                if "max_output_tokens" in e:
                    out.append(f"{where}: a module recorded outside the API, yet the line names a reply cap")
            elif type(cap) is not int or cap != expected:
                out.append(f"{where}: made under a reply cap of {cap!r}, where the case's history of caps gives {expected} for "
                           "this place in the log")
            elif any((r["output_tokens"] or 0) > cap for r in e["rounds"]):
                out.append(f"{where}: a reply of more output tokens than the cap of {cap} the line was made under")
        if e["outcome"] == "accepted":
            r = inp.receipts.get(e["variant_id"] or "")
            if r is None:
                out.append(f"{where}: accepted as {e['variant_id']}, which has no receipt")
            elif r.get("attempt_id") != e["attempt_id"]:
                out.append(f"{where}: accepted as {e['variant_id']}, whose receipt names the attempt {r.get('attempt_id')}")
        elif e["variant_id"] is not None:
            out.append(f"{where}: rejected, yet it names the variant {e['variant_id']}")
    return out


def receipt_problems(c, inp: Inputs, d: dict) -> list[str]:
    """What is wrong with the receipts: each against its module, the term dump, the log and a
    recomputation of its distances."""
    pipeline = common.sibling("pipeline")
    out = []
    threshold = inp.calibration["threshold"]
    by_attempt = {e.get("attempt_id"): e for e in inp.log}
    for vid, r in inp.receipts.items():
        where = common.rel(c.receipts / f"{vid}.json")
        shape = pipeline.receipt_problems(r)
        if shape or r.get("variant_id") != vid or r.get("case") != c.case_id or r.get("module") != c.module(vid):
            out.append(f"{where}: not a receipt of {vid}: {'; '.join(shape) or 'variant_id, case or module'}")
            continue
        tier = r["tier"]
        t = d[tier]
        record = term(inp.terms, c.module(vid))
        if inp.sources.get(vid) != r["source_sha256"]:
            out.append(f"{where}: source_sha256 is not the module file's: the module changed after acceptance")
        lines = pipeline.obligation_lines(record, c, vid)
        if lines != list(c.obligations[tier]):
            out.append(f"{where}: the stored obligation types of {vid} are not the contract's")
        if common.sha256_text("\n".join(lines)) != r["obligation_type_sha256"]:
            out.append(f"{where}: obligation_type_sha256 is not the term dump's")
        if common.sha256_text(record["tree_json"]) != r["cert_tree_sha256"] or record["nodes"] != r["cert_tree_nodes"]:
            out.append(f"{where}: cert_tree_sha256 or cert_tree_nodes is not the term dump's")
        if sorted(record["axioms"] or []) != r["axioms"]:
            out.append(f"{where}: axioms {r['axioms']} are not the term dump's {sorted(record['axioms'] or [])}")
        if r["calibration_sha256"] != inp.hashes["calibration_sha256"]:
            out.append(f"{where}: calibration_sha256 is not the committed file's")
        want_h2 = {"vs_reference": t["h2_ref"][vid], "min_vs_earlier": min_vs_earlier(t["h2_pair"], t["ids"], vid),
                   "threshold": threshold}
        if r["h2_lean"] != want_h2:
            out.append(f"{where}: h2_lean {r['h2_lean']} is not the recomputed {want_h2}")
        want_h1 = None if tier == "E" else {"vs_reference": t["h1_ref"][vid],
                                            "min_vs_earlier": min_vs_earlier(t["h1_pair"], t["ids"], vid)}
        if r["h1"] != want_h1:
            out.append(f"{where}: h1 {r['h1']} is not the recomputed {want_h1}")
        e = by_attempt.get(r["attempt_id"])
        if e is None or e.get("outcome") != "accepted" or e.get("variant_id") != vid or e.get("tier") != tier:
            out.append(f"{where}: the log has no accepted attempt {r['attempt_id']} for {vid}")
        else:
            for key, logged in (("model", e["model"]), ("prompt_id", e["prompt_id"]), ("rounds", e["rounds_used"]),
                                ("assist", e["assist"]), ("transcript_sha256", e["transcript_sha256"])):
                if r[key] != logged:
                    out.append(f"{where}: {key} {r[key]!r} is not the log's {logged!r}")
    return out


def rule_problems(c, inp: Inputs, d: dict) -> list[str]:
    """Where an accepted variant breaks an acceptance rule, on a recomputation."""
    out = []
    threshold = inp.calibration["threshold"]
    for tier in common.TIERS:
        t = d[tier]
        for v in t["ids"]:
            record = term(inp.terms, c.module(v))
            outside = [a for a in (record["axioms"] or []) if a not in ALLOWED_AXIOMS]
            if outside:
                out.append(f"{v}: axioms outside {' and '.join(ALLOWED_AXIOMS)}: {', '.join(outside)}")
            if t["h2_ref"][v] <= threshold:
                out.append(f"{v}: H2-Lean to the reference is {t['h2_ref'][v]:.6f}, not above the threshold {threshold:.6f}")
            bad = outside_the_box(c, inp.h1, inp.h1["pass"][v])
            if bad:
                shown = [b[0] if len(b) == 1 else list(b) for b in bad[:5]]
                limits = ", ".join(f"[{lo}, {hi}]" if len(c.action_box) == 1 else f"{name} in [{lo}, {hi}]" for name, lo, hi in c.action_box)
                out.append(f"{v}: passes the proposals {shown}, outside the admissible actions {limits}")
            if tier == "E" and inp.h1["pass"][v] != inp.h1["pass"]["reference"]:
                out.append(f"{v}: a Tier E variant whose pass set differs from the reference's on the grid")
            if tier == "P" and t["h1_ref"][v] <= 0:
                out.append(f"{v}: H1 to the reference is 0")
            if tier == "P" and c.pass_floor is not None:
                size, reference_size = len(inp.h1["pass"][v]), len(inp.h1["pass"]["reference"])
                if not meets_floor(c.pass_floor, size, reference_size):
                    out.append(f"{v}: passes {size} grid points, fewer than {c.pass_floor[0]}/{c.pass_floor[1]} of the "
                               f"reference's {reference_size} (the pass-set floor)")
        for (a, b), dist in t["h2_pair"].items():
            if dist <= threshold:
                out.append(f"{a} and {b}: H2-Lean is {dist:.6f}, not above the threshold {threshold:.6f}")
        if tier == "P":
            out += [f"{a} and {b}: H1 is 0" for (a, b), dist in t["h1_pair"].items() if dist <= 0]
    return out


def monitor_problems(c, inp: Inputs) -> list[str]:
    """What is wrong with the monitor artifacts: each receipt that names a monitor must name this
    variant's module and theorem, and the built module's four theorems must have the contract's
    stored types and axioms within the two."""
    pipeline = common.sibling("pipeline")
    out = []
    for vid, r in inp.receipts.items():
        monitor = r.get("monitor")
        if monitor is None:
            continue
        where = common.rel(c.receipts / f"{vid}.json")
        if r.get("tier") != "P" or monitor != emit.monitor_value(c, vid):
            out.append(f"{where}: `monitor` is not that of a Tier P variant's module {c.monitor_module(vid)}")
            continue
        record = inp.terms.get(c.monitor_module(vid))
        if record is None or record["tier"] != "M" or record["errors"]:
            out.append(f"{where}: the term dump has no clean record of the monitor module {c.monitor_module(vid)}")
            continue
        if pipeline.obligation_lines(record, c, vid) != list(c.monitor_obligations):
            out.append(f"{where}: the stored types of the monitor module's theorems are not the contract's")
        outside = [a for a in (record["axioms"] or []) if a not in ALLOWED_AXIOMS]
        if outside:
            out.append(f"{where}: the monitor module's axioms are outside {' and '.join(ALLOWED_AXIOMS)}: {', '.join(outside)}")
    return out


def check_problems(c, inp: Inputs) -> list[str]:
    """Everything `--check` reports for one case besides a stale metrics.json."""
    out = [f"emit.py --check: {p}" for p in inp.emit_problems]
    if sorted(inp.receipts) != sorted(inp.sources):
        return out + [f"the variant modules {sorted(inp.sources)} and the receipts {sorted(inp.receipts)} do not match"]
    if inp.h1["order"][1:] != [*variants_of(inp, "E"), *variants_of(inp, "P")]:
        out.append(f"the H1 export lists {inp.h1['order'][1:]}, not the accepted variants by tier")
    cal_text = dump_json(inp.calibration)
    if common.sha256_text(cal_text) != inp.hashes["calibration_sha256"]:
        out.append(f"{common.rel(c.calibration)} is not in the form metrics.py writes")
    try:
        d = distances(c, inp)
    except MetricsError as e:
        return out + [str(e)]
    return (out + log_problems(c, inp) + receipt_problems(c, inp, d) + rule_problems(c, inp, d) + monitor_problems(c, inp)
            + rendering_problems(c, inp))


KINDS = {
    "kernel_theorem": "a count of theorems that are in the built library, each proved to the kernel",
    "log_count": "a count or a sum over the attempt log",
    "wall_clock": "a time taken from the attempt log's `seconds`",
    "lean_evaluation": "printed by Lean, run on the built modules",
    "python_on_lean_dump": "computed by Python on what Lean printed, or for H2-Py on the rendering files alone (each row says what it reads)",
}


def size_and_floor_lines(m: dict) -> list[str]:
    """The results block's two lines on the derived, reported values of one case: how many accepted
    variants are above the threshold by tree size alone, and the pass-set floor, said apart for a
    case whose acceptance applies it and for one whose acceptance has no such stage."""
    above = m["h2_size_bound"]["above_threshold"]
    floor = m["pass_floor"]
    numerator, denominator = floor["fraction"]
    reference_size = floor["reference_pass_set_size"]
    least = -(-numerator * reference_size // denominator)      # the smallest count that meets the floor
    tier_p = [v for v in m["variants"] if v["tier"] == "P"]
    below = floor["tier_p_below"]
    size_line = (
        "- Tree size alone: by H2-Lean a tree of n nodes is at least |N − n| / max(N, n) from a reference of N nodes, whatever "
        f"it holds. By that bound alone, {len(above)} of the {len(m['variants'])} accepted variants are above the threshold "
        f"against the reference{': ' + ', '.join(f'`{v}`' for v in above) if above else ''} (`h2_size_bound`). Reported; it "
        "gates nothing.")
    listed = f": {', '.join(f'`{v}`' for v in below)}" if below else ""
    if floor["applied_at_acceptance"]:
        floor_line = (
            f"- Pass-set floor: applied at acceptance, at the stage `pass_floor`. A Tier P candidate is refused when it passes fewer "
            f"than {numerator}/{denominator} of the {reference_size} grid points the reference passes, that is fewer than {least} "
            f"(`pass_floor`). Accepted Tier P variants below it: {len(below)} of {len(tier_p)}{listed}; `metrics.py --check` fails "
            "on any.")
    else:
        floor_line = (
            "- Pass-set floor: **not applied to this case.** Its acceptance pipeline has no stage `pass_floor`, and no attempt at "
            f"it was judged by one. Reported only: against a floor of {numerator}/{denominator} of the {reference_size} grid "
            f"points the reference passes (at least {least}), {len(below)} of the {len(tier_p)} accepted Tier P variants would be "
            f"below it{listed} (`pass_floor`).")
    return [size_line, floor_line]


def rendering_lines(r: dict, show) -> list[str]:
    """The results block's subsection on one case's Python renderings."""
    a = r["attempts"]
    rejected = ", ".join(f"`{reason}` {n}" for reason, n in a["rejection_reasons"].items() if n) or "none"
    lines = [
        "#### Python renderings (`renderings`)", "",
        f"- {r['rendered']} of the {r['accepted_variants']} accepted variants have a Python rendering "
        f"(`renderings.rendered`). Written by the model: {r['provenance']['llm']}; extracted from the Lean terms: "
        f"{r['provenance']['extracted']} (`renderings.provenance`).",
        f"- Rendering attempts: {a['attempted']}, of which {a['accepted']} accepted; rejected: {rejected}; replies of rejected attempts "
        f"that stopped at the reply cap of {r['reply_cap']} tokens: {a['rejected_at_output_cap']}. Tokens: {a['tokens']['input']} in and "
        f"{a['tokens']['output']} out (`renderings.attempts`).",
        f"- The reference rendering, written by hand and not shown to the model, is `{r['reference']['path']}`; its canonical tree has "
        f"{show(r['reference']['nodes'])} nodes (`renderings.reference`).",
    ]
    if r["grid"] is not None:
        g = r["grid"]
        lines.append(f"- Every rendering agrees with Lean at each of {g['points']} points: the {g['h1_points']} of the H1 grid, "
                     f"{g['existing_points']} more from the case's existing differential grid, and {g['authored_points']} authored for "
                     "this check, away from the safe set and outside the box (`renderings.grid`). That is evidence from a "
                     "comparison, not a proof.")
    else:
        lines.append("- No rendering has been accepted, so there is no comparison with Lean to report (`renderings.grid` is null).")
    h = r["h2_py"]
    lines += [
        "- H2-Py is reported and accepts nothing; no threshold goes with it (`renderings.h2_py`). Median among a tier's renderings: "
        f"Tier E {show(h['tier_e']['median_pairwise'])}, Tier P {show(h['tier_p']['median_pairwise'])}. Median to the reference rendering: "
        f"Tier E {show(h['tier_e']['median_vs_reference'])}, Tier P {show(h['tier_p']['median_vs_reference'])}.",
        "",
        "| Variant | Tier | Rendering attempt | Written by | Repair rounds | Canonical tree nodes | H2-Py to the reference rendering | "
        "Smallest H2-Py to an earlier rendering of its tier | Points compared with Lean |",
        "| :--- | :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: |",
    ]
    written = {"llm": "the model", "extracted": "extraction"}
    for v in r["variants"]:
        lines.append(f"| `{v['variant_id']}` | {v['tier']} | `{v['attempt_id']}` | {written.get(v['provenance'], v['provenance'])} | "
                     f"{show(v['rounds'])} | {v['nodes']} | {show(v['h2_py']['vs_reference'])} | {show(v['h2_py']['min_vs_earlier'])} | "
                     f"{show(v['points'])} |")
    if not r["variants"]:
        lines.append("| — | | | | | | | | |")
    lines.append("")
    lines += h3_lines(r.get("h3"), show)
    return lines


def h3_lines(h: dict | None, show) -> list[str]:
    """The results block's lines on the mutants of one case's renderings and H3."""
    if h is None:
        return ["- H3 has not been computed for this case (`renderings.h3` is null).", ""]
    over = f"{h['dead_on_arrival_over'][0]}/{h['dead_on_arrival_over'][1]}"
    lines = [
        "H3 (`renderings.h3`), from the mutants of the renderings. A mutant is a rendering with one site changed by one of the five "
        f"operators; it is admitted and run like a rendering, on the same {h['grid_points']} points. E(m) is the set of points at which "
        "the mutant's answer is not Lean's. A mutant transfers to another rendering if some mutant of that rendering has the same E. "
        "H3 is the fraction of the mutants that change an answer which transfer to no other rendering of the same case and tier. "
        f"A mutant whose E holds more than {over} of the grid is dead on arrival and is left out of H3; the table also gives the "
        "fraction with those mutants kept. H3 accepts nothing.", "",
        "| | Tier E | Tier P | Key under `renderings.h3` |", "| :--- | ---: | ---: | :--- |",
    ]
    e, p = h["tier_e"], h["tier_p"]

    def pair(key: str) -> str:
        return f"{show(e[key])} | {show(p[key])}"

    def live(t: dict) -> str:
        return show(None if t["behavior_changing"] is None else t["behavior_changing"] - t["dead_on_arrival"])

    lines += [
        f"| Renderings compared | {len(e['renderings'])} | {len(p['renderings'])} | `<tier>.renderings` |",
        f"| Mutants generated | {pair('generated')} | `<tier>.generated` |",
        f"| … refused by admission, counted apart and not run | {pair('not_admitted')} | `<tier>.not_admitted` |",
        f"| … whose run gave no answer, counted apart | {pair('no_answer')} | `<tier>.no_answer` |",
        f"| … that give Lean's answer at every point of the grid | {pair('same_as_lean_on_the_grid')} | `<tier>.same_as_lean_on_the_grid` |",
        f"| … that change an answer (behavior-changing) | {pair('behavior_changing')} | `<tier>.behavior_changing` |",
        f"| … of those, dead on arrival | {pair('dead_on_arrival')} | `<tier>.dead_on_arrival` |",
        f"| Behavior-changing and not dead on arrival | {live(e)} | {live(p)} | the two rows above |",
        f"| … of those, transferring to no other rendering | {pair('transfer_to_none_without_dead_on_arrival')} | "
        "`<tier>.transfer_to_none_without_dead_on_arrival` |",
        f"| **H3**, without the dead on arrival | {pair('h3')} | `<tier>.h3` |",
        f"| Behavior-changing mutants transferring to no other rendering, the dead on arrival kept | {pair('transfer_to_none')} | "
        "`<tier>.transfer_to_none` |",
        f"| H3 with the dead on arrival kept | {pair('h3_with_dead_on_arrival')} | `<tier>.h3_with_dead_on_arrival` |",
        f"| Median of the renderings' own H3 | {pair('median_of_renderings')} | `<tier>.median_of_renderings` |",
        f"| … with the dead on arrival kept | {pair('median_of_renderings_with_dead_on_arrival')} | "
        "`<tier>.median_of_renderings_with_dead_on_arrival` |",
        "",
        "| Rendering | Tier | Mutants (`RAISE_DEL`, `CMP_ROR`, `BINOP`, `BOOLOP`, `NOT_DEL`) | Refused by admission | No answer | "
        "Same as Lean on the grid | Behavior-changing | Dead on arrival | Transfer to no other rendering | H3 | H3 with the dead on arrival |",
        "| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for vid, r in sorted(h["renderings"].items()):
        ops = ", ".join(str(r["by_operator"][name]["generated"]) for name in ("RAISE_DEL", "CMP_ROR", "BINOP", "BOOLOP", "NOT_DEL"))
        lines.append(f"| `{vid}` | {r['tier']} | {r['generated']} ({ops}) | {r['not_admitted']} | {r['no_answer']} | "
                     f"{r['same_as_lean_on_the_grid']} | {r['behavior_changing']} | {r['dead_on_arrival']} | {show(r['transfer_to_none'])} | "
                     f"{show(r['h3'])} | {show(r['h3_with_dead_on_arrival'])} |")
    lines.append("")
    return lines


def results_block(metrics_obj: dict) -> str:
    """The README's sections 7 and 8: a rendering of metrics.json, between the two marker lines."""
    lines = [
        RESULTS_BEGIN, "", "## 7. Results", "",
        "This section and the next are written by `tools/variants/metrics.py` from `tools/variants/metrics.json`. "
        "`metrics.py --check`, which CI runs, fails if they differ from that file. Distances are rounded to six "
        "places. A dash means there is nothing to report.", "",
        f"The whole attempt log, every case together: {metrics_obj['log']['tokens']['input']} tokens in and "
        f"{metrics_obj['log']['tokens']['output']} out, of a ceiling of {metrics_obj['log']['tokens']['cap']} for the two together "
        "(`log.tokens`).", "",
    ]
    if "all_calls" in metrics_obj["log"]:
        calls, rendering = metrics_obj["log"]["all_calls"], metrics_obj["log"]["rendering_tokens"]
        lines += [
            f"Every API call, the variants' and the renderings' together, which is what that ceiling counts: {calls['input']} tokens in "
            f"and {calls['output']} out (`log.all_calls`). Of these the rendering calls are {rendering['input']} in and "
            f"{rendering['output']} out (`log.rendering_tokens`).", "",
        ]

    def show(v: object) -> str:
        if v is None:
            return "—"
        if isinstance(v, float):
            return str(int(v)) if v == int(v) else f"{v:.6f}".rstrip("0")
        return str(v)

    # In a fixed order wherever the object's own order could differ: the committed file is written
    # with sorted keys, and a recomputed object is not. Cases go in the case table's order, the
    # Required case first.
    table_order = [common.CASES[key].case_id for key in common.case_keys()]
    for case_id, m in sorted(metrics_obj["cases"].items(),
                             key=lambda kv: (table_order.index(kv[0]) if kv[0] in table_order else len(table_order), kv[0])):
        a, g, h2, h1, tm = m["attempts"], m["generation"], m["h2_lean"], m["h1"], m["timing"]
        lines += [f"### {case_id}", "", "| Number | Tier E | Tier P | Key in `metrics.json` |", "| :--- | ---: | ---: | :--- |"]

        def row(name: str, e: object, p: object, key: str) -> None:
            lines.append(f"| {name} | {show(e)} | {show(p)} | `{key}` |")

        row("Variants attempted", a["tier_e"]["attempted"], a["tier_p"]["attempted"], "attempts.<tier>.attempted")
        row("Variants accepted", a["tier_e"]["accepted"], a["tier_p"]["accepted"], "attempts.<tier>.accepted")
        for assist, name in (("none", "accepted, written by the model alone"), ("session", "accepted, written by the build session"),
                             ("human", "accepted, written with a person's help")):
            row(f"… {name}", a["tier_e"]["accepted_by_assist"][assist], a["tier_p"]["accepted_by_assist"][assist],
                f"attempts.<tier>.accepted_by_assist.{assist}")
        for k in sorted(set(a["tier_e"]["accepted_by_round"]) | set(a["tier_p"]["accepted_by_round"]), key=int):
            what = "on the first reply" if k == "0" else f"after {k} repair round{'s' if k != '1' else ''}"
            row(f"… accepted by the model {what}", a["tier_e"]["accepted_by_round"].get(k, 0), a["tier_p"]["accepted_by_round"].get(k, 0),
                f"attempts.<tier>.accepted_by_round[\"{k}\"]")
        for reason in common.REASONS:
            e, p = a["tier_e"]["rejection_reasons"].get(reason, 0), a["tier_p"]["rejection_reasons"].get(reason, 0)
            if e or p:
                row(f"Rejected: `{reason}`", e, p, f"attempts.<tier>.rejection_reasons.{reason}")
        row("… of the rejected, whatever the reason above: the last reply stopped at the output cap", a["tier_e"]["rejected_at_output_cap"],
            a["tier_p"]["rejected_at_output_cap"], "attempts.<tier>.rejected_at_output_cap")
        # only for a case whose attempts were not all made under one reply cap
        caps_e, caps_p = a["tier_e"].get("by_reply_cap", {}), a["tier_p"].get("by_reply_cap", {})
        none_under = {"api_attempts": 0, "accepted": 0, "rejected_at_output_cap": 0}
        for cap in sorted(set(caps_e) | set(caps_p), key=int):
            e, p = caps_e.get(cap, none_under), caps_p.get(cap, none_under)
            row(f"API attempts made under a reply cap of {cap} output tokens", e["api_attempts"], p["api_attempts"],
                f"attempts.<tier>.by_reply_cap[\"{cap}\"].api_attempts")
            row("… of them accepted", e["accepted"], p["accepted"], f"attempts.<tier>.by_reply_cap[\"{cap}\"].accepted")
            row("… of them rejected with the last reply stopped at that cap", e["rejected_at_output_cap"], p["rejected_at_output_cap"],
                f"attempts.<tier>.by_reply_cap[\"{cap}\"].rejected_at_output_cap")
        row("Median H2-Lean among the tier's variants", h2["tier_e"]["median_pairwise"], h2["tier_p"]["median_pairwise"],
            "h2_lean.<tier>.median_pairwise")
        row("Median H2-Lean to the reference", h2["tier_e"]["median_vs_reference"], h2["tier_p"]["median_vs_reference"],
            "h2_lean.<tier>.median_vs_reference")
        row("Smallest H2-Lean of any accepted pair, the reference included", h2["tier_e"]["min_all"], h2["tier_p"]["min_all"],
            "h2_lean.<tier>.min_all")
        hc = m["h2_lean_commutative"]
        row("Median H2-Lean with operand order ignored, among the tier's variants", hc["tier_e"]["median_pairwise"],
            hc["tier_p"]["median_pairwise"], "h2_lean_commutative.<tier>.median_pairwise")
        row("Median H2-Lean with operand order ignored, to the reference", hc["tier_e"]["median_vs_reference"],
            hc["tier_p"]["median_vs_reference"], "h2_lean_commutative.<tier>.median_vs_reference")
        row("Smallest H2-Lean with operand order ignored, of any accepted pair, the reference included", hc["tier_e"]["min_all"],
            hc["tier_p"]["min_all"], "h2_lean_commutative.<tier>.min_all")
        row("Median H1 among the tier's variants", None, h1["tier_p"]["median_pairwise"], "h1.tier_p.median_pairwise")
        row("Median H1 to the reference", None, h1["tier_p"]["median_vs_reference"], "h1.tier_p.median_vs_reference")
        row("Smallest H1 of any pair, the reference included", None, h1["tier_p"]["min_all"], "h1.tier_p.min_all")
        row("Largest H1 of a Tier E variant to the reference", h1["tier_e"]["max_vs_reference"], None, "h1.tier_e.max_vs_reference")
        sizes = {tier: [v["pass_set_size"] for v in m["variants"] if v["tier"] == tier] for tier in common.TIERS}
        row(f"Fewest grid points a variant passes (the reference passes {m['reference']['pass_set_size']})",
            min(sizes["E"], default=None), min(sizes["P"], default=None), "variants[].pass_set_size")
        row("Most grid points a variant passes", max(sizes["E"], default=None), max(sizes["P"], default=None), "variants[].pass_set_size")
        row("Median seconds of an accepted API attempt", tm["median_accepted_attempt_seconds"]["tier_e"],
            tm["median_accepted_attempt_seconds"]["tier_p"], "timing.median_accepted_attempt_seconds.<tier>")
        row("Seconds of all API attempts per accepted one", tm["loop_seconds_per_accepted"]["tier_e"],
            tm["loop_seconds_per_accepted"]["tier_p"], "timing.loop_seconds_per_accepted.<tier>")
        lines += [
            "",
            f"- H2-Lean threshold: {show(h2['calibration']['threshold'])}, the largest distance of {h2['calibration']['count']} "
            "calibration rewrites to the reference (`h2_lean.calibration`).",
            f"- H2-Lean with operand order ignored is reported and gates nothing. Its largest value over the calibration rewrites "
            f"is {show(hc['calibration']['max'])} (`h2_lean_commutative.calibration.max`).",
            f"- H1 grid: {h1['grid']['points']} points (`h1.grid.points`); the reference passes {m['reference']['pass_set_size']} of them. "
            f"The reference certificate's tree has {m['reference']['nodes']} nodes.",
            f"- Model: {', '.join(g['models']) or 'none yet'} (`generation.models`).",
            f"- Tokens: {g['tokens']['input']} in and {g['tokens']['output']} out, of a ceiling of {g['tokens']['cap']} for the two together "
            "(`generation.tokens`).",
            f"- Axioms of the accepted variants: {', '.join(m['axioms']['union']) or 'none'} (`axioms.union`).",
            *size_and_floor_lines(m),
            *([f"- Monitor log certificates: {m['monitors']['with_log_certificate']} of the {m['monitors']['tier_p_variants']} accepted Tier P "
               f"variants have a monitor module whose theorem `{m['monitors']['theorem']}` the kernel checked (`monitors`). Each is one run, "
               f"from the same state on the same proposals and disturbances; in {show(m['monitors']['runs_equal_to_the_reference'])} of them the "
               "variant's gate did exactly what the reference's does on that run (`monitors.runs_equal_to_the_reference`)."]
              if "monitors" in m else
              ["- Monitor log certificates: none. The pilot builds no monitor module for this case, and the object has no `monitors` key."]),
            "- `unparseable_reply` is the label of any reply that does not hold exactly one complete module. That includes a reply that "
            "stopped at the output cap before its module was complete; the row above it counts those from the log's `stop_reason`.",
            "- The times are wall-clock seconds on the machine that ran `generate.py`, one run each, from an attempt's first prompt to its "
            "last verdict: the API calls and the pipeline's stages, repair rounds included.",
            "",
            "#### Accepted variants (`variants`)",
            "",
            "| Variant | Tier | Attempt | Written by | Repair rounds | Prompt | Tree nodes | H2-Lean to the reference | Smallest H2-Lean to an "
            "earlier variant of its tier | The same two with operand order ignored | H1 to the reference | Grid points passed | "
            "What H2-Lean to the reference is at least from tree size alone; is that above the threshold | "
            f"At least {m['pass_floor']['fraction'][0]}/{m['pass_floor']['fraction'][1]} of the reference's grid points"
            f"{'' if m['pass_floor']['applied_at_acceptance'] else ' (reported; no such stage for this case)'} |",
            "| :--- | :--- | :--- | :--- | ---: | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |",
        ]
        written = {"none": "the model", "session": "the build session", "human": "a person"}
        for v in m["variants"]:
            lines.append(
                f"| `{v['variant_id']}` | {v['tier']} | `{v['attempt_id']}` | {written.get(v['assist'], v['assist'])} | {show(v['rounds'])} | "
                f"{'`' + v['prompt_id'] + '`' if v['prompt_id'] else '—'} | {v['cert_tree_nodes']} | {show(v['h2_lean']['vs_reference'])} | "
                f"{show(v['h2_lean']['min_vs_earlier'])} | {show(v['h2_lean_commutative']['vs_reference'])}; "
                f"{show(v['h2_lean_commutative']['min_vs_earlier'])} | {show(v['h1']['vs_reference'])} | {v['pass_set_size']} | "
                f"{show(v['h2_size_bound']['vs_reference'])}; {'yes' if v['h2_size_bound']['above_threshold'] else 'no'} | "
                f"{'—' if v['meets_pass_floor'] is None else 'yes' if v['meets_pass_floor'] else 'no'} |")
        if not m["variants"]:
            lines.append("| — | | | | | | | | | | | | | |")
        ignored = {r["id"]: r["distance"] for r in hc["calibration"]["rewrites"]}
        lines += ["", "#### Calibration rewrites (`h2_lean.calibration.rewrites`, `h2_lean_commutative.calibration.rewrites`)", "",
                  "| Rewrite | What it changes | Tree nodes | H2-Lean to the reference | With operand order ignored |",
                  "| :--- | :--- | ---: | ---: | ---: |"]
        lines += [f"| `{r['id']}` | {r['description']} | {r['nodes']} | {show(r['distance'])} | {show(ignored.get(r['id']))} |"
                  for r in h2["calibration"]["rewrites"]]
        lines.append("")
        if "renderings" in m:
            lines += rendering_lines(m["renderings"], show)
    lines += [
        "## 8. How each number was produced", "",
        "Every key of a case above has an entry in the `provenance` object of `metrics.json`; the three totals under `log` are "
        "sums over the two attempt logs and have none. The kinds: "
        + "; ".join(f"`{k}`, {v}" for k, v in KINDS.items()) + ". Only the monitors' key has the first kind, and of its values "
        "only the count of log certificates is a count of theorems: its count of runs equal to the reference's is a comparison of "
        "exported lines, as its row says. "
        "No distance, no count over the log and no time is stated by a theorem. All are written by "
        "`python3 -I -B tools/variants/metrics.py write`.", "",
        "| Key | Kind | Function of `metrics.py` | What it reads |", "| :--- | :--- | :--- | :--- |",
    ]
    for key, entry in sorted(metrics_obj["provenance"].items()):
        function = entry["produced_by"].split(": ", 1)[-1]
        lines.append(f"| `{key}` | `{entry['kind']}` | `{function}` | {entry['source']} |")
    lines += ["", RESULTS_END]
    return "\n".join(lines) + "\n"


def readme_problems(metrics_obj: dict) -> list[str]:
    """The README's results block must be the rendering of metrics.json. A README with no block
    yet is not checked."""
    if not README.is_file():
        return []
    text = README.read_text(encoding="utf-8")
    if RESULTS_BEGIN not in text and RESULTS_END not in text:
        return []
    if text.count(RESULTS_BEGIN) != 1 or text.count(RESULTS_END) != 1:
        return [f"{common.rel(README)} must hold the results markers exactly once each"]
    start, end = text.index(RESULTS_BEGIN), text.index(RESULTS_END) + len(RESULTS_END) + 1
    if text[start:end] != results_block(metrics_obj):
        return [f"{common.rel(README)}: the results block is not the rendering of metrics.json; run metrics.py readme --write"]
    return []


def split_h1(text: str) -> dict[str, str]:
    """The H1 exports of several cases, written one after the other, by the case id of each grid
    line: an export starts at its grid line and runs to the next one."""
    chunks: dict[str, str] = {}
    current: str | None = None
    for line in text.split("\n"):
        if line.startswith('{"grid":'):
            try:
                current = str(json.loads(line)["grid"]["case"])
            except (ValueError, KeyError, TypeError):
                raise MetricsError(f"H1 export: a grid line that names no case: {line[:120]!r}") from None
            if current in chunks:
                raise MetricsError(f"H1 export: two grid lines for the case {current}")
            chunks[current] = ""
        elif current is None:
            if line:
                raise MetricsError("H1 export: a line before the first grid line")
            continue
        if line:
            chunks[current] += line + "\n"
    return chunks


def gather_all(terms: pathlib.Path | None, h1: pathlib.Path | None, diff: pathlib.Path | None = None) -> dict[str, Inputs]:
    """Every case's inputs. A `terms` file holds the term dump of every case's items (parse_terms
    keeps the records by name, and each case reads its own); an `h1` file holds every case's H1
    export, one after the other; a `diff` file every case's diff export, likewise."""
    terms_text = terms.read_text(encoding="utf-8") if terms else None
    exports = split_h1(h1.read_text(encoding="utf-8")) if h1 else None
    diffs = None
    if diff:
        try:
            diffs = common.sibling("render_check").split_diff(diff.read_text(encoding="utf-8"))
        except ValueError as e:
            raise MetricsError(str(e)) from None
    out = {}
    for key in common.case_keys():
        c = common.CASES[key]
        if exports is not None and c.case_id not in exports:
            raise MetricsError(f"the --h1 file holds no export for {c.case_id}")
        if diffs is not None and c.diff_export is not None and c.case_id not in diffs:
            raise MetricsError(f"the --diff file holds no export for {c.case_id}")
        out[key] = gather(c, terms_text, None if exports is None else exports[c.case_id],
                          None if diffs is None else diffs.get(c.case_id))
    return out


def write_metrics(terms: pathlib.Path | None = None, h1: pathlib.Path | None = None, diff: pathlib.Path | None = None) -> dict:
    """Compute and write metrics.json, and the README's results block when the README has one."""
    obj = all_metrics(gather_all(terms, h1, diff))
    common.METRICS.write_text(dump_json(obj), encoding="utf-8")
    write_readme(obj)
    return obj


def write_readme(obj: dict) -> bool:
    """Replace the README's results block with the rendering of `obj`; False when it has none."""
    if not README.is_file():
        return False
    text = README.read_text(encoding="utf-8")
    if text.count(RESULTS_BEGIN) != 1 or text.count(RESULTS_END) != 1:
        return False
    start, end = text.index(RESULTS_BEGIN), text.index(RESULTS_END) + len(RESULTS_END) + 1
    README.write_text(text[:start] + results_block(obj) + text[end:], encoding="utf-8")
    return True


def check(terms: pathlib.Path | None = None, h1: pathlib.Path | None = None, diff: pathlib.Path | None = None) -> list[str]:
    """Everything `--check` reports; empty when the committed numbers stand."""
    per_case = gather_all(terms, h1, diff)
    found = [f"{key}: {p}" for key, inp in per_case.items() for p in check_problems(common.CASES[key], inp)]
    try:
        obj = all_metrics(per_case)
    except (MetricsError, KeyError) as e:
        return found + [f"metrics.json could not be recomputed: {e}"]
    new = dump_json(obj)
    if not common.METRICS.is_file():
        found.append(f"{common.rel(common.METRICS)} is missing; run tools/variants/metrics.py write")
    elif common.METRICS.read_text(encoding="utf-8") != new:
        found.append(f"{common.rel(common.METRICS)} is not what the exports, the log and the receipts give; "
                     "run tools/variants/metrics.py write")
    return found + readme_problems(obj)


def cmd_write(args: argparse.Namespace) -> int:
    obj = write_metrics(args.terms, args.h1, args.diff)
    print(f"wrote {common.rel(common.METRICS)}: " + "; ".join(
        f"{case_id}: Tier E {m['attempts']['tier_e']['accepted']} accepted of {m['attempts']['tier_e']['attempted']}, "
        f"Tier P {m['attempts']['tier_p']['accepted']} of {m['attempts']['tier_p']['attempted']}" for case_id, m in obj["cases"].items()))
    return 0


def cmd_check(args: argparse.Namespace) -> int:
    line = common.log_line()
    found = check(args.terms, args.h1, args.diff)
    for p in found:
        print(line("FAIL", p))
    if found:
        print(f"METRICS CHECK FAILED: {len(found)} problem(s)")
        return 1
    print(f"METRICS CHECK PASSED: {common.rel(common.METRICS)} is what the exports, the log and the receipts give")
    return 0


def cmd_readme(args: argparse.Namespace) -> int:
    if not common.METRICS.is_file():
        raise MetricsError(f"{common.rel(common.METRICS)} is missing; run metrics.py write first")
    obj = json.loads(common.METRICS.read_text(encoding="utf-8"))
    if args.write:
        if not write_readme(obj):
            raise MetricsError(f"{common.rel(README)} has no results markers")
        return 0
    print(results_block(obj), end="")
    return 0


def status_lines() -> list[str]:
    """The counts so far, from the log and the receipts alone: no Lean."""
    out = []
    for key in common.case_keys():
        c = common.CASES[key]
        log = [e for e in common.read_jsonl(common.ATTEMPTS) if e.get("case") == c.case_id]
        out.append(f"STATUS {c.case_id}: {len(log)} attempt(s) logged, {len(common.receipt_files(c))} receipt(s)")
        for tier, tkey in TIER_KEYS.items():
            a = attempt_counts(log, tier, common.reasons_of(c))
            by = ", ".join(f"{k} {v}" for k, v in a["accepted_by_assist"].items())
            rejected = ", ".join(f"{r} {n}" for r, n in a["rejection_reasons"].items() if n) or "none"
            out.append(f"  Tier {tier}: {a['attempted']} attempted (API attempts with a reply: {a['api_attempts_with_a_reply']}), "
                       f"{a['accepted']} accepted ({by}); rejected: {rejected}")
        tin = sum(e.get("input_tokens") or 0 for e in log)
        tout = sum(e.get("output_tokens") or 0 for e in log)
        out.append(f"  tokens: {tin} in, {tout} out, {tin + tout} of the ceiling {c.token_ceiling} "
                   f"({100 * (tin + tout) / c.token_ceiling:.1f}%)")
    everything = common.read_jsonl(common.ATTEMPTS)
    renderings = common.read_jsonl(common.RENDER_ATTEMPTS)
    if renderings:
        # the renderings' calls count toward the same ceilings; said only once there is one
        for key in common.case_keys():
            c = common.CASES[key]
            lines = [e for e in renderings if e.get("case") == c.case_id]
            used = sum((e.get("input_tokens") or 0) + (e.get("output_tokens") or 0) for e in lines)
            out.append(f"RENDERINGS {c.case_id}: {len(lines)} attempt(s), {len(common.render_receipt_files(c))} rendering(s), {used} tokens; "
                       f"with the variants' calls {common.tokens_logged(c.case_id)} of the ceiling {c.token_ceiling}")
    total = common.tokens_logged()
    also = f", and {len(renderings)} rendering attempt(s)" if renderings else ""
    out.append(f"WHOLE LOG: {len(everything)} attempt(s){also}, {total} tokens of the ceiling {common.TOKEN_CEILING} "
               f"({100 * total / common.TOKEN_CEILING:.1f}%)")
    return out


def cmd_status(args: argparse.Namespace) -> int:
    print("\n".join(status_lines()))
    return 0


def git(*args: str) -> str:
    try:
        proc = subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True, timeout=60)
    except (OSError, subprocess.TimeoutExpired) as e:
        raise MetricsError(f"git did not run: {type(e).__name__}") from None
    if proc.returncode != 0:
        raise MetricsError(f"git {' '.join(args)} failed: {proc.stderr.strip()[:200]}")
    return proc.stdout


def required_clauses(c, inp: Inputs, check_found: list[str]) -> list[tuple[str, bool, str]]:
    """(clause, passed, detail) for one case: the design's Required items R2 and R3 for a required
    case, and the same clauses against the case's own targets, under its item's name, for a
    stretch case."""
    d = distances(c, inp)
    threshold = inp.calibration["threshold"]
    n_e, n_p = len(d["E"]["ids"]), len(d["P"]["ids"])
    rules = rule_problems(c, inp, d)
    h2_bad = [p for p in rules if "H2-Lean" in p]
    h1_bad = [p for p in rules if "H1" in p and "H2" not in p]
    floor_bad = [p for p in rules if "the pass-set floor" in p]
    floor_clause = [] if c.pass_floor is None else [
        (f"{c.item}: every accepted Tier P variant passes at least {c.pass_floor[0]}/{c.pass_floor[1]} of the number of grid "
         "points the reference passes", not floor_bad, "; ".join(floor_bad) or f"{len(d['P']['ids'])} variant(s) checked")]
    committed = [common.rel(common.ATTEMPTS), common.rel(c.calibration), common.rel(common.METRICS),
                 *[common.rel(c.receipts / f"{v}.json") for v in inp.receipts]]
    tracked = set(git("ls-files", "--", *committed).split("\n"))
    dirty = git("status", "--porcelain", "--", *committed).strip()
    missing = [p for p in committed if p not in tracked]
    want_e, want_p = c.targets.get("E", 0), c.targets.get("P", 0)
    r2, r3 = (c.item, "R3") if c.required else (c.item, c.item)
    return [
        (f"{r2}: at least {want_e} accepted Tier E variants", n_e >= want_e, f"{n_e} accepted"),
        (f"{r2}: at least {want_p} accepted Tier P variants", n_p >= want_p, f"{n_p} accepted"),
        (f"{r2}: every accepted variant is above the H2-Lean threshold {threshold:.6f} against the reference and every earlier "
         "variant of its tier", not h2_bad, "; ".join(h2_bad) or f"{n_e + n_p} variant(s) checked"),
        (f"{r2}: every Tier P variant has H1 > 0 against the reference and against every other Tier P variant", not h1_bad,
         "; ".join(h1_bad) or f"{n_p} variant(s) checked"),
        *floor_clause,     # only for a case whose acceptance applies the floor
        (f"{r3}: every accepted variant has a receipt", sorted(inp.receipts) == sorted(inp.sources)
         and not any("receipt" in p for p in log_problems(c, inp)), f"{len(inp.receipts)} receipt(s), {len(inp.sources)} module(s)"),
        (f"{r3}: the attempt log, the receipts, the calibration set and metrics.json are committed", not missing and not dirty,
         "; ".join(([f"not tracked: {', '.join(missing)}"] if missing else [])
                   + ([f"uncommitted: {dirty.replace(chr(10), ', ')}"] if dirty else []))
         or f"{len(committed)} file(s) tracked and unchanged"),
        (f"{r3}: metrics.py --check passes", not check_found, "; ".join(check_found[:3]) or "it does"),
    ]


def cmd_required(args: argparse.Namespace) -> int:
    line = common.log_line()
    per_case = gather_all(None, None)
    check_found = check()
    failed = 0
    unmet: dict[str, int] = {}
    for key, inp in per_case.items():
        c = common.CASES[key]
        for clause, ok, detail in required_clauses(c, inp, check_found):
            if c.required:
                failed += not ok
                print(line("PASS" if ok else "FAIL", f"{c.case_id}: {clause}: {detail}"))
            else:
                # A stretch case: reported, and no part of the exit status.
                unmet[c.case_id] = unmet.get(c.case_id, 0) + (not ok)
                print(f"STRETCH {'MET' if ok else 'NOT MET'}: {c.case_id}: {clause}: {detail}")
    print(f"REQUIRED: {failed} clause(s) fail" if failed else "REQUIRED: every clause of R2 and R3 passes")
    for case_id, n in unmet.items():
        print(f"STRETCH {case_id}: {n} clause(s) not met; a stretch item's shortfall is a result and fails nothing"
              if n else f"STRETCH {case_id}: every clause is met")
    return 1 if failed else 0


def cmd_modules(args: argparse.Namespace) -> int:
    for key in [args.case] if args.case else common.case_keys():
        print(" ".join(part for item in terms_items(common.case(key)) for part in item))
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="The variants pilot's numbers.")
    sub = parser.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("calibrate", help="measure the calibration rewrites and fix the H2-Lean threshold")
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    p.add_argument("--case", choices=sorted(common.CASES))
    p.add_argument("--terms", type=pathlib.Path, help="VariantTerms.lean's output, instead of running it")
    p.set_defaults(func=cmd_calibrate)
    p = sub.add_parser("modules", help="the MODULE NAME TIER arguments for VariantTerms.lean")
    p.add_argument("--case", choices=sorted(common.CASES))
    p.set_defaults(func=cmd_modules)
    for name, func, help_text in (("write", cmd_write, "compute and write metrics.json"),
                                  ("check", cmd_check, "recompute metrics.json and compare; same as --check")):
        p = sub.add_parser(name, help=help_text)
        p.add_argument("--terms", type=pathlib.Path, help="VariantTerms.lean's output for every case's items, instead of running it")
        p.add_argument("--h1", type=pathlib.Path, help="every case's H1 export, one after the other, instead of running them")
        p.add_argument("--diff", type=pathlib.Path, help="every case's diff export (what Lean answers on the rendering grid), "
                       "one after the other; without it the exporters are run for a case that has a rendering")
        p.set_defaults(func=func)
    p = sub.add_parser("required", help="PASS or FAIL for each clause of the Required items R2 and R3")
    p.set_defaults(func=cmd_required)
    p = sub.add_parser("status", help="the counts so far and the tokens used, from the log")
    p.set_defaults(func=cmd_status)
    p = sub.add_parser("readme", help="print the README's results block, or write it with --write")
    p.add_argument("--write", action="store_true")
    p.set_defaults(func=cmd_readme)
    argv = list(sys.argv[1:] if argv is None else argv)
    if argv and argv[0] == "--check":
        argv[0] = "check"
    args = parser.parse_args(argv)
    try:
        return args.func(args)
    except (MetricsError, emit.EmitError, OSError, ValueError, KeyError) as e:
        print(common.log_line()("FAIL", f"metrics: {type(e).__name__}: {e}"))
        return 1


if __name__ == "__main__":
    sys.exit(main())
