#!/usr/bin/env python3
"""Mutation of the Python renderings, and the measure H3 (README section 13).

    python3 -I -B tools/variants/mutate.py write [--diff F]
    python3 -I -B tools/variants/mutate.py --check [--diff F]
    python3 -I -B tools/variants/mutate.py list --case gsai01|fusion01 --variant V<nnn>

The five operators. Each is an `ast.NodeTransformer` that changes one site of a module and leaves
the rest as it is; a mutant is the module with one site changed by one operator.

- `RAISE_DEL`: a `raise` statement is replaced by `pass`.
- `CMP_ROR`: one comparison operator among `<`, `<=`, `>`, `>=`, `==`, `!=` is replaced by one of
  the other five: five mutants for each operator of each comparison, a chained comparison's
  operators one at a time.
- `BINOP`: one arithmetic operator is replaced by its counterpart: `+` and `-` by each other, `*`
  and `//` by each other, `%` by `//` (the remainder by the quotient), and `/` by `*`.
- `BOOLOP`: the `and` of one Boolean expression becomes `or`, or its `or` becomes `and`.
- `NOT_DEL`: one `not e` is replaced by `e`.

A mutant of a rendering is Python made from Python that a model wrote. It is never imported: its
text is admitted by tools/variants/pyadmit.py like any rendering, and run only by
tools/variants/render_check.py's child process, on the same grid. A mutant that admission refuses
is counted apart and not run; so is one whose child gives no answer (a time-out or a crash).

H3. For a rendering and a mutant m of it, E(m) is the set of the grid's points at
which m's answer differs from Lean's: the points whose class is not `AGREE`. A mutant is
behavior-changing if E(m) is not empty. It transfers to another rendering j if some mutant m' of
j has E(m') = E(m). H3 is the fraction of behavior-changing mutants that transfer to no other
rendering. A mutant whose E(m) holds more than 90% of the grid is dead on arrival; H3 is given
with those mutants dropped from the count and with them kept. The renderings compared are those
of one case and one tier: Tier E is counted apart from Tier P, since the Tier E renderings of a case
are all compared with one function, and H3 there is about how it was written out. With fewer than two renderings there is no
other rendering, and H3 is null.

`write` computes all of it from the committed renderings and writes tools/variants/h3.json.
`--check` computes it again and requires the file to hold exactly that. `--diff F` is the output
of the cases' Lean exporters (default: run them). Stdlib only.
"""
from __future__ import annotations

import argparse
import ast
import concurrent.futures
import dataclasses
import hashlib
import importlib.util
import json
import multiprocessing
import os
import pathlib
import statistics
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
render_check = common.sibling("render_check")
emit = common.sibling("emit")

H3_FILE = common.H3_FILE
SCHEMA = common.H3_SCHEMA
# A mutant is dead on arrival when E(m) holds more than this fraction of the grid.
DEAD_ON_ARRIVAL = (9, 10)
PLACES = 6


class MutateError(Exception):
    pass


# ---------------------------------------------------------------------------------------------
# The operators

CMP = (ast.Lt, ast.LtE, ast.Gt, ast.GtE, ast.Eq, ast.NotEq)
CMP_TEXT = {ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">=", ast.Eq: "==", ast.NotEq: "!="}
BIN = {ast.Add: ast.Sub, ast.Sub: ast.Add, ast.Mult: ast.FloorDiv, ast.FloorDiv: ast.Mult, ast.Mod: ast.FloorDiv, ast.Div: ast.Mult}
BIN_TEXT = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.FloorDiv: "//", ast.Mod: "%", ast.Div: "/"}


class Operator(ast.NodeTransformer):
    """Walks a tree in a fixed order. With `target` None it only counts the operator's sites
    (`seen`); with a number it changes that site and no other, and `change` and `line` say what
    was changed and where."""

    name = ""

    def __init__(self, target: int | None = None) -> None:
        self.target, self.seen, self.change, self.line = target, 0, None, None

    def site(self, node: ast.AST, change: str) -> bool:
        k = self.seen
        self.seen += 1
        if k == self.target:
            self.change, self.line = change, getattr(node, "lineno", None)
            return True
        return False


class RaiseDel(Operator):
    name = "RAISE_DEL"

    def visit_Raise(self, node: ast.Raise) -> ast.AST:
        if self.site(node, "raise to pass"):
            return ast.copy_location(ast.Pass(), node)
        return self.generic_visit(node)


class CmpRor(Operator):
    name = "CMP_ROR"

    def visit_Compare(self, node: ast.Compare) -> ast.AST:
        self.generic_visit(node)
        for j, op in enumerate(list(node.ops)):
            if type(op) in CMP:
                for alt in CMP:
                    if alt is not type(op) and self.site(node, f"{CMP_TEXT[type(op)]} to {CMP_TEXT[alt]}"):
                        node.ops[j] = alt()
        return node


class BinOp(Operator):
    name = "BINOP"

    def visit_BinOp(self, node: ast.BinOp) -> ast.AST:
        self.generic_visit(node)
        alt = BIN.get(type(node.op))
        if alt is not None and self.site(node, f"{BIN_TEXT[type(node.op)]} to {BIN_TEXT[alt]}"):
            node.op = alt()
        return node


class BoolOp(Operator):
    name = "BOOLOP"

    def visit_BoolOp(self, node: ast.BoolOp) -> ast.AST:
        self.generic_visit(node)
        if self.site(node, "and to or" if isinstance(node.op, ast.And) else "or to and"):
            node.op = ast.Or() if isinstance(node.op, ast.And) else ast.And()
        return node


class NotDel(Operator):
    name = "NOT_DEL"

    def visit_UnaryOp(self, node: ast.UnaryOp) -> ast.AST:
        self.generic_visit(node)
        if isinstance(node.op, ast.Not) and self.site(node, "not deleted"):
            return node.operand
        return node


OPERATORS: tuple[type[Operator], ...] = (RaiseDel, CmpRor, BinOp, BoolOp, NotDel)
OPERATOR_NAMES = tuple(cls.name for cls in OPERATORS)
OPERATOR_TEXT = {
    "RAISE_DEL": "a raise statement replaced by pass",
    "CMP_ROR": "one comparison operator of <, <=, >, >=, ==, != replaced by one of the other five",
    "BINOP": "one arithmetic operator replaced by its counterpart: + and - by each other, * and // by each other, % by //, / by *",
    "BOOLOP": "the and of one Boolean expression replaced by or, or its or by and",
    "NOT_DEL": "one not e replaced by e",
}


@dataclasses.dataclass(frozen=True)
class Mutant:
    operator: str
    site: int           # the operator's site number in the module, from 0
    line: int | None
    change: str
    text: str


def mutants(text: str, operators: tuple[type[Operator], ...] = OPERATORS) -> list[Mutant]:
    """Every mutant of a module's text, the operators in their order and each one's sites in the
    order its walk meets them. The text is parsed, never run."""
    out = []
    for cls in operators:
        counter = cls()
        counter.visit(ast.parse(text))
        for k in range(counter.seen):
            op = cls(k)
            tree = ast.fix_missing_locations(op.visit(ast.parse(text)))
            if op.change is None or op.seen != counter.seen:
                raise MutateError(f"{cls.name}: site {k} of {counter.seen} was not changed")
            out.append(Mutant(cls.name, k, op.line, op.change, ast.unparse(tree) + "\n"))
    return out


# ---------------------------------------------------------------------------------------------
# E(m): where a mutant's answer differs from Lean's


def error_set(c, tier: str, lean: dict, points: list[tuple], answer: dict) -> list[int]:
    """The indices of the points at which the answer is not Lean's, in order: exactly the points
    that render_check.classify gives a class other than AGREE. `lean` is the target's entry of
    render_check.parse_diff."""
    n_state = len(c.render_state)
    arity = len(c.render_action)
    certs, fallbacks = answer["cert"], answer.get("fallback")
    lean_cert, lean_exec, lean_fb = lean["cert"], lean["exec"], lean["fallback"]
    out = []
    for i, got in enumerate(certs):
        if got is not True and got is not False:                # it raised, or returned something that is not a bool
            out.append(i)
            continue
        if got != (lean_cert[i] == "1"):
            out.append(i)
            continue
        fb = lean_fb[i]
        if tier == "P":
            raw = fallbacks[i] if fallbacks is not None else None
            if raw is None or (isinstance(raw, list) and bool(raw) and isinstance(raw[0], str)):
                out.append(i)                                   # the fallback raised or has the wrong shape
                continue
            fb = raw if arity == 1 else tuple(raw)
            if fb != lean_fb[i]:
                out.append(i)
                continue
        point = points[i]
        proposal = point[n_state] if arity == 1 else tuple(point[n_state:])
        if (proposal if got else fb) != (proposal if lean_exec[i] == "1" else lean_fb[i]):
            out.append(i)
    return out


def digest(indices: list[int]) -> str:
    """A name for a set of grid points: the sha256 of its sorted indices."""
    return hashlib.sha256(",".join(map(str, indices)).encode("ascii")).hexdigest()


def run_mutant(text: str, c, tier: str, target: str, diff: dict) -> dict:
    """One mutant's row, without its transfers: status `not_admitted` (refused by pyadmit; not
    run), `no_answer` (the child timed out or died), or `ran` with the size of E(m) and its name."""
    tree, reasons = pyadmit.admitted_tree(text, c, tier)
    if tree is None:
        return {"status": "not_admitted", "why": "; ".join(reasons[:2])[:200], "errors": None, "e_sha256": None}
    answer, error = render_check.run_rendering(text, c, tier, diff["points"])
    if answer is None:
        return {"status": "no_answer", "why": str(error).split(":", 1)[0], "errors": None, "e_sha256": None}
    e = error_set(c, tier, diff["targets"][target], diff["points"], answer)
    return {"status": "ran", "why": None, "errors": len(e), "e_sha256": digest(e) if e else None}


# The work of one process of the pool: set before the pool is made, inherited through fork.
_JOB: dict = {}


def _run_one(index: int) -> dict:
    c, diff, jobs = _JOB["case"], _JOB["diff"], _JOB["jobs"]
    vid, tier, m = jobs[index]
    return run_mutant(m.text, c, tier, vid, diff)


def workers() -> int:
    return max(1, len(os.sched_getaffinity(0)))


def fraction(numerator: int, denominator: int) -> float | None:
    return round(numerator / denominator, PLACES) if denominator else None


def case_h3(c, diff: dict, texts: dict[str, tuple[str, str]] | None = None, parallel: bool = True) -> dict:
    """One case's mutants and H3. `texts` maps a variant id to (tier, rendering text); by default
    every accepted variant's committed rendering. The renderings themselves must agree with Lean
    at every point, or E(m) would not be about the mutation."""
    if texts is None:
        tiers = dict(emit.accepted(c))
        texts = {vid: (tiers[vid], c.rendering_path(vid).read_text(encoding="utf-8")) for vid in render_check.rendered(c)}
    n = diff["grid"]["points"]
    jobs: list[tuple[str, str, Mutant]] = []
    for vid, (tier, text) in sorted(texts.items()):
        base = render_check.check_rendering(text, c, tier, vid, diff)
        if not base["ok"]:
            raise MutateError(f"{c.case_id} {vid}: the rendering itself does not agree with Lean ({base['stage']}): nothing is mutated")
        jobs += [(vid, tier, m) for m in mutants(text)]
    _JOB.update(case=c, diff=diff, jobs=jobs)
    try:
        if parallel and len(jobs) > 1 and workers() > 1:
            with concurrent.futures.ProcessPoolExecutor(max_workers=workers(), mp_context=multiprocessing.get_context("fork")) as pool:
                ran = list(pool.map(_run_one, range(len(jobs)), chunksize=1))
        else:
            ran = [_run_one(i) for i in range(len(jobs))]
    finally:
        _JOB.clear()
    # E sets by rendering, for the transfers
    sets: dict[str, set[str]] = {vid: set() for vid in texts}
    for (vid, _, _), row in zip(jobs, ran):
        if row["status"] == "ran" and row["errors"]:
            sets[vid].add(row["e_sha256"])
    renderings: dict[str, dict] = {}
    for vid, (tier, text) in sorted(texts.items()):
        others = [o for o, (t, _) in sorted(texts.items()) if o != vid and t == tier]
        rows = []
        for (v, _, m), row in zip(jobs, ran):
            if v != vid:
                continue
            changing = row["status"] == "ran" and row["errors"] > 0
            rows.append({
                "operator": m.operator, "site": m.site, "line": m.line, "change": m.change, "status": row["status"], "why": row["why"],
                "errors": row["errors"], "e_sha256": row["e_sha256"],
                "dead_on_arrival": bool(changing and row["errors"] * DEAD_ON_ARRIVAL[1] > DEAD_ON_ARRIVAL[0] * n),
                "transfers_to": [o for o in others if row["e_sha256"] in sets[o]] if changing else None,
            })
        renderings[vid] = {"tier": tier, "rendering_sha256": common.sha256_text(text), "others_of_its_tier": others,
                           **counts(rows, bool(others)), "by_operator": {name: counts([r for r in rows if r["operator"] == name], bool(others))
                                                                         for name in OPERATOR_NAMES}, "mutants": rows}
    tiers_out = {}
    for tier in common.TIERS:
        ids = [vid for vid, r in renderings.items() if r["tier"] == tier]
        rows = [row for vid in ids for row in renderings[vid]["mutants"]]
        pooled = counts(rows, len(ids) >= 2)
        per = [renderings[vid]["h3"] for vid in ids if renderings[vid]["h3"] is not None]
        per_all = [renderings[vid]["h3_with_dead_on_arrival"] for vid in ids if renderings[vid]["h3_with_dead_on_arrival"] is not None]
        tiers_out[tier] = {"renderings": ids, **pooled,
                           "median_of_renderings": round(statistics.median(per), PLACES) if per else None,
                           "median_of_renderings_with_dead_on_arrival": round(statistics.median(per_all), PLACES) if per_all else None}
    return {"grid_points": n, "export_sha256": common.sha256_file(c.diff_export), "tiers": tiers_out, "renderings": renderings}


def counts(rows: list[dict], compared: bool) -> dict:
    """The counts of a set of mutant rows, and H3 over them: the fraction of behavior-changing
    mutants that transfer to no other rendering, without the dead-on-arrival mutants (`h3`) and
    with them. Null when there is no other rendering to transfer to, or nothing to count."""
    ran = [r for r in rows if r["status"] == "ran"]
    changing = [r for r in ran if r["errors"] > 0]
    live = [r for r in changing if not r["dead_on_arrival"]]
    alone = [r for r in changing if not r["transfers_to"]]
    alone_live = [r for r in live if not r["transfers_to"]]
    return {
        "generated": len(rows),
        "not_admitted": sum(1 for r in rows if r["status"] == "not_admitted"),
        "no_answer": sum(1 for r in rows if r["status"] == "no_answer"),
        "admitted_and_run": len(ran),
        "same_as_lean_on_the_grid": len(ran) - len(changing),
        "behavior_changing": len(changing),
        "dead_on_arrival": len(changing) - len(live),
        "transfer_to_none": len(alone) if compared else None,
        "transfer_to_none_without_dead_on_arrival": len(alone_live) if compared else None,
        "h3": fraction(len(alone_live), len(live)) if compared else None,
        "h3_with_dead_on_arrival": fraction(len(alone), len(changing)) if compared else None,
    }


DEFINITION = (
    "For a rendering and a mutant m of it, E(m) is the set of grid points at which m's answer differs from Lean's. m is "
    "behavior-changing if E(m) is not empty, and transfers to another rendering j if some mutant m' of j has E(m') = E(m). H3 is the "
    "fraction of behavior-changing mutants that transfer to no other rendering; `h3` drops the mutants whose E(m) holds more than "
    f"{DEAD_ON_ARRIVAL[0]}/{DEAD_ON_ARRIVAL[1]} of the grid (dead on arrival), `h3_with_dead_on_arrival` keeps them. The renderings "
    "compared are those of one case and one tier. A mutant that admission refuses, or whose run gives no answer, is counted apart and "
    "is in neither fraction."
)


def compute(diffs: dict[str, dict], parallel: bool = True) -> dict:
    cases = {}
    for key in common.case_keys():
        c = common.CASES[key]
        if c.diff_export is None or not render_check.rendered(c):
            continue
        cases[c.case_id] = case_h3(c, diffs[c.case_id], parallel=parallel)
    return {"schema": SCHEMA, "definition": DEFINITION, "operators": dict(OPERATOR_TEXT),
            "dead_on_arrival_over": list(DEAD_ON_ARRIVAL), "cases": cases}


def load_diffs(path: pathlib.Path | None) -> dict[str, dict]:
    cases = [common.CASES[k] for k in common.case_keys() if common.CASES[k].diff_export is not None and render_check.rendered(common.CASES[k])]
    chunks = render_check.split_diff(path.read_text(encoding="utf-8")) if path else {c.case_id: render_check.run_exports(c) for c in cases}
    out = {}
    for c in cases:
        if c.case_id not in chunks:
            raise MutateError(f"the --diff file holds no export for {c.case_id}")
        out[c.case_id] = render_check.parse_diff(chunks[c.case_id], c)
    return out


def summary_lines(result: dict) -> list[str]:
    out = []
    for case_id, case in result["cases"].items():
        for tier, t in case["tiers"].items():
            out.append(f"H3 {case_id} Tier {tier}: {len(t['renderings'])} rendering(s), {t['generated']} mutant(s), {t['not_admitted']} not admitted, "
                       f"{t['no_answer']} without an answer, {t['behavior_changing']} behavior-changing, {t['dead_on_arrival']} dead on arrival; "
                       f"H3 {t['h3']} ({t['transfer_to_none_without_dead_on_arrival']} of {t['behavior_changing'] - t['dead_on_arrival']}), "
                       f"with the dead on arrival {t['h3_with_dead_on_arrival']} ({t['transfer_to_none']} of {t['behavior_changing']})")
    return out


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Mutants of the Python renderings, and H3.")
    sub = parser.add_subparsers(dest="cmd")
    w = sub.add_parser("write", help="compute H3 from the committed renderings and write tools/variants/h3.json")
    w.add_argument("--diff", type=pathlib.Path, help="the cases' diff exports, one after the other (default: run the exporters)")
    ls = sub.add_parser("list", help="the mutants of one rendering; runs nothing")
    ls.add_argument("--case", choices=sorted(common.CASES), required=True)
    ls.add_argument("--variant", required=True)
    parser.add_argument("--check", action="store_true", help="compute H3 again and require tools/variants/h3.json to hold exactly that")
    parser.add_argument("--diff", type=pathlib.Path, dest="check_diff", help="with --check: the cases' diff exports")
    args = parser.parse_args(argv)
    line = common.log_line()
    try:
        if args.cmd == "list":
            c = common.case(args.case)
            for m in mutants(c.rendering_path(args.variant).read_text(encoding="utf-8")):
                print(f"{m.operator} site {m.site} line {m.line}: {m.change}")     # the tool's own words, none of the rendering's
            return 0
        if args.cmd == "write":
            result = compute(load_diffs(args.diff))
            common.write_json(H3_FILE, result)
            print("\n".join(summary_lines(result)))
            print(f"H3 WRITTEN: {common.rel(H3_FILE)}")
            return 0
        if args.check:
            result = compute(load_diffs(args.check_diff))
            try:
                committed = json.loads(H3_FILE.read_text(encoding="utf-8"))
            except (OSError, ValueError) as e:
                print(line("FAIL", f"{common.rel(H3_FILE)} could not be read: {type(e).__name__}"))
                return 1
            print("\n".join(summary_lines(result)))
            if committed != json.loads(json.dumps(result)):
                print(f"H3 CHECK FAILED: {common.rel(H3_FILE)} is not what the committed renderings and the exports give; run `mutate.py write`")
                return 1
            print(f"H3 CHECK PASSED: {common.rel(H3_FILE)} is what the committed renderings and the exports give")
            return 0
        parser.error("give write, list or --check")
        return 2
    except (MutateError, render_check.CheckError, emit.EmitError, OSError, ValueError, KeyError) as e:
        print(line("FAIL", f"mutate: {type(e).__name__}: {e}"))
        return 1


if __name__ == "__main__":
    sys.exit(main())
