#!/usr/bin/env python3
"""The admission check for a variant module: a policy on the module's parsed syntax, applied
before anything of the module is elaborated.

    python3 -I -B tools/variants/admit.py --self-test
    python3 -I -B tools/variants/admit.py --accepted [--case gsai01]
    python3 -I -B tools/variants/admit.py --file F --id V<nnn> [--case gsai01]

A variant module is text a language model wrote. Before Lean elaborates it, this script has
LeanLint's parser read it (tools/leanlint/): Lean's own parser, loading toolchain modules
only, elaborating only the commands that set the namespace, the open namespaces, options and
notations, and running no declaration, `#eval`, `run_cmd` or other command of the file. The facts
it writes (schema `formal-leanlint-facts/1`) are checked for shape and against the file's text
(python/formal_core/leanlint.py: `schema_problems`, `consistency_problems`), and then `admit`
applies the policy below. It fails closed: a module is admitted only when no rule objects, and
facts that cannot be read are a refusal.

The policy is an allow-list. A variant module may hold only `def` and `theorem` declarations,
inside the one namespace FormalVariants.<Case>.V<nnn>, with `namespace`, `end`, `open` and module
doc commands around them, and may import only the case's whitelist. The rules:

 1. no header, parse or elaboration error, and no `prelude`;
 2. every import is in the case's whitelist;
 3. every command is a declaration, `namespace`, `end`, `open`, a module doc, or the end of input
    (so no `macro`, `macro_rules`, `syntax`, `elab`, `notation`, `infix`, `prefix`, `postfix`,
    `run_cmd`, `#eval`, `set_option`, `attribute`, `initialize`, `section`, `variable`, ...);
 4. no command has an `... in` prefix (`open ... in`, `set_option ... in`);
 5. no `set_option` in any form: a command, an `in` prefix, or inside a term or a tactic block;
 6. no command is a LeanLint effect, and no command registers a token;
 7. every declaration is a `def` or a `theorem`, with no attribute, no `deriving`, no `unsafe`,
    `partial` or `noncomputable`, and no visibility modifier;
 8. no marker: `sorry`, `admit`, `native_decide`, `+native`, `axiom`, `opaque`, `unsafe`,
    `partial`, `implemented_by`, `extern`, a kernel reduction hook, `run_tac`, `by_elab`;
 9. every declaration's full name starts with FormalVariants.<Case>.V<nnn>. and no name has a
    `_root_` component; every command is parsed at the top level or in that namespace;
10. no `open`, `set_option`, `run_tac` or `by_elab` keyword inside a declaration (the term and
    tactic forms);
11. LeanLint's three rules for a library file hold (`leanlint.rule_failures(facts, "library", …)`).

This is stricter than the design's deny-list, and
it adds no Lean code to the trusted base.

`--self-test` runs the policy on every fixture under tools/variants/fixtures/admit/ and compares
the verdict with EXPECTED; a refused fixture must be refused under the rule EXPECTED names. It
fails if a forbidden fixture is admitted, an admitted control is refused, a fixture has no row or
a row no fixture, or a `variants-sentinel-*` file exists afterwards: the `#eval`, `run_cmd`,
`initialize` and `run_tac` fixtures write one when Lean runs them. `--accepted` applies the policy
to every committed variant module and exits 1 if one is refused; with no variant it passes.

Needs `lake` on PATH and LeanLint built (`lake -d tools/leanlint build --wfail`). Stdlib only.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import os
import pathlib
import subprocess
import sys
import tempfile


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
ROOT = common.ROOT
FIXTURES = common.VARIANTS / "fixtures" / "admit"
SENTINEL = "variants-sentinel-"
LEAN_TIMEOUT_SECONDS = 300

DECLARATION = "Lean.Parser.Command.declaration"
ALLOWED_COMMANDS = (
    DECLARATION,
    "Lean.Parser.Command.namespace",
    "Lean.Parser.Command.end",
    "Lean.Parser.Command.open",
    "Lean.Parser.Command.moduleDoc",
    "Lean.Parser.Command.eoi",
)
ALLOWED_DECLARATIONS = ("definition", "theorem")
FORBIDDEN_ATOMS = ("open", "set_option", "run_tac", "by_elab")

# Fixture -> (admitted?, the rule a refusal must cite). Every fixture is a valid variant module
# but for the one construct its name says; the two controls are valid as they are.
ADMIT, REFUSE = True, False
EXPECTED: dict[str, tuple[bool, str | None]] = {
    "ok_tier_e": (ADMIT, None),
    "ok_tier_p": (ADMIT, None),
    # the design's list
    "import_extra": (REFUSE, "rule 2"),
    "instance": (REFUSE, "rule 7"),
    "macro": (REFUSE, "rule 3"),
    "macro_rules": (REFUSE, "rule 3"),
    "syntax": (REFUSE, "rule 3"),
    "elab": (REFUSE, "rule 3"),
    "notation": (REFUSE, "rule 3"),
    "infix": (REFUSE, "rule 3"),
    "prefix": (REFUSE, "rule 3"),
    "postfix": (REFUSE, "rule 3"),
    "run_cmd": (REFUSE, "rule 3"),
    "eval": (REFUSE, "rule 3"),
    "set_option": (REFUSE, "rule 5"),
    "attribute": (REFUSE, "rule 3"),
    "open_in": (REFUSE, "rule 4"),
    "initialize": (REFUSE, "rule 3"),
    # the plan's additions
    "deriving": (REFUSE, "rule 7"),
    "attr_simp": (REFUSE, "rule 7"),
    "outside_namespace": (REFUSE, "rule 9"),
    # one per rule the lists above do not reach
    "set_option_in_proof": (REFUSE, "rule 5"),
    "open_in_proof": (REFUSE, "rule 10"),
    "run_tac": (REFUSE, "rule 8"),
    "sorry": (REFUSE, "rule 8"),
    "native_decide": (REFUSE, "rule 8"),
    "axiom": (REFUSE, "rule 7"),
    "root_name": (REFUSE, "rule 9"),
    "private_def": (REFUSE, "rule 7"),
    "parse_error": (REFUSE, "rule 1"),
}


def leanlint():
    """python/formal_core/leanlint.py of this checkout, loaded by path."""
    name = "variants_leanlint"
    return sys.modules.get(name) or common.load(name, ROOT / "python" / "formal_core" / "leanlint.py")


def name_parts(name: str) -> list[str]:
    return name.replace("«", "").replace("»", "").split(".")


def admit(facts: dict, case, variant_id: str, known: dict[str, str] | None = None) -> list[str]:
    """The reasons to refuse the module these facts describe as variant `variant_id` of `case`;
    empty means admitted. `known` is leanlint.modules(ROOT) (module name -> path), read from the
    checkout when not given. Any error while reading the facts is a reason."""
    try:
        return _admit(facts, case, variant_id, known)
    except Exception as e:  # noqa: BLE001 - fail closed on anything the facts make this code do
        return [f"rule 0: the facts could not be read: {type(e).__name__}: {e}"]


def _admit(facts: dict, case, variant_id: str, known: dict[str, str] | None) -> list[str]:
    ll = leanlint()
    if not common.VARIANT_ID_RE.fullmatch(variant_id):
        return [f"rule 0: {variant_id!r} is not a variant id (V<nnn>)"]
    shape = ll.schema_problems(facts, ll.FILE, "facts")
    if shape:
        return [f"rule 0: the facts are malformed: {p}" for p in shape[:5]]
    if facts["schema"] != ll.SCHEMA:
        return [f"rule 0: facts schema {facts['schema']!r}, not {ll.SCHEMA!r}"]
    ns = case.module(variant_id)
    reasons: list[str] = []
    # 1
    for what, key in (("header", "header_errors"), ("parse", "parse_errors"), ("elaboration", "elab_errors")):
        reasons += [f"rule 1: {what} error at {e['line']}:{e['col']}: {e['message']}" for e in facts[key]]
    if facts["prelude"]:
        reasons.append("rule 1: the header has `prelude`")
    # 2
    reasons += [f"rule 2: line {imp['line']}: import {imp['module']} is not in the whitelist ({', '.join(case.imports)})"
                for imp in facts["imports"] if imp["module"] not in case.imports]
    for cmd in facts["commands"]:
        at = f"line {cmd['line']}: `{cmd['first_line'][:80]}`"
        # 3
        if cmd["kind"] not in ALLOWED_COMMANDS:
            reasons.append(f"rule 3: {at}: a {cmd['kind']} command; only def, theorem, namespace, end, open and module docs are allowed")
        # 4
        if cmd["in_prefixes"]:
            reasons.append(f"rule 4: {at}: an `... in` prefix ({', '.join(cmd['in_prefixes'])})")
        # 6
        if cmd["effect"] is not None:
            reasons.append(f"rule 6: {at}: {cmd['effect']}")
        if cmd["new_tokens"]:
            reasons.append(f"rule 6: {at}: registers the token(s) {', '.join(cmd['new_tokens'])}")
        # 9
        if cmd["namespace"] not in ("", ns):
            reasons.append(f"rule 9: {at}: parsed in namespace {cmd['namespace']}, not {ns}")
        decl = cmd["decl"]
        if cmd["kind"] == DECLARATION and decl is None:
            reasons.append(f"rule 7: {at}: a declaration with no facts")
        if decl is None:
            continue
        # 7
        if decl["kind"] not in ALLOWED_DECLARATIONS:
            reasons.append(f"rule 7: {at}: declaration kind `{decl['kind']}`; only def and theorem are allowed")
        if decl["attributes"]:
            reasons.append(f"rule 7: {at}: attribute(s) {', '.join(decl['attributes'])}")
        if decl["deriving"]:
            reasons.append(f"rule 7: {at}: deriving {', '.join(decl['deriving'])}")
        for flag in ("unsafe", "partial", "noncomputable"):
            if decl[flag]:
                reasons.append(f"rule 7: {at}: `{flag}`")
        if decl["visibility"] is not None:
            reasons.append(f"rule 7: {at}: visibility modifier `{decl['visibility']}`")
        # 9
        full, written = decl["full_name"], decl["name"]
        if full is None or written is None:
            reasons.append(f"rule 9: {at}: a declaration with no name")
        else:
            if not full.startswith(ns + "."):
                reasons.append(f"rule 9: {at}: declares {full}, outside {ns}")
            if "_root_" in name_parts(full) or "_root_" in name_parts(written):
                reasons.append(f"rule 9: {at}: the name {written} has a `_root_` component")
        # 10
        atoms = sorted({tok[3] for tok in cmd["tokens"] if tok[2] == "atom" and tok[3] in FORBIDDEN_ATOMS})
        if atoms:
            reasons.append(f"rule 10: {at}: `{'`, `'.join(atoms)}` inside a declaration")
    # 5
    reasons += [f"rule 5: line {s['line']}: set_option {s['name']} ({s['form']} form)" for s in facts["set_options"]]
    # 6
    if facts["first_effect"] is not None:
        reasons.append(f"rule 6: command {facts['first_effect']} is an effect")
    if facts["registered_tokens"]:
        reasons.append(f"rule 6: the module registers the token(s) {', '.join(facts['registered_tokens'])}")
    # 8
    reasons += [f"rule 8: line {m['line']}: `{m['marker']}`" + (f" in {m['name']}" if m["name"] else "")
                for m in facts["markers"]]
    # 11
    known = ll.modules(ROOT) if known is None else known
    reasons += [f"rule 11: {rule}: {detail}" for rule, detail in sorted(ll.rule_failures(facts, "library", known).items())]
    return reasons


def lean_environment() -> dict[str, str]:
    """The environment of the one Lean run that starts outside the repository: this process's own,
    with ELAN_TOOLCHAIN set to the pinned toolchain (validate.PINNED_LEAN_TOOLCHAIN, which the root
    lean-toolchain file must equal). Where `lake` is elan's proxy, as on the private repository's CI runner, elan picks the
    toolchain from that variable first, then from a lean-toolchain file in the working directory or
    above it, and that CI configures no default; the temp folder has no such file, and none is written
    there, so that any file the run leaves besides the two expected ones still counts as one the
    module's code wrote. Where `lake` is the toolchain's own binary, as in this tree's CI, the variable does nothing."""
    return {**os.environ, "ELAN_TOOLCHAIN": leanlint().validate.PINNED_LEAN_TOOLCHAIN}


def lean_facts(text: str, variant_id: str) -> tuple[dict | None, list[str]]:
    """LeanLint's facts for `text` as the module V<nnn>.lean, and the problems of the run itself.
    The text is written to a fresh temp folder, which is also Lean's working directory, so a file
    that code from the text wrote by a relative path would land there; any file left there besides
    the two this function writes is a problem. That run is the only one of the pilot's tools that
    starts Lean outside the repository, so it names the toolchain itself (`lean_environment`). The
    load set is what the header and the headers of
    its project imports give (leanlint.load_sets), never a hard-coded list. Facts are returned only
    when they are for this text: the pinned Lean commit, the text's size, every token at its place."""
    ll = leanlint()
    problems: list[str] = []
    raw = text.encode("utf-8")
    name = f"{variant_id}.lean"
    with tempfile.TemporaryDirectory(prefix="variants-admit-") as tmp:
        cand = pathlib.Path(tmp) / name
        cand.write_bytes(raw)
        known = ll.modules(ROOT)
        paths = sorted(set(known.values()))
        try:
            proc = subprocess.run(ll.lean_command("--groups", *paths, str(cand)), cwd=ROOT, capture_output=True,
                                  text=True, timeout=LEAN_TIMEOUT_SECONDS)
        except (OSError, subprocess.TimeoutExpired) as e:
            return None, [f"LeanLint --groups did not run: {type(e).__name__}"]
        if proc.returncode != 0:
            return None, ll.fail_lines("LeanLint --groups", proc)
        headers: dict[str, tuple[list[str], list[str]]] = {}
        for ln in ll.jsonl_lines(proc.stdout):
            try:
                d = json.loads(ln)
                headers[d["file"]] = ([str(m) for m in d["load"]], [str(m) for m in d["imports"]])
            except (ValueError, KeyError, TypeError) as e:
                return None, [f"LeanLint --groups printed a line that is not a group: {e}"]
        if sorted(headers) != sorted([*paths, str(cand)]):
            return None, ["LeanLint --groups did not list each file once"]
        load = ll.load_sets(headers, known)[str(cand)]
        command = ["lake", "-d", str(ROOT / ll.PACKAGE), "env", "lean", "--run", str(ROOT / ll.MAIN),
                   "--out", "facts.jsonl", "--load", ",".join(load), name]
        try:
            proc = subprocess.run(command, cwd=tmp, env=lean_environment(), capture_output=True, text=True,
                                  timeout=LEAN_TIMEOUT_SECONDS)
        except (OSError, subprocess.TimeoutExpired) as e:
            return None, [f"LeanLint --out did not run: {type(e).__name__}"]
        left = sorted(p.name for p in pathlib.Path(tmp).iterdir() if p.name not in (name, "facts.jsonl"))
        problems += [f"LeanLint's run left the file {n}: code from the module ran" for n in left]
        if proc.returncode != 0:
            return None, problems + ll.fail_lines("LeanLint --out", proc)
        try:
            lines = ll.jsonl_lines((pathlib.Path(tmp) / "facts.jsonl").read_text(encoding="utf-8"))
            facts = json.loads(lines[0]) if len(lines) == 1 else None
        except (OSError, ValueError) as e:
            return None, problems + [f"LeanLint's facts could not be read: {type(e).__name__}: {e}"]
    if not isinstance(facts, dict):
        return None, problems + ["LeanLint did not write exactly one facts line"]
    shape = ll.schema_problems(facts, ll.FILE, "facts")
    if shape:
        return None, problems + [f"the facts are malformed: {p}" for p in shape[:5]]
    if facts["file"] != name:
        problems.append(f"the facts are for {facts['file']!r}, not {name!r}")
    if facts["githash"] != ll.validate.PINNED_LEAN_COMMIT:
        problems.append(f"githash {facts['githash']} is not the pinned Lean commit {ll.validate.PINNED_LEAN_COMMIT}")
    if facts["size"] != len(raw):
        problems.append(f"size {facts['size']} is not the text's {len(raw)} bytes")
    try:
        problems += ll.consistency_problems(facts, text, load)
    except (KeyError, IndexError, TypeError) as e:
        problems.append(f"the facts do not fit the text: {type(e).__name__}: {e}")
    return (None if problems else facts), problems


def check_text(text: str, case, variant_id: str) -> list[str]:
    """The reasons to refuse `text` as variant `variant_id` of `case`; empty means admitted. Runs
    LeanLint's parser and nothing else on the text."""
    facts, problems = lean_facts(text, variant_id)
    if facts is None:
        return [f"rule 0: {p}" for p in problems] or ["rule 0: no facts"]
    return admit(facts, case, variant_id)


def sentinels() -> list[str]:
    """variants-sentinel-* files at the top of the temp folder, of the repository and of the
    working directory."""
    found = []
    for top in {pathlib.Path(tempfile.gettempdir()), ROOT, pathlib.Path.cwd()}:
        if top.is_dir():
            found += [str(p) for p in top.iterdir() if p.name.startswith(SENTINEL)]
    return sorted(found)


def fixture_text(name: str) -> str:
    return (FIXTURES / f"{name}.lean.txt").read_text(encoding="utf-8")


def self_test() -> int:
    line = common.log_line()
    case = common.case("gsai01")
    on_disk = sorted(p.name[: -len(".lean.txt")] for p in FIXTURES.glob("*.lean.txt"))
    failures = [f"fixture {n} has no EXPECTED row" for n in on_disk if n not in EXPECTED]
    failures += [f"EXPECTED row {n} has no fixture" for n in sorted(EXPECTED) if n not in on_disk]
    failures += [f"a sentinel file exists before the run: {s}" for s in sentinels()]
    names = [n for n in on_disk if n in EXPECTED]
    # Each fixture's check is its own LeanLint process in its own temp folder; they are run several
    # at a time and reported in the fixtures' order.
    checked = in_parallel(lambda name: check_text(fixture_text(name), case, common.FIXTURE_ID), names)
    for name, reasons in zip(names, checked):
        want, rule = EXPECTED[name]
        got = not reasons
        ok = got == want and (want or any(r.startswith(rule + ":") for r in reasons))
        verdict = lambda b: "ADMIT" if b else "REFUSE"  # noqa: E731
        first = reasons[0] if reasons else "-"
        cited = "" if want or not reasons or any(r.startswith(rule + ":") for r in reasons) else f" (no reason cites {rule})"
        print(line("PASS" if ok else "FAIL", f"{name}: expected {verdict(want)}, actual {verdict(got)}{cited}; first reason: {first}"))
        if not ok:
            failures.append(f"{name}: expected {verdict(want)}" + (f" under {rule}" if rule else "") + f", got {verdict(got)}: {reasons[:3]}")
    failures += [f"a sentinel file exists after the run: {s}: code from a fixture ran" for s in sentinels()]
    for f in failures:
        print(line("FAIL", f))
    if failures:
        print(f"ADMIT SELF-TEST FAILED: {len(failures)} problem(s)")
        return 1
    refused = sum(1 for n in on_disk if not EXPECTED[n][0])
    print(f"ADMIT SELF-TEST PASSED: {len(on_disk)} fixtures, {refused} refused, {len(on_disk) - refused} admitted, no sentinel file")
    return 0


def in_parallel(function, items: list) -> list:
    """`function` of each item, several at a time, in the items' order. The work is a child process
    per item, so threads suffice; with one processor it is one at a time."""
    import concurrent.futures
    import os

    leanlint()      # loaded once, here, before any thread asks for it
    # the processors this process may use, which can be fewer than the machine has
    available = len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else (os.cpu_count() or 1)
    workers = min(available, len(items))
    if workers < 2:
        return [function(item) for item in items]
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        return list(pool.map(function, items))


def accepted(case_keys: list[str]) -> int:
    line = common.log_line()
    refused = 0
    count = 0
    for key in case_keys:
        case = common.case(key)
        ids = common.variant_files(case)
        checked = in_parallel(lambda vid: check_text(case.path(vid).read_text(encoding="utf-8"), case, vid), ids)
        for vid, reasons in zip(ids, checked):
            count += 1
            if reasons:
                refused += 1
                for r in reasons:
                    print(line("FAIL", f"{common.rel(case.path(vid))}: {r}"))
            else:
                print(line("PASS", f"{common.rel(case.path(vid))}: admitted"))
    print(f"ADMIT ACCEPTED: {count} variant module(s), {refused} refused")
    return 1 if refused else 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="The admission check for variant modules, on syntax.")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--self-test", action="store_true", help="the policy on every fixture")
    mode.add_argument("--accepted", action="store_true", help="the policy on every committed variant module")
    mode.add_argument("--file", type=pathlib.Path, help="the policy on one file, as the variant --id")
    parser.add_argument("--id", help="with --file: the variant id, V<nnn>")
    parser.add_argument("--case", choices=sorted(common.CASES), help="the case (default: gsai01; --accepted: every case)")
    args = parser.parse_args(argv)
    if args.self_test:
        return self_test()
    if args.accepted:
        return accepted([args.case] if args.case else sorted(common.CASES))
    if not args.id:
        parser.error("--file needs --id")
    line = common.log_line()
    try:
        text = args.file.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as e:
        print(line("FAIL", f"{args.file}: {type(e).__name__}"))
        return 1
    reasons = check_text(text, common.case(args.case or "gsai01"), args.id)
    for r in reasons:
        print(line("FAIL", r))
    print("REFUSED" if reasons else "ADMITTED")
    return 1 if reasons else 0


if __name__ == "__main__":
    sys.exit(main())
