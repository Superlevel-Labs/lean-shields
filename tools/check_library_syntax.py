#!/usr/bin/env python3
"""No library module of this tree, and no file of tools/leanlint/, declares a notation or holds a
command that LeanLint counts as an effect.

    python3 -I -B tools/check_library_syntax.py     after `lake -d tools/leanlint build`

Why: tools/AxiomReport.lean imports every library module and elaborates its own check with
their syntax in scope. A notation or a macro in one of them, or a command that changes the
parser state when Lean runs it, could change what that check means without a change to its text.

What runs: `python/formal_core/leanlint.py run`, which has LeanLint (tools/leanlint/: Lean's
own parser, which runs none of the code of a file it reads) write facts for every module of the
root libraries of lakefile.toml and for every .lean file of tools/leanlint/. For each of those
files this script then does what `leanlint.py check` does for one: it checks the facts against
the file (their shape, the Lean commit, the file's size, `consistency_problems`) and applies
the three rules leanlint.py has for a library or tool file (`rule_failures`):

  leanlint-parse                no header, parse or elaboration error, every import outside the
                                toolchain names a library or tool file in scope, and no
                                `set_option` turns off Lean's warning about a shadowed `open`
  leanlint-exact-parse          after a file's first effect only `end` commands follow, with
                                no comment in them
  leanlint-library-syntax-free  no notation or mixfix command and no effect

leanlint.py's docstring gives each rule in full. An effect is a command that could change the
parser state when Lean runs it; tools/leanlint/LeanLint/Parse.lean says which commands count.
Any problem fails the script.
A file in scope that is neither a library nor a tool file fails it too: this tree has none.

Not covered, so still trusted (LeanLint/Parse.lean, "What stays trusted", says more): code in a
doc comment, which Lean runs under `set_option doc.verso true` when it adds the doc to a
declaration or a module; term and tactic forms that run code, other than `run_tac` and
`by_elab`; and what a plain declaration brings into scope, an instance for one, which the
report's own code could then resolve. This check is about syntax. It does not show that a
library module runs no code, or that it leaves the report's meaning alone.

`leanlint.py check` itself is not run here: it also expects files this tree does not hold.
Stdlib only.
"""

import json
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "python"))
from formal_core import leanlint as ll  # noqa: E402
from formal_core import validate  # noqa: E402


def main() -> int:
    if ll.ROOT.resolve() != ROOT:
        print("LIBRARY SYNTAX CHECK FAILED: leanlint.py is of another tree")
        return 1
    with tempfile.TemporaryDirectory(prefix="library-syntax-") as tmp:
        out = Path(tmp) / "facts.jsonl"
        if ll.run(out, ROOT) != 0:
            print("LIBRARY SYNTAX CHECK FAILED: LeanLint wrote no facts")
            return 1
        text = out.read_text(encoding="utf-8")
    files = ll.scope(ROOT)
    known = ll.modules(ROOT)
    problems: list[str] = []
    facts: dict[str, dict] = {}
    for n, ln in enumerate(ll.jsonl_lines(text), 1):
        try:
            d = json.loads(ln)
        except ValueError as e:
            problems.append(f"facts line {n}: not JSON: {e}")
            continue
        found = ll.schema_problems(d, ll.FILE, f"facts line {n}")
        if found:
            problems += found[:5]
            continue
        if d["file"] in facts:
            problems.append(f"{d['file']}: more than one facts line")
        facts[d["file"]] = d
    kinds = dict(files)
    problems += [f"{p}: no facts line" for p in kinds if p not in facts]
    problems += [f"{p}: facts line for a file not in scope" for p in facts if p not in kinds]
    loads = ll.load_sets({p: (ll.own_load(d["prelude"], [imp["module"] for imp in d["imports"]]),
                              [imp["module"] for imp in d["imports"]]) for p, d in facts.items()}, known)
    checked = 0
    for path, kind in files:
        if kind not in ("library", "tool"):
            problems.append(f"{path}: a {kind} file, which this tree should not have")
            continue
        d = facts.get(path)
        if d is None:
            continue
        raw = (ROOT / path).read_bytes()
        bad = []
        if d["githash"] != validate.PINNED_LEAN_COMMIT:
            bad.append(f"githash {d['githash']} is not the pinned Lean commit {validate.PINNED_LEAN_COMMIT}")
        if d["size"] != len(raw):
            bad.append(f"size {d['size']} is not the file's {len(raw)} bytes")
        try:
            bad += ll.consistency_problems(d, raw.decode("utf-8"), loads[path])
        except (UnicodeDecodeError, KeyError, IndexError, TypeError) as e:
            bad.append(f"facts do not fit the file: {type(e).__name__}: {e}")
        if not bad:
            bad += [f"{rule}: {detail}" for rule, detail in sorted(ll.rule_failures(d, kind, known).items())]
            checked += 1
        problems += [f"{path}: {b}" for b in bad]
    problems += [f"sentinel file {s} exists: code from the tree ran" for s in ll.sentinels(ROOT)]
    if problems:
        for p in problems:
            print(ll.log_line("FAIL", p))
        print(f"LIBRARY SYNTAX CHECK FAILED: {len(problems)} problem(s)")
        return 1
    counts = {k: sum(1 for _, kind in files if kind == k) for k in ("library", "tool")}
    print(f"LIBRARY SYNTAX CHECK PASSED: {checked} files ({counts['library']} library, {counts['tool']} tool), "
          "no notation or mixfix command and no effect")
    return 0


if __name__ == "__main__":
    sys.exit(main())
