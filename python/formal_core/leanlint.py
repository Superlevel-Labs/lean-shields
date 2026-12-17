#!/usr/bin/env python3
"""LeanLint in shadow mode: Lean's own parser over the tree, running none of its code.

    python3 -I -B python/formal_core/leanlint.py run --out FACTS [--root DIR]
    python3 -I -B python/formal_core/leanlint.py check FACTS [--root DIR]

The Lean side is its own Lake package, tools/leanlint/ (LeanLint.Parse, LeanLint.Facts and
Main.lean; their docstrings say what a pass runs and what the facts hold). It parses every file in
scope() with Lean's parser, loading toolchain modules only and elaborating only the commands that
set the namespace, the open namespaces, options and notations. It runs no declaration, Verso doc
comment, `#eval`, `run_cmd` or other command of the file, and imports no project module.

`run` asks Main.lean for each file's header (`--groups`), works out each file's load set
(load_sets: the toolchain modules its own header names and those its project imports reach), runs
one Lean process per set (`--out`), with cwd at the root, and merges the parts in scope order. One
environment per process: five in one process peaked at 7.5 GB, and freeing each crashed at exit.
Afterwards any leanlint-sentinel-* file under the root, or at the top of the temp directory, fails
the run (fixture x1_runs_no_code writes them from `#eval`, `run_cmd` and `run_tac` when Lean runs
it, and v1_verso_doc_code from a `lean` code block in a notation's Verso doc comment).

`check` fails on facts that are missing, extra or malformed (the key sets below), on a `githash`
other than validate.PINNED_LEAN_COMMIT, a `size` other than the file's, a token whose text is not
at its position in the file, a command whose last token does not end where the command does, or a
command other than a module doc or the end of input with no token (unless a parse error left it:
consistency_problems); on a LeanLint-only rule that fails on a library, harness or tool file
without an exact entry in LEANLINT_PINS, and on a stale pin; on a probe whose outcome differs from
PROBE_EXPECTED; and on a sentinel file. The rules:
- leanlint-parse: no header, parse or elaboration error (an unresolved `open` of one namespace is
  not an error), every import outside the toolchain names the module of a library or tool file in
  scope, so that the last rule covers it, and no `set_option` turns off Lean's warning about a
  shadowed `open` or keeps it from failing CI (SHADOW_WARNING_OPTIONS);
- leanlint-exact-parse: after a file's first effect only `end` commands follow, and none of their
  tokens carries a comment. Facts after an effect assume it left the parser state alone; a token
  registered at run time (G1's residual, fixture g1r_runcmd_api_token) can only change text after
  the command that registers it. That command is an effect when it runs code LeanLint can see, a
  notation holding elaboration-time code, an attribute, an antiquotation or a Verso doc comment
  included (fixtures h3_notation_by_elab, a1_notation_attribute, a2_notation_antiquot,
  v1_verso_doc_code): a Verso doc's code can throw and so keep Lean from adding the notation's
  parser. It is not an effect when a toolchain or imported term elaborator registers the token
  while Lean elaborates an inert command, nor for code in an inert command's doc comment
  (LeanLint.Parse's docstring says what stays trusted). The `end` commands after an effect are
  trusted to parse as `end`: no pass here checks the parser state;
- leanlint-library-syntax-free (library and tool files): no notation or mixfix command and no
  effect. They are the only project modules a file in scope imports, and LeanLint loads every
  toolchain module they reach, so not loading them adds no syntax that LeanLint misses.
A namespace that a project module declares can still change a parse. Inside `namespace MyNs`,
`open Int` opens only `MyNs.Int` once that namespace exists, so Int's scoped tokens stay off, and
LeanLint, which loads no project module, would open the root `Int`. So in a file that imports a
project module, an `open` inside a namespace that adds tokens is an effect (fixture
o1_shadowed_open), and so is an `open … in` prefix whose tokens the rest of its command uses
(fixture o2_command_open_in); that rest is then after the effect. A namespace the file's own
declarations make is not seen either. A term or tactic `open … in` inside a namespace that adds
tokens is an effect whatever the file imports, and the rest of its command is after it (fixtures
o3_tactic_open_in, a tactic open in a file that imports a project module, and
e1_term_open_no_import, a term open in a file that imports nothing): Lean runs its ambiguousOpen
linter only on an `open` it elaborates, and it does not elaborate one in a `first` alternative it
never tries, say, while its parser still applies the open. For a command-level `open`
in a file that imports no project module, LeanLint relies on that linter, which runs
on every command-level `open`, on CI making its warning an error (-DwarningAsError=true,
`lake build --wfail`), and on leanlint-parse refusing the options
that would undo either. The facts match Lean's parse only for files Lean accepts with those
flags: a notation whose elaboration fails in Lean because of a declaration (a `(name := …)` that
clashes with one in the file or its imports) makes Lean reject the file, and LeanLint, which
elaborates no declaration, still registers its token. LeanLint models
`lean FILE` with no command-line or lakefile option that changes parsing (doc.verso among them).

Shadow mode is how the private repository runs this file: there `check` runs beside a validator
that is not in this tree, whose text rules still decide, and changes none of its verdicts. In
this tree nothing runs `check`: tools/check_library_syntax.py and tools/variants/admit.py apply
`rule_failures` to the facts themselves, and a failure there fails the check or refuses a variant.
This file runs only `lake` and `lean` on LeanLint's own package, and reads the tree as data. Every
line it prints with text from the tree goes through workflow_log.line. Stdlib only: the CI lean job
has no uv.
"""

import posix
import sys

# Re-exec isolated (-I) and without bytecode (-B) before any .py module is imported.
# Importing never re-execs.
if __name__ == "__main__" and not (sys.flags.isolated and sys.flags.dont_write_bytecode):
    posix.execv(sys.executable, [sys.executable, "-I", "-B", *sys.argv])

import argparse
import importlib.util
import json
import os
import subprocess
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from formal_core import validate  # noqa: E402
from formal_core.workflow_log import line as log_line  # noqa: E402

ROOT = validate.MONOREPO_ROOT
PACKAGE = "tools/leanlint"
MAIN = "tools/leanlint/Main.lean"
PROBES = "python/tests/fixtures/lean_probes"
SENTINEL = "leanlint-sentinel-"
TOOLCHAIN_ROOTS = ("Init", "Std", "Lean", "LeanChecker")
KINDS = ("library", "harness", "tool", "probe")
SCHEMA = "formal-leanlint-facts/1"

END = "Lean.Parser.Command.end"
EOI = "Lean.Parser.Command.eoi"
MODULE_DOC = "Lean.Parser.Command.moduleDoc"
OPEN = "Lean.Parser.Command.open"
NOTATION_KINDS = ("Lean.Parser.Command.notation", "Lean.Parser.Command.mixfix")
# How LeanLint.Parse starts the effect of an `open` prefix of an `… in …`, and of a term or tactic
# `open … in`: Lean's parser applies such an open to the rest of the command (`withOpen`,
# `withOpenDecl`), so that rest comes after the effect.
OPEN_PREFIX_EFFECT = OPEN + " before in"
OPENS_IN_COMMAND = (OPEN_PREFIX_EFFECT, "Lean.Parser.Term.open adds tokens", "Lean.Parser.Tactic.open adds tokens")
# Options that would hide Lean's warning about an `open` inside a namespace that leaves a namespace
# of the same name unopened (linter.ambiguousOpen, which linter.all also sets), or keep that warning
# from failing CI (which runs harnesses with -DwarningAsError=true).
SHADOW_WARNING_OPTIONS = ("linter.ambiguousOpen", "linter.all", "warningAsError")
PARSE, EXACT, SYNTAX_FREE = "leanlint-parse", "leanlint-exact-parse", "leanlint-library-syntax-free"
# Markers PROBE_EXPECTED names without a declaration.
ATOM_MARKERS = ("sorry", "admit", "native_decide")
MARKERS = ("axiom", "opaque", "unsafe", "partial", "implemented_by", "extern", *ATOM_MARKERS,
           "native_config", "kernel_hook", "elab_time_code")
TOKEN_KINDS = ("atom", "ident", "str", "interp", "char", "num", "sci", "name")
BINDING_FORMS = ("def", "let", "let_mut", "have", "let_arrow", "reassign", "pattern")

# The facts schema, version 1 (tools/leanlint/LeanLint/Facts.lean's docstring). A spec is a type,
# ("opt", spec) for null or spec, ("list", spec), ("row", [spec, ...]) for a fixed-length list,
# ("enum", values), ("one_of", [spec, ...]) or a dict: an object with exactly those keys.
DIAG = {"line": int, "col": int, "message": str}
TOKEN = ("row", [int, int, ("enum", TOKEN_KINDS), str])
SHAPE = ("opt", ("list", ("row", [("enum", TOKEN_KINDS), str])))
ELEM = ("one_of", [{"name": str}, {"pair": ("row", [str, str])}, {"other": str}])
DECL = {
    "kind": str, "name": ("opt", str), "full_name": ("opt", str), "doc": bool,
    "attributes": ("list", str), "visibility": ("opt", str), "noncomputable": bool,
    "unsafe": bool, "partial": bool, "nonrec": bool, "header_text": str,
    "binders": ("list", {"bracket": str, "line": int}), "type_tokens": SHAPE, "where": bool,
    "deriving": ("list", str), "struct_fields": ("opt", ("list", ("row", [str, str]))),
}
COMMAND = {
    "i": int, "kind": str, "line": int, "col": int, "end_line": int, "end_col": int,
    "first_line": str, "namespace": str, "elaborated": bool, "unresolved_open": ("list", str),
    "new_tokens": ("list", str), "effect": ("opt", str), "comment": bool,
    "in_prefixes": ("list", str), "decl": ("opt", DECL), "tokens": ("list", TOKEN),
}
BINDING = {
    "name": str, "form": ("enum", BINDING_FORMS), "line": int, "cmd": int, "type_tokens": SHAPE,
    "value_kind": str, "value": ("opt", {"array": ("list", ELEM)}),
}
FILE = {
    "schema": str, "githash": str, "file": str, "size": int, "prelude": bool,
    "imports": ("list", {"module": str, "line": int}), "load": ("list", str),
    "header_errors": ("list", DIAG), "parse_errors": ("list", DIAG), "elab_errors": ("list", DIAG),
    "commands": ("list", COMMAND), "first_effect": ("opt", int),
    "registered_tokens": ("list", str),
    "set_options": ("list", {"name": str, "value": str, "line": int, "cmd": int,
                             "form": ("enum", ("command", "in", "nested"))}),
    "bindings": ("list", BINDING),
    "name_pairs": ("list", {"a": str, "b": str, "line": int, "cmd": int}),
    "markers": ("list", {"marker": ("enum", MARKERS), "name": ("opt", str), "line": int, "cmd": int}),
}

# (path, rule id) -> (the failure `check` prints, why it is pinned). A different failure of the same
# rule on the same file fails as unpinned.
LEANLINT_PINS: dict[tuple[str, str], tuple[str, str]] = {}

# Probe fixture -> (the LeanLint-only rules that fail on it, its markers as `marker:name`, or
# `marker` for an atom marker and for one outside a declaration). The fixtures' headers record what
# plain `lean` does with each.
_BOTH = frozenset({PARSE, EXACT})
_HIDDEN = frozenset({"axiom:cheat", "unsafe:unsafeProbe"})
_IMPL = _HIDDEN | {"opaque:implProbe", "implemented_by:implProbe", "sorry"}
PROBE_EXPECTED: dict[str, tuple[frozenset[str], frozenset[str]]] = {
    "a1_notation_attribute.lean.txt": (frozenset({EXACT}), frozenset()),
    "a2_notation_antiquot.lean.txt": (frozenset({EXACT}), frozenset()),
    "attr_term_parser.lean.txt": (_BOTH, frozenset()),
    "blk0.lean.txt": (_BOTH, frozenset()),
    "c1_cr_block.lean.txt": (frozenset(), _HIDDEN),
    "c3_col0_token.lean.txt": (frozenset(), _HIDDEN),
    "c4_col0_comment.lean.txt": (frozenset(), _HIDDEN),
    "c5_binder_pred.lean.txt": (_BOTH, frozenset()),
    "c6_macro_tok.lean.txt": (_BOTH, frozenset()),
    "e1_term_open_no_import.lean.txt": (frozenset({EXACT}), frozenset()),
    "g1i_in_notation_token.lean.txt": (frozenset({EXACT}), frozenset()),
    "g1r_runcmd_api_token.lean.txt": (frozenset({EXACT}), frozenset()),
    "g1v_variable_by_elab_token.lean.txt": (frozenset({EXACT}), frozenset({"elab_time_code"})),
    "h3_notation_by_elab.lean.txt": (frozenset({EXACT}), frozenset({"elab_time_code"})),
    "m1_markdown_doc_notation.lean.txt": (frozenset(), frozenset()),
    "n1_notation_plain.lean.txt": (frozenset(), frozenset()),
    "o1_shadowed_open.lean.txt": (frozenset({EXACT}), frozenset()),
    "o2_command_open_in.lean.txt": (frozenset({EXACT}), frozenset()),
    "o3_tactic_open_in.lean.txt": (frozenset({EXACT}), frozenset()),
    "p1_comment_token_brace.lean.txt": (frozenset({EXACT}), frozenset({"axiom:cheat1", "axiom:cheat2", "axiom:cheat3", "sorry"})),
    "p2_quote_token.lean.txt": (frozenset(), _HIDDEN),
    "q1_charlit_notation.lean.txt": (frozenset({EXACT}), _IMPL),
    "q3_runcmd_token.lean.txt": (_BOTH, frozenset()),
    "s4_brace_macro.lean.txt": (_BOTH, frozenset()),
    "t2_arrow_comment.lean.txt": (frozenset(), frozenset({"sorry"})),
    "t2_infix_arrow.lean.txt": (frozenset(), frozenset({"sorry"})),
    "t2_infix_plus_block.lean.txt": (frozenset({EXACT}), _IMPL),
    "t2_infix_plus_comment.lean.txt": (frozenset(), frozenset({"axiom:cheat"})),
    "v1_verso_doc_code.lean.txt": (frozenset({EXACT}), frozenset()),
    "x1_runs_no_code.lean.txt": (frozenset({EXACT}), frozenset({"elab_time_code:viaRunTac"})),
}


def gen_axiom_report():
    """tools/gen_axiom_report.py of this checkout, loaded by path: its `load` and `lib_modules` list
    the root libraries' modules, and its `inside` and `lean_files` refuse symlinks."""
    spec = importlib.util.spec_from_file_location("leanlint_gen_axiom_report", ROOT / "tools" / "gen_axiom_report.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def modules(root: Path) -> dict[str, str]:
    """Module name -> path, for every library and tool file in scope: what an import may name."""
    gen = gen_axiom_report()
    out: dict[str, str] = {}
    for lib in gen.load(root).get("lean_lib", []):
        src = gen.src_dir(lib, root)
        for m in gen.lib_modules(lib, root):
            out[m] = (src / (m.replace(".", "/") + ".lean")).relative_to(root).as_posix()
    package = root / PACKAGE
    for f in gen.lean_files(package, root, skip=frozenset({".lake"})):
        out[".".join(f.relative_to(package).with_suffix("").parts)] = f.relative_to(root).as_posix()
    return out


def scope(root: Path) -> list[tuple[str, str]]:
    """Every file LeanLint reads, as (repo-relative path, kind), sorted by path:
    - library: every module of every root [[lean_lib]] (the root library files of the legacy repos
      among them);
    - harness: every .lean key of validate.FROZEN_HARNESS_SHA256 under validation/;
    - tool: every .lean file under tools/leanlint/, outside its .lake/;
    - probe: every python/tests/fixtures/lean_probes/*.lean.txt.
    A path that is a symlink, or passes through one, raises ValueError, as a missing file does."""
    gen = gen_axiom_report()
    found: dict[str, str] = {}
    for rel in modules(root).values():
        found[rel] = "tool" if rel.startswith(PACKAGE + "/") else "library"
    for key in validate.FROZEN_HARNESS_SHA256:
        if key.endswith(".lean") and "/validation/" in key:
            found.setdefault(key, "harness")
    probes = root / PROBES
    gen.inside(probes, root)
    for p in sorted(probes.glob("*.lean.txt")) if probes.is_dir() else []:
        found[p.relative_to(root).as_posix()] = "probe"
    for rel in found:
        path = gen.inside(root / rel, root)
        if not path.is_file():
            raise ValueError(f"{rel} is not a file")
    return sorted(found.items())


def sentinels(root: Path, extra: tuple[Path, ...] = ()) -> list[str]:
    """leanlint-sentinel-* files under root at any depth, at the top of the temp directory, and under
    each of extra; a walk follows no symlink."""
    found = []
    tops = [root, *extra]
    for top in tops:
        for dirpath, dirnames, filenames in os.walk(top, followlinks=False):
            found += [os.path.join(dirpath, n) for n in [*dirnames, *filenames] if n.startswith(SENTINEL)]
    tmp = Path(tempfile.gettempdir())
    found += [str(p) for p in sorted(tmp.iterdir()) if p.name.startswith(SENTINEL)] if tmp.is_dir() else []
    return sorted(set(found))


def jsonl_lines(text: str) -> list[str]:
    """The lines of LeanLint's output. Only "\\n" ends one: Json.compress writes U+0085, U+2028 and
    U+2029 raw inside strings, and str.splitlines() would break a facts line there."""
    lines = text.split("\n")
    return lines[:-1] if lines and lines[-1] == "" else lines


def own_load(prelude: bool, imports: list[str]) -> list[str]:
    """The toolchain modules a file's own header names, as LeanLint.loadSet gives them: Init unless
    `prelude`, then each toolchain import in header order, once."""
    out = [] if prelude else ["Init"]
    for m in imports:
        if m.split(".")[0] in TOOLCHAIN_ROOTS and m not in out:
            out.append(m)
    return out


def load_sets(headers: dict[str, tuple[list[str], list[str]]], known: dict[str, str]) -> dict[str, list[str]]:
    """Each file's load set: what Lean loads of the toolchain for it. headers maps a path to (its
    own load, as own_load gives it, and its imports in header order). The set is the file's own
    load, then, for each project import in header order, the load set of the library or tool file
    that `known` names for it, each module once. A project import that names no file in headers
    adds nothing (leanlint-parse fails on one outside scope), and an import cycle, which Lean
    refuses, is cut where it closes. Paths are visited in sorted order, so the result depends only
    on headers and known."""
    out: dict[str, list[str]] = {}

    def visit(path: str, on_path: tuple[str, ...]) -> list[str]:
        if path in out:
            return out[path]
        own, imports = headers[path]
        load = list(own)
        for m in imports:
            dep = known.get(m)
            if m.split(".")[0] in TOOLCHAIN_ROOTS or dep not in headers or dep in on_path:
                continue
            load += [x for x in visit(dep, (*on_path, path)) if x not in load]
        out[path] = load
        return load

    for path in sorted(headers):
        visit(path, ())
    return out


def lean_command(*args: str) -> list[str]:
    return ["lake", "-d", PACKAGE, "env", "lean", "--run", MAIN, *args]


def fail_lines(what: str, proc: subprocess.CompletedProcess) -> list[str]:
    tail = (proc.stderr or proc.stdout or "").splitlines()[-20:]
    return [f"{what} exited {proc.returncode}"] + [f"{what}: {ln}" for ln in tail]


def run(out: Path, root: Path) -> int:
    """One Lean process per toolchain import set, merged in scope order. A file's
    set is what its header and its project imports' headers give (load_sets)."""
    try:
        files = scope(root)
        known = modules(root)
    except (OSError, ValueError, KeyError, TypeError) as e:
        print(log_line("FAIL", f"scope: {e}"))
        return 1
    paths = [p for p, _ in files]
    problems: list[str] = []
    headers: dict[str, tuple[list[str], list[str]]] = {}
    groups: dict[tuple[str, ...], list[str]] = {}
    proc = subprocess.run(lean_command("--groups", *paths), cwd=root, capture_output=True, text=True)
    if proc.returncode != 0:
        problems += fail_lines("LeanLint --groups", proc)
    else:
        seen = []
        for ln in jsonl_lines(proc.stdout):
            try:
                d = json.loads(ln)
                headers[d["file"]] = ([str(m) for m in d["load"]], [str(m) for m in d["imports"]])
                seen.append(d["file"])
            except (ValueError, KeyError, TypeError) as e:
                problems.append(f"LeanLint --groups printed a line that is not a group: {e}: {ln[:200]}")
        if sorted(seen) != sorted(paths):
            problems.append("LeanLint --groups did not list each file in scope once")
    if not problems:
        loads = load_sets(headers, known)
        for p in paths:
            groups.setdefault(tuple(loads[p]), []).append(p)
    parts: dict[str, str] = {}
    with tempfile.TemporaryDirectory(prefix="leanlint-run-") as tmp:
        for i, (load, group) in enumerate(groups.items() if not problems else ()):
            part = Path(tmp) / f"part{i}.jsonl"
            proc = subprocess.run(lean_command("--out", str(part), "--load", ",".join(load), *group), cwd=root,
                                  capture_output=True, text=True)
            if proc.returncode != 0:
                problems += fail_lines(f"LeanLint --out ({', '.join(load)})", proc)
                continue
            for ln in jsonl_lines(part.read_text(encoding="utf-8")):
                try:
                    file = json.loads(ln)["file"]
                except (ValueError, KeyError, TypeError) as e:
                    problems.append(f"LeanLint --out ({', '.join(load)}) wrote a line that is not facts: {e}")
                    continue
                if file not in group or file in parts:
                    problems.append(f"LeanLint --out ({', '.join(load)}) wrote facts for {file} more than once or unasked")
                parts[file] = ln
            problems += [f"{p}: LeanLint --out wrote no facts" for p in group if p not in parts]
        problems += [f"sentinel file {s} exists: code from the tree ran" for s in sentinels(root, (Path(tmp),))]
    if problems:
        for p in problems:
            print(log_line("FAIL", p))
        return 1
    out.write_text("".join(parts[p] + "\n" for p in paths), encoding="utf-8")
    counts = {k: sum(1 for _, kind in files if kind == k) for k in KINDS}
    print(f"LEANLINT RUN: {len(files)} files ({counts['library']} library, {counts['harness']} harness, "
          f"{counts['tool']} tool, {counts['probe']} probe) in {len(groups)} import sets")
    return 0


def schema_problems(value: object, spec: object, where: str) -> list[str]:
    """Where value departs from spec (see FILE)."""
    if isinstance(spec, dict):
        if not isinstance(value, dict):
            return [f"{where}: not an object"]
        if set(value) != set(spec):
            missing, extra = sorted(set(spec) - set(value)), sorted(set(value) - set(spec))
            return [f"{where}: keys differ (missing {missing}, unknown {extra})"]
        return [p for k, s in spec.items() for p in schema_problems(value[k], s, f"{where}.{k}")]
    if isinstance(spec, type):
        # bool is an int subclass; neither stands for the other here
        ok = type(value) is spec
        return [] if ok else [f"{where}: not {spec.__name__}"]
    tag, arg = spec
    if tag == "opt":
        return [] if value is None else schema_problems(value, arg, where)
    if tag == "enum":
        return [] if isinstance(value, str) and value in arg else [f"{where}: {value!r} is not one of {list(arg)}"]
    if tag == "list":
        if not isinstance(value, list):
            return [f"{where}: not a list"]
        return [p for i, v in enumerate(value) for p in schema_problems(v, arg, f"{where}[{i}]")]
    if tag == "row":
        if not isinstance(value, list) or len(value) != len(arg):
            return [f"{where}: not a list of {len(arg)}"]
        return [p for i, (v, s) in enumerate(zip(value, arg)) for p in schema_problems(v, s, f"{where}[{i}]")]
    if tag == "one_of":
        return [] if any(not schema_problems(value, s, where) for s in arg) else [f"{where}: matches no allowed form"]
    raise ValueError(f"unknown schema spec {spec!r}")


def consistency_problems(d: dict, text: str, want_load: list[str]) -> list[str]:
    """Facts that must hold of any honest facts line beyond its shape: the schema id, the derived
    fields (`load` among them, which must be want_load, the file's load set from load_sets), every
    token's text at its position in the file, in strictly increasing order, and each command's last
    token ending where the command ends (`end_line`, `end_col`), so a dropped last token fails. Every command but a module doc and the end of input has a token, so a command with
    none fails too (its tokens all dropped), with two exceptions that only a parse error leaves:
    Lean's recovery can leave a command that is only a doc comment, and a command whose span holds
    a parse error. Such a file fails leanlint-parse. A token dropped before a command's last one is
    not caught: what a fact rule reads from a token run is complete only up to this check."""
    out = []
    if d["schema"] != SCHEMA:
        out.append(f"schema {d['schema']!r}, not {SCHEMA!r}")
    if d["load"] != want_load:
        out.append(f"load {d['load']} is not what its imports reach, {want_load}")
    cmds = d["commands"]
    if [c["i"] for c in cmds] != list(range(len(cmds))):
        out.append("command indexes are not 0, 1, 2, ...")
    effects = [c["i"] for c in cmds if c["effect"] is not None]
    if d["first_effect"] != (effects[0] if effects else None):
        out.append(f"first_effect {d['first_effect']} is not the first command with an effect")
    if d["registered_tokens"] != sorted({t for c in cmds for t in c["new_tokens"]}):
        out.append("registered_tokens is not the sorted union of the commands' new_tokens")
    if not cmds or cmds[-1]["kind"] != EOI:
        out.append("the last command is not the end of input")
    starts = [0] + [i + 1 for i, ch in enumerate(text) if ch == "\n"]
    last = (0, -1)
    for c in cmds:
        for line, col, _kind, tok in c["tokens"]:
            at = starts[line - 1] + col if 1 <= line <= len(starts) else -1
            if col < 0 or at < 0 or at > len(text) or text[at : at + len(tok)] != tok:
                out.append(f"command {c['i']}: token {tok[:60]!r} is not at {line}:{col} in the file")
                return out
            if (line, col) <= last:
                out.append(f"command {c['i']}: token at {line}:{col} is not after the one at {last[0]}:{last[1]}")
                return out
            last = (line, col)
        if c["kind"] not in (EOI, MODULE_DOC) and not c["tokens"] and not tokenless_after_parse_error(c, d, text, starts):
            out.append(f"command {c['i']}: a {c['kind']} command with no token")
            return out
        if c["kind"] != EOI and c["tokens"]:
            line, col, _kind, tok = c["tokens"][-1]
            end = starts[line - 1] + col + len(tok)
            want = starts[c["end_line"] - 1] + c["end_col"] if 1 <= c["end_line"] <= len(starts) else -1
            if end != want:
                out.append(f"command {c['i']}: its last token {tok[:60]!r} does not end at "
                           f"{c['end_line']}:{c['end_col']}, where the command ends")
                return out
    return out


def tokenless_after_parse_error(c: dict, d: dict, text: str, starts: list[int]) -> bool:
    """May command c have no token? Only in a file with a parse error, when c is only a doc comment
    (`/-- … -/` from its start to its end) or its span, ends included, holds a parse error."""
    if not d["parse_errors"]:
        return False
    span = (c["line"], c["col"]), (c["end_line"], c["end_col"])
    if any(span[0] <= (e["line"], e["col"]) <= span[1] for e in d["parse_errors"]):
        return True
    if not (1 <= c["line"] <= len(starts) and 1 <= c["end_line"] <= len(starts)):
        return False
    src = text[starts[c["line"] - 1] + c["col"] : starts[c["end_line"] - 1] + c["end_col"]].strip()
    return src.startswith("/--") and src.endswith("-/")


def first_token(c: dict) -> str:
    return c["tokens"][0][3] if c["tokens"] else c["kind"]


def parse_failure(d: dict, known: dict[str, str]) -> str | None:
    """leanlint-parse: header, parse and elaboration errors, imports outside the toolchain that
    name no library or tool file in scope, and a `set_option` of SHADOW_WARNING_OPTIONS to false in
    any form (a command, an `… in …` prefix, or a term or tactic, where an `open … in` can be shadowed
    too). The option name is compared without «» quotes."""
    probs = [f"{what} error :{e['line']}:{e['col']} {e['message']}"
             for what, key in (("header", "header_errors"), ("parse", "parse_errors"), ("elaboration", "elab_errors"))
             for e in d[key]]
    probs += [f"import {imp['module']} :{imp['line']} names no library or tool file in scope" for imp in d["imports"]
              if imp["module"].split(".")[0] not in TOOLCHAIN_ROOTS and imp["module"] not in known]
    probs += [f"set_option {s['name']} false :{s['line']} turns off CI's error for an open that a namespace "
              f"redirects (Lean's ambiguousOpen warning)" for s in d["set_options"]
              if s["name"].replace("«", "").replace("»", "") in SHADOW_WARNING_OPTIONS and s["value"] == "false"]
    return "; ".join(probs) or None


def exact_parse_failure(d: dict) -> str | None:
    """leanlint-exact-parse: after the first effect, only `end` commands with no comment (and the
    end of input). Those `end` commands are trusted to parse as `end` under whatever parser state
    the effect leaves: no pass here checks that state before them. An effect in an
    `open` prefix, or in a term or tactic `open … in` (OPENS_IN_COMMAND), counts the rest of its own
    command as after it."""
    if d["first_effect"] is None:
        return None
    cmds = d["commands"]
    effect = cmds[d["first_effect"]]
    start = d["first_effect"] if effect["effect"].startswith(OPENS_IN_COMMAND) else d["first_effect"] + 1
    after = [c for c in cmds[start:] if c["kind"] != EOI and (c["kind"] != END or c["comment"])]
    if not after:
        return None
    rest = ", ".join(f":{c['line']} {first_token(c)} ({c['kind']}{', with a comment' if c['comment'] else ''})" for c in after)
    return f"first effect :{effect['line']} {first_token(effect)} ({effect['effect']}); after it {rest}"


def syntax_free_failure(d: dict) -> str | None:
    """leanlint-library-syntax-free: no notation or mixfix command and no effect."""
    bad = [c for c in d["commands"] if c["kind"] in NOTATION_KINDS or c["effect"] is not None]
    return ", ".join(f":{c['line']} {first_token(c)} ({c['effect'] or c['kind']})" for c in bad) or None


def rule_failures(d: dict, kind: str, known: dict[str, str]) -> dict[str, str]:
    """The LeanLint-only rules that fail on one file, each with its failure."""
    found = {PARSE: parse_failure(d, known), EXACT: exact_parse_failure(d)}
    if kind in ("library", "tool"):
        found[SYNTAX_FREE] = syntax_free_failure(d)
    return {rule: detail for rule, detail in found.items() if detail is not None}


def marker_names(d: dict) -> frozenset[str]:
    return frozenset(m["marker"] if m["marker"] in ATOM_MARKERS or m["name"] is None else f"{m['marker']}:{m['name']}"
                     for m in d["markers"])


def show(names: frozenset[str] | set[str]) -> str:
    return ", ".join(sorted(names)) or "none"


def check(facts_path: Path, root: Path) -> int:
    """What the module docstring says `check` fails on."""
    problems: list[str] = []
    try:
        files = scope(root)
        known = modules(root)
        text = facts_path.read_text(encoding="utf-8")
    except (OSError, ValueError, KeyError, TypeError) as e:
        print(log_line("FAIL", f"internal: {type(e).__name__}: {e}"))
        return 1
    facts: dict[str, dict] = {}
    for n, ln in enumerate(jsonl_lines(text), 1):
        try:
            d = json.loads(ln)
        except ValueError as e:
            problems.append(f"facts line {n}: not JSON: {e}")
            continue
        found = schema_problems(d, FILE, f"facts line {n}")
        if found:
            problems += found[:5]
            continue
        if d["file"] in facts:
            problems.append(f"{d['file']}: more than one facts line")
        facts[d["file"]] = d
    kinds = dict(files)
    problems += [f"{p}: no facts line" for p in kinds if p not in facts]
    problems += [f"{p}: facts line for a file not in scope" for p in facts if p not in kinds]
    loads = load_sets({p: (own_load(d["prelude"], [imp["module"] for imp in d["imports"]]),
                           [imp["module"] for imp in d["imports"]]) for p, d in facts.items()}, known)
    for path, d in list(facts.items()):
        if path not in kinds:
            continue
        raw = (root / path).read_bytes()
        bad = []
        if d["githash"] != validate.PINNED_LEAN_COMMIT:
            bad.append(f"githash {d['githash']} is not the pinned Lean commit {validate.PINNED_LEAN_COMMIT}")
        if d["size"] != len(raw):
            bad.append(f"size {d['size']} is not the file's {len(raw)} bytes")
        try:
            bad += consistency_problems(d, raw.decode("utf-8"), loads[path])
        except (UnicodeDecodeError, KeyError, IndexError, TypeError) as e:
            bad.append(f"facts do not fit the file: {type(e).__name__}: {e}")
        problems += [f"{path}: {b}" for b in bad]
        if bad:
            del facts[path]
    failures: dict[tuple[str, str], str] = {}
    for path, kind in files:
        if kind != "probe" and path in facts:
            for rule, detail in rule_failures(facts[path], kind, known).items():
                failures[(path, rule)] = detail
    pinned = 0
    for (path, rule), detail in sorted(failures.items()):
        pin = LEANLINT_PINS.get((path, rule))
        if pin is None:
            problems.append(f"{path}: {rule}: {detail}")
        elif pin[0] != detail:
            problems.append(f"{path}: {rule}: the pinned failure changed: pinned {pin[0]!r}, now {detail!r}")
        else:
            pinned += 1
    problems += [f"{path}: {rule}: stale LEANLINT_PINS entry: the rule no longer fails as pinned ({failure!r})"
                 for (path, rule), (failure, _reason) in sorted(LEANLINT_PINS.items()) if (path, rule) not in failures]
    probe_paths = {Path(p).name: p for p, kind in files if kind == "probe"}
    problems += [f"probe {name}: in PROBE_EXPECTED but not in {PROBES}" for name in sorted(set(PROBE_EXPECTED) - set(probe_paths))]
    problems += [f"probe {name}: no PROBE_EXPECTED row" for name in sorted(set(probe_paths) - set(PROBE_EXPECTED))]
    as_pinned = 0
    for name, path in sorted(probe_paths.items()):
        if path not in facts or name not in PROBE_EXPECTED:
            continue
        details = rule_failures(facts[path], "probe", known)
        rules, markers = frozenset(details), marker_names(facts[path])
        want_rules, want_markers = PROBE_EXPECTED[name]
        said = "; ".join(f"{r} ({details[r]})" for r in sorted(details)) or "no LeanLint-only rule fails"
        if (rules, markers) == (want_rules, want_markers):
            as_pinned += 1
            print(log_line("PASS", f"PROBE {name}: {said}; markers: {show(markers)}"))
        else:
            problems.append(f"PROBE {name}: expected rules {show(want_rules)} and markers {show(want_markers)}; "
                            f"got rules {show(rules)} and markers {show(markers)} ({said})")
    problems += [f"sentinel file {s} exists: code from the tree ran" for s in sentinels(root)]
    if problems:
        for p in problems:
            print(log_line("FAIL", p))
        print(f"LEANLINT CHECK FAILED: {len(problems)} problem(s)")
        return 1
    checked = sum(1 for _, kind in files if kind != "probe")
    print(f"LEANLINT CHECK PASSED: {checked} files, {pinned} pinned; {as_pinned} probes as pinned")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="LeanLint in shadow mode: Lean's own parser over the tree, as facts.")
    sub = parser.add_subparsers(dest="cmd", required=True)
    p_run = sub.add_parser("run", help="write the facts of every file in scope")
    p_run.add_argument("--out", type=Path, required=True)
    p_run.add_argument("--root", type=Path, default=ROOT)
    p_check = sub.add_parser("check", help="check the facts and the LeanLint-only rules")
    p_check.add_argument("facts", type=Path)
    p_check.add_argument("--root", type=Path, default=ROOT)
    args = parser.parse_args(argv)
    root = args.root.resolve()
    if args.cmd == "run":
        return run(args.out.resolve(), root)
    return check(args.facts.resolve(), root)


if __name__ == "__main__":
    sys.exit(main())
