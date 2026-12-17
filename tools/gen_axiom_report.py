#!/usr/bin/env python3
# Public subset: cut down from the private repository's file of the same path.
# Changed: UNMANIFESTED_CASES is empty; no other code.
"""Regenerate the generated parts of tools/AxiomReport.lean:
- the import list and `reportLibs`, from lakefile.toml;
- `headlines` and `citations`, from docs/headlines.toml (ADR 0004): every headline theorem, and
  every theorem a headline note cites.

It first validates docs/headlines.toml (load_headlines) and fails on any schema error: an
unknown or duplicate case id, a manifest case with no entry, an unknown key, a role or scope
outside its set, a malformed or duplicate name, or a note that cites no theorem.

With --check it rewrites nothing and fails if any of these hold:
- the committed AxiomReport.lean differs from what this script would generate;
- `defaultTargets` is not exactly the set of declared libraries, so `lake build` would skip one;
- any .lean file in the repository (outside the excluded trees) belongs to no library, so it
  would be audited and replayed by nobody, even if a library imports it.

With --root DIR it reads every file above from DIR instead of this script's checkout, as text
only, so the script of one checkout can check another tree. It executes
nothing, and it never leaves the tree: every directory walk is os.walk(followlinks=False), and
every symlink a walk meets fails, whatever its name or target, a dangling one too, as does a
symlink on the way to a file it reads; a srcDir must be relative, must have no part that starts
with "." (unless it is "." itself) and no "..", and must resolve inside the tree; the package-level
srcDir must be "." or absent, since Lake joins it in front of every library's srcDir; and every
module name and glob in lakefile.toml must be a Lean name. These checks apply without --root too,
with one exception. In the default mode, on the script's own checkout, the orphan scan passes over
these symlinks instead of refusing them:
- one named .lake or .venv (LINKABLE) at any depth, legacy/<repo>/.lake included;
- any other one inside a real directory so named below the top, unless the walk lists it as a
  .lean file (a link named *.lean to a file, or a dangling one; the scan refuses that one);
- one named .git (in EXCLUDED_TOP) at the top.
No walk enters such a link, so nothing behind it is read, and a developer may link a build or
environment directory or hold links in a real one. A library's glob walk still refuses every
symlink, a link named .lake inside a library's directory included, since Lake's glob follows it. A
file the script reads through a symlink still fails, so a symlinked tools/ fails too. An explicit
--root refuses all of these. Neither mode's orphan scan enters a real top-level .lake, .venv, .git
or tools directory, so it meets no link inside one (.venv/bin/python, say).
Every line it prints starts with FAIL and goes through
python/formal_core/workflow_log.py, so no name from the tree can act as a workflow command.

Run it after adding a module, a library or a headline. CI runs it with --check.
"""
from __future__ import annotations

import argparse
import os
import pathlib
import re
import sys
import tomllib

ROOT = pathlib.Path(__file__).resolve().parent.parent
# This checkout's log-line helper (-I keeps the script directory off sys.path).
sys.path.insert(0, str(ROOT / "python"))
from formal_core.workflow_log import line as log_line  # noqa: E402

# Top-level directories that never hold library modules.
EXCLUDED_TOP = {".lake", ".venv", ".git", "tools"}
# Lake's and uv's build and environment directories (found in earlier reviews). The default mode's orphan scan passes over a symlink with one of these names at
# any depth, and any other symlink inside a real directory so named below the top, unless the walk
# lists it as a .lean file (a link named *.lean to a file, or a dangling one; the scan refuses that
# one). Neither mode's orphan scan enters a real top-level .lake, .venv, .git or tools directory, so
# it meets no link inside one (.venv/bin/python, say).
# No library module can lie at or below one: os.walk(followlinks=False) never enters a link; src_dir
# refuses a srcDir with a part that starts with "." (an earlier review); load refuses a package-level
# srcDir other than "." (an earlier review); and a library's glob walk refuses every symlink in both
# modes, since Lake's glob follows a linked directory and enters a dot-named one.
LINKABLE = frozenset({".lake", ".venv"})
# Directories directly under a library's srcDir that hold case packets and audit scripts.
NON_LIBRARY_DIRS = {"cases", "validation"}

HEADLINES = ROOT / "docs" / "headlines.toml"
# What a malformed input raises here; main reports each as a FAIL line, never a traceback.
INPUT_ERRORS = (OSError, ValueError, TypeError, AttributeError, KeyError)
# The private repository lists here cases that have headlines and no manifest. None of them
# is in this tree, so the list is empty.
UNMANIFESTED_CASES = ()
ROLES = ("legacy", "instance", "negative")
SCOPES = ("general", "default")
CASE_KEYS = {"id", "headline"}
HEADLINE_KEYS = {"name", "role", "scope", "note"}
# The short case id at the start of a manifest's [case].id, e.g. "gsai-01".
CASE_ID_RE = re.compile(r"([a-z]+-[0-9]{2})-")
# A fully qualified Lean name that is safe to splice into AxiomReport.lean as `Name.
LEAN_NAME_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)+")
# A module name in lakefile.toml (a library name, a root, or a glob without its .* or .+): it
# becomes a path under the srcDir, so it must not be able to name anything else.
MODULE_NAME_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
# A theorem a note cites: a backticked, fully qualified name in one of this package's libraries.
CITATION_RE = re.compile(r"`(Formal[A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)+)`")


def inside(path: pathlib.Path, root: pathlib.Path) -> pathlib.Path:
    """path, after checking that no component below root on it is a symlink and that it resolves
    inside root, so a tree given by --root is read only inside itself."""
    cur = root
    for part in path.relative_to(root).parts:
        cur = cur / part
        if cur.is_symlink():
            raise ValueError(f"{cur.relative_to(root).as_posix()} is a symlink; refused")
    if not path.resolve().is_relative_to(root.resolve()):
        raise ValueError(f"{path.relative_to(root).as_posix()} lies outside the repository")
    return path


def read_text(path: pathlib.Path, root: pathlib.Path = ROOT) -> str:
    """The text of a file inside root (see inside)."""
    return inside(path, root).read_text()


def walk_error(exc: OSError) -> None:
    """os.walk's onerror: a directory the walk cannot list fails, rather than hiding its files."""
    raise exc


def lean_files(top: pathlib.Path, root: pathlib.Path, skip: frozenset[str] = frozenset(),
               refuse_skipped: bool = True) -> list[pathlib.Path]:
    """Every .lean file under top, sorted, walked with os.walk(followlinks=False). Entries named in
    skip directly under top are not entered. Every symlink the walk lists fails (ValueError),
    whatever its name or target and whether or not it resolves: a link that dangles here may
    resolve in another checkout of the same commit (an absolute one into the runner's workspace,
    say), where Lake could follow it. So no .lean file can hide behind a link and the walk never
    leaves root. With refuse_skipped false (the default mode's orphan scan, on this script's own
    checkout), a symlink named in skip directly under top, or named in LINKABLE or lying in a
    directory below one so named, is passed over: the walk does not enter it, so nothing behind it
    is read, and a developer's checkout may link its .lake or .venv, or hold links in a real one.
    --root refuses those too. A .lean file is still read only through inside(), which refuses a
    symlink, so a link the walk lists as a .lean file (named *.lean, to a file or dangling) fails
    even there; a real directory named in skip directly under top is not entered in either mode."""
    inside(top, root)
    found = []
    for dirpath, dirnames, filenames in os.walk(top, followlinks=False, onerror=walk_error):
        here = pathlib.Path(dirpath)
        below = not refuse_skipped and any(part in LINKABLE for part in here.relative_to(root).parts)
        pruned = frozenset() if refuse_skipped else LINKABLE | (skip if here == top else frozenset())
        for name in [*dirnames, *filenames]:
            if not below and name not in pruned and (here / name).is_symlink():
                raise ValueError(f"{(here / name).relative_to(root).as_posix()} is a symlink; refused")
        if here == top:
            dirnames[:] = [d for d in dirnames if d not in skip]
        found += [inside(here / f, root) for f in filenames if f.endswith(".lean")]
    return sorted(found)


def module_name(value: object, what: str) -> str:
    """value, which lakefile.toml gives as a module name, after checking that it is one."""
    if not isinstance(value, str) or not MODULE_NAME_RE.fullmatch(value):
        raise ValueError(f"{what} {value!r} is not a Lean module name")
    return value


def name_list(lib: dict, key: str) -> list[str] | None:
    """A library's roots or globs: absent, or a list of strings."""
    value = lib.get(key)
    if value is not None and (not isinstance(value, list) or not all(isinstance(v, str) for v in value)):
        raise ValueError(f"{key} of {lib.get('name')!r} is not a list of strings")
    return value


def load(root: pathlib.Path = ROOT) -> dict:
    """root's lakefile.toml. A package-level srcDir other than "." fails, in both modes: Lake joins
    it in front of every library's srcDir, which src_dir would not see (an earlier review:
    srcDir ".lake/shadow" moved every library below a directory no walk enters)."""
    data = tomllib.loads(read_text(root / "lakefile.toml", root))
    if data.get("srcDir", ".") != ".":
        raise ValueError(f"package srcDir {data.get('srcDir')!r} must be '.' or absent: Lake joins it in front of "
                         "every library's srcDir")
    return data


def src_dir(lib: dict, root: pathlib.Path = ROOT) -> pathlib.Path:
    """A library's srcDir: a relative path with no part that starts with "." (unless the srcDir is
    "." itself, the default) and no "..", with no symlink on it, resolving inside root. So no
    library's modules lie at or below a directory in LINKABLE (an earlier review: srcDir
    "Extra/.venv" let the default mode pass over a linked module directory)."""
    raw = lib.get("srcDir", ".")
    if (not isinstance(raw, str) or not raw or pathlib.PurePosixPath(raw).is_absolute() or "\\" in raw
            or (raw != "." and any(part.startswith(".") for part in raw.split("/"))) or ".." in raw):
        raise ValueError(f"srcDir {raw!r} of {lib.get('name')!r} must be a relative path with no part that starts "
                         "with '.' (other than '.' alone) and no '..'")
    try:
        return inside(root / raw, root)
    except ValueError as e:
        raise ValueError(f"srcDir {raw!r} of {lib.get('name')!r}: {e}") from None


def lib_modules(lib: dict, root: pathlib.Path = ROOT) -> set[str]:
    """Modules Lake builds for this library. Glob semantics follow Lake 4.34.1
    (Lake/Config/Glob.lean): "X" is X alone, "X.*" is X and all its submodules,
    and "X.+" is the submodules of X only. A glob's walk refuses every symlink in both modes:
    Lake's (Lean.forEachModuleInDir) follows a linked directory and enters every directory, a
    dot-named one too, so a link there, even one named .lake, could hold modules Lake builds and
    this script would not list (an earlier review)."""
    src = src_dir(lib, root)
    roots = name_list(lib, "roots")
    globs = name_list(lib, "globs")
    if roots is None:
        roots = [lib.get("name")]  # Lake's default, also applied when globs are given
    mods: set[str] = {module_name(r, "root") for r in roots}
    for g in globs or []:
        if g.endswith(".*") or g.endswith(".+"):
            base = module_name(g[:-2], "glob")
            if g.endswith(".*"):
                mods.add(base)
            top = src / base.replace(".", "/")
            for f in lean_files(top, root) if top.exists() or top.is_symlink() else []:
                mods.add(module_name(".".join(f.relative_to(src).with_suffix("").parts), "module file"))
        else:
            mods.add(module_name(g, "glob"))
    return mods


def modules(data: dict | None = None, root: pathlib.Path = ROOT) -> list[str]:
    data = data or load(root)
    out: set[str] = set()
    for lib in data.get("lean_lib", []):
        out |= lib_modules(lib, root)
    return sorted(out)


def orphan_files(data: dict, root: pathlib.Path = ROOT, refuse_skipped: bool = True) -> list[str]:
    """Every .lean file in the repository must be a module some library builds, except:
    - files under a top-level directory in EXCLUDED_TOP;
    - case packets and audit scripts directly under a library's srcDir (NON_LIBRARY_DIRS).

    This scans the filesystem independently of the module enumeration above. A file that
    the enumeration misses is reported, not silently trusted. refuse_skipped is lean_files'."""
    srcs = {src_dir(lib, root).resolve() for lib in data.get("lean_lib", [])}
    built: set[pathlib.Path] = set()
    for lib in data.get("lean_lib", []):
        src = src_dir(lib, root)
        for m in lib_modules(lib, root):
            built.add((src / (m.replace(".", "/") + ".lean")).resolve())
    orphans = []
    for f in lean_files(root, root, skip=frozenset(EXCLUDED_TOP), refuse_skipped=refuse_skipped):
        rel = f.relative_to(root)
        fr = f.resolve()
        owners = [s for s in srcs if s in fr.parents]
        if owners:
            owner = max(owners, key=lambda s: len(s.parts))
            if fr.relative_to(owner).parts[0] in NON_LIBRARY_DIRS:
                continue
        if fr not in built:
            orphans.append(rel.as_posix())
    return sorted(orphans)


def manifest_paths(root: pathlib.Path = ROOT) -> list[pathlib.Path]:
    """Every legacy/*/cases/*/manifest.toml, sorted. A symlinked legacy/, repo, cases/ or case
    directory fails before it is listed (ValueError), as read_text refuses a symlinked manifest."""
    legacy = root / "legacy"
    paths = []
    for repo in sorted(inside(legacy, root).iterdir()) if legacy.is_dir() else []:
        cases = repo / "cases"
        if not inside(repo, root).is_dir() or not inside(cases, root).is_dir():
            continue
        paths += [inside(case, root) / "manifest.toml" for case in sorted(cases.iterdir())]
    return [p for p in paths if p.exists() or p.is_symlink()]


def manifest_case_ids(root: pathlib.Path = ROOT) -> list[str]:
    """The short case id of every legacy manifest, e.g. "gsai-01"."""
    ids = []
    for path in manifest_paths(root):
        full = tomllib.loads(read_text(path, root))["case"]["id"]
        m = CASE_ID_RE.match(full)
        if m is None:
            raise ValueError(f"{path.relative_to(root)}: case id {full!r} has no short id")
        ids.append(m.group(1))
    return ids


def load_headlines(path: pathlib.Path = HEADLINES, manifest_ids: list[str] | None = None, root: pathlib.Path | None = None) -> list[dict]:
    """docs/headlines.toml as a list of cases, each {"id", "headline": [...]}, in file order.
    Raises ValueError listing every schema error. With root, path must lie inside it and the
    manifests are root's."""
    data = tomllib.loads(path.read_text() if root is None else read_text(path, root))
    manifest_ids = manifest_case_ids(root or ROOT) if manifest_ids is None else manifest_ids
    known = set(manifest_ids) | set(UNMANIFESTED_CASES)
    errors: list[str] = []
    if set(data) != {"case"} or not isinstance(data["case"], list):
        errors.append(f"top-level keys must be exactly [[case]] tables, got {sorted(data)}")
        raise ValueError("\n".join(errors))
    seen_ids: set[str] = set()
    seen_names: set[str] = set()
    for i, case in enumerate(data["case"]):
        where = f"case {i + 1}"
        if extra := set(case) - CASE_KEYS:
            errors.append(f"{where}: unknown keys {sorted(extra)}")
        cid = case.get("id")
        if not isinstance(cid, str) or cid not in known:
            errors.append(f"{where}: unknown case id {cid!r}")
        elif cid in seen_ids:
            errors.append(f"{where}: duplicate case id {cid!r}")
        else:
            seen_ids.add(cid)
            where = cid
        heads = case.get("headline")
        if not isinstance(heads, list) or not heads:
            errors.append(f"{where}: needs at least one [[case.headline]]")
            continue
        for j, h in enumerate(heads):
            at = f"{where} headline {j + 1}"
            if extra := set(h) - HEADLINE_KEYS:
                errors.append(f"{at}: unknown keys {sorted(extra)}")
            name = h.get("name")
            if not isinstance(name, str) or not LEAN_NAME_RE.fullmatch(name):
                errors.append(f"{at}: name {name!r} is not a fully qualified Lean name")
            elif name in seen_names:
                errors.append(f"{at}: duplicate name {name}")
            else:
                seen_names.add(name)
            if h.get("role") not in ROLES:
                errors.append(f"{at}: role {h.get('role')!r} is not one of {', '.join(ROLES)}")
            if "scope" in h and h["scope"] not in SCOPES:
                errors.append(f"{at}: scope {h['scope']!r} is not one of {', '.join(SCOPES)}")
            if "note" in h:
                note = h["note"]
                if not isinstance(note, str) or not note.strip() or "\n" in note:
                    errors.append(f"{at}: note must be a non-empty single line")
                elif not CITATION_RE.search(note):
                    errors.append(f"{at}: note cites no theorem (a backticked Formal* name)")
    for cid in sorted(known - seen_ids):
        errors.append(f"case id {cid} has no [[case]] entry")
    if errors:
        raise ValueError("\n".join(errors))
    return data["case"]


def citations(cases: list[dict]) -> list[str]:
    """Every theorem the notes cite, sorted."""
    return sorted({c for case in cases for h in case["headline"] for c in CITATION_RE.findall(h.get("note", ""))})


def report_libs_block(mods: list[str]) -> str:
    roots = sorted({m.split(".")[0] for m in mods})
    names = ", ".join(f"`{r}" for r in roots)
    return f"def reportLibs : List Name :=\n  [{names}]\n"


def name_list_block(def_name: str, names: list[str]) -> str:
    body = ",\n   ".join(f"`{n}" for n in names)
    return f"def {def_name} : List Name :=\n  [{body}]\n"


def replace_block(text: str, def_name: str, block: str) -> str:
    """Replace the one `def <def_name> : List Name := [...]` block in text. The block must end the
    command: its `]` is followed by a blank line and a column-0 docstring or `def`, so nothing can
    continue the list (`|>.filter ...`) past what --check compares."""
    pattern = rf"def {def_name} : List Name :=\n  \[[^\]]*\]\n(?=\n(?:/--|def ))"
    new, n = re.subn(pattern, lambda _: block, text)
    if n != 1:
        raise ValueError(f"tools/AxiomReport.lean must hold exactly one `def {def_name}` block, followed by "
                         f"a blank line and a docstring or def; found {n}")
    return new


def render(text: str, mods: list[str], cases: list[dict]) -> str:
    head, sep, rest = text.partition("\n/-!")
    new_head = "import Lean\n" + "\n".join(f"import {m}" for m in mods) + "\n"
    rest = replace_block(rest, "reportLibs", report_libs_block(mods))
    rest = replace_block(rest, "headlines", name_list_block("headlines", [h["name"] for c in cases for h in c["headline"]]))
    rest = replace_block(rest, "citations", name_list_block("citations", citations(cases)))
    return new_head + sep + rest


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Regenerate the generated parts of tools/AxiomReport.lean, or check them.")
    parser.add_argument("--check", action="store_true", help="rewrite nothing; fail if anything is stale or unbuilt")
    parser.add_argument("--root", type=pathlib.Path, help="the repository to read (default: the one holding this script)")
    args = parser.parse_args(argv)
    try:
        # An explicit --root, even this checkout, also refuses a symlinked .lake or .venv.
        return generate((args.root or ROOT).resolve(), args.check, refuse_skipped=args.root is not None)
    except Exception as e:  # noqa: BLE001 - even a crash prints the tree's names inert
        print(log_line("FAIL", f"internal: {type(e).__name__}: {e}"))
        return 1


def generate(root: pathlib.Path, check: bool, refuse_skipped: bool = True) -> int:
    """Rewrite root's AxiomReport.lean, or with check compare it and run the other checks; print
    every failure as a FAIL line and return 1 on any. refuse_skipped is the orphan scan's (lean_files)."""
    try:
        data = load(root)
        mods = modules(data, root)
    except INPUT_ERRORS as e:
        print(log_line("FAIL", f"lakefile.toml: {e}"))
        return 1
    try:
        cases = load_headlines(root / "docs" / "headlines.toml", root=root)
    except INPUT_ERRORS as e:
        for msg in str(e).splitlines() or [""]:
            print(log_line("FAIL", f"docs/headlines.toml: {msg}"))
        return 1
    path = root / "tools" / "AxiomReport.lean"
    try:
        text = read_text(path, root)
        new = render(text, mods, cases)
    except INPUT_ERRORS as e:
        print(log_line("FAIL", f"tools/AxiomReport.lean: {e}"))
        return 1
    if not check:
        path.write_text(new)
        return 0
    failures = []
    if new != text:
        failures.append("tools/AxiomReport.lean is stale; run tools/gen_axiom_report.py")
    try:
        declared = [lib["name"] for lib in data.get("lean_lib", [])]
        targets = data.get("defaultTargets", [])
        if sorted(targets) != sorted(declared):
            failures.append(f"defaultTargets {sorted(targets)} != libraries {sorted(declared)}")
    except INPUT_ERRORS as e:
        failures.append(f"lakefile.toml: defaultTargets: {type(e).__name__}: {e}")
    try:
        failures += [f"{f} belongs to no library" for f in orphan_files(data, root, refuse_skipped)]
    except INPUT_ERRORS as e:
        failures.append(f"orphan scan: {e}")
    for msg in failures:
        print(log_line("FAIL", msg))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
