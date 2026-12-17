#!/usr/bin/env python3
"""Every file of this tree is the file PROVENANCE.json lists.

    python3 -I -B tools/check_provenance.py     from anywhere; it reads the tree it is in

PROVENANCE.json gives, for every file of the tree but itself, a kind and the sha256 of the
file's bytes. This fails when a listed file is missing, is a symbolic link or has other bytes,
and when the tree holds a file that is not listed.

"The tree" is every file under the root outside the folders that .gitignore names (.lake, .venv,
__pycache__, .pytest_cache) and outside .git, without files named .env, .DS_Store or .git. A
symbolic link counts as a file, whatever it points to, unless it has one of those three file
names, or has one of those folder names and points to a folder; no link is followed. When the root is the top of a git checkout, every file
`git ls-files` prints is part of the tree as well, wherever it is, and a listed file that git
does not track fails. A .git at the root with no list from git fails too.

What it passes over is therefore whatever a folder of one of those names holds, at any depth
(FormalCore/__pycache__/X.lean as much as a .pyc), and any file of those three names. The checks
that follow use some of it: with `uv run` or PYTHON=.venv/bin/python the interpreter is .venv's,
and Python loads a .pyc under __pycache__ in place of the listed source beside it, under -B
too. A pass says nothing about what those folders hold. A fresh checkout has none of the four
that .gitignore names.

It checks that the files are the ones listed. It does not check what PROVENANCE.json says of
them: a kind is the export's statement, and nothing here can compare a file with the private
commit it came from. Stdlib only.
"""

import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RECORD = "PROVENANCE.json"
SKIP_DIRS = {".git", ".lake", ".venv", "__pycache__", ".pytest_cache"}
SKIP_FILES = {".env", ".DS_Store", ".git"}    # .git is a file in a linked worktree
KINDS = {"copied", "derived", "sanitized", "authored", "generated"}


def git_files() -> list[str] | None:
    """The tracked files, or None when ROOT is not the top of a git checkout."""
    try:
        top = subprocess.run(["git", "-C", str(ROOT), "rev-parse", "--show-toplevel"],
                             capture_output=True, text=True, timeout=60)
        if top.returncode != 0 or Path(top.stdout.strip()).resolve() != ROOT:
            return None
        listed = subprocess.run(["git", "-C", str(ROOT), "ls-files", "-z"],
                                capture_output=True, timeout=60)
    except (OSError, subprocess.TimeoutExpired):
        return None
    if listed.returncode != 0:
        return None
    return sorted(os.fsdecode(p) for p in listed.stdout.split(b"\0") if p)


def walked_files() -> list[str]:
    """Every file under ROOT outside SKIP_DIRS, and every symbolic link to a folder that has no
    SKIP_DIRS or SKIP_FILES name: the walk lists such a link among the folders and does not enter it. A folder
    the walk cannot list raises, rather than hiding its files."""
    def refuse(exc: OSError) -> None:
        raise exc

    found = []
    for dirpath, dirnames, filenames in os.walk(ROOT, followlinks=False, onerror=refuse):
        dirnames[:] = [d for d in dirnames if d not in SKIP_DIRS]
        links = [d for d in dirnames if os.path.islink(os.path.join(dirpath, d))]
        for name in [*filenames, *links]:
            if name in SKIP_FILES:
                continue
            found.append((Path(dirpath) / name).relative_to(ROOT).as_posix())
    return sorted(found)


def inert(text: str) -> str:
    """One printable ASCII line that a CI log cannot read as a command."""
    return "".join(c if c.isascii() and c.isprintable() and c != "\\"
                   else c.encode("unicode_escape", "backslashreplace").decode("ascii") for c in text).replace("##[", "#\\x23[")


def main() -> int:
    try:
        record = json.loads((ROOT / RECORD).read_text(encoding="utf-8"))
        listed = record["files"]
        if not isinstance(listed, dict) or not listed:
            raise ValueError("no files")
    except (OSError, ValueError, KeyError, TypeError, RecursionError) as e:
        print("PROVENANCE CHECK FAILED: " + inert(f"{RECORD} could not be read: {type(e).__name__}: {e}"))
        return 1
    tracked = git_files()
    try:
        walked = walked_files()
    except OSError as e:
        print("PROVENANCE CHECK FAILED: " + inert(f"a folder could not be listed: {type(e).__name__}: {e}"))
        return 1
    source = "a walk of the folder" if tracked is None else "a walk of the folder and git ls-files"
    present = sorted(set(walked) | set(tracked or []))
    held = walked if tracked is None else tracked    # where a listed file has to be
    where = "the files of the walk" if tracked is None else "the files git tracks"
    problems = []
    if os.path.islink(ROOT / RECORD):
        problems.append(f"{RECORD}: a symbolic link")
    if tracked is None and os.path.lexists(ROOT / ".git"):
        problems.append(".git is here, and git did not list the tracked files")
    for path in sorted(listed):
        meta = listed[path]
        file = ROOT / path
        if (not isinstance(meta, dict) or not isinstance(meta.get("kind"), str) or meta["kind"] not in KINDS
                or not isinstance(meta.get("sha256"), str)):
            problems.append(f"{path}: its entry has no kind or no sha256")
        elif Path(path).is_absolute() or ".." in Path(path).parts:
            problems.append(f"{path}: not a path inside the tree")
        elif os.path.islink(file) or any(os.path.islink(p) for p in file.parents if ROOT in p.parents):
            problems.append(f"{path}: a symbolic link, or under one")
        elif not os.path.isfile(file):
            problems.append(f"{path}: listed, and not in the tree")
        else:
            try:
                same = hashlib.sha256(file.read_bytes()).hexdigest() == meta["sha256"]
            except OSError as e:
                problems.append(f"{path}: could not be read: {type(e).__name__}")
                continue
            if not same:
                problems.append(f"{path}: its bytes are not the ones listed")
    problems += [f"{path}: in the tree, and not listed" for path in present if path not in listed and path != RECORD]
    problems += [f"{path}: listed, and not among {where}" for path in sorted(listed)
                 if path not in held and os.path.isfile(ROOT / path)]
    if RECORD not in held:
        problems.append(f"{RECORD}: not among {where}")
    if problems:
        for p in problems[:50]:
            print("FAIL " + inert(p))
        print(f"PROVENANCE CHECK FAILED: {len(problems)} problem(s)")
        return 1
    print(f"PROVENANCE CHECK PASSED: {len(listed)} files as listed, and no other ({source})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
