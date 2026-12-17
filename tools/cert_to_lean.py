#!/usr/bin/env python3
"""Write each decided certificate.json as a Lean module, check the committed modules, and show that
Lean's check refutes changed certificates (ADR 0006).

    python3 -I -B tools/cert_to_lean.py --write
    python3 -I -B tools/cert_to_lean.py --check
    python3 -I -B tools/cert_to_lean.py --emit CASE JSON OUT [--namespace NS]
    python3 -I -B tools/cert_to_lean.py --check-terms
    python3 -I -B tools/cert_to_lean.py --self-test

The emitter is python/formal_core/cert_lean.py; its table, DECIDED_CERTIFICATES, lists the cases.

--check pins each module's bytes. The bytes do not fix
what Lean elaborates them to: a syntax extension in the module's import closure (a `macro_rules`
on `nat_lit`, on a name or on a whole theorem, a `notation`) rewrites them first, and a declaration
whose name has an inner `_root_` component (`FormalInstances._root_.Int.ofNat`) captures a
`_root_.`-anchored name written inside a namespace below that prefix. The emitter's `_root_.` names
and `nat_lit`s defeat only lookalikes in a namespace below the generated one and `OfNat` instances.
--check-terms reads the elaborated terms and their axioms instead. Whether the proofs type-check is
the kernel replay's: a closure macro can wrap a theorem in `set_option debug.skipKernelTC true`,
which the build, --check-terms and the axiom report all pass, and CI's leanchecker step, which
replays every library module's declarations through the kernel, the generated modules among them,
refutes it (measured).

--write rewrites every table entry's module (FormalInstances/Certificates/<Case>.lean) from its
committed certificate.json.

--check rewrites nothing. It fails, with one FAIL line each, on a module that differs from its
emission (naming the first differing line), a missing module, a certificate the emitter rejects,
and any other entry under FormalInstances/Certificates/ at any depth, a subdirectory or a symlink
included: a stray file there is a literal no rule regenerates. The walk follows no link. CI's
python job runs it.

--emit writes any JSON for a case (its short id or table key) to any path, with an optional
namespace, so a scratch copy can build a changed certificate.

--check-terms (CI's lean job, after `lake build --wfail`) runs `lake env lean --run
tools/CertTerms.lean` on every table module. That script imports only Lean, loads each module with
`importModules` at run time and prints, in a canonical form it defines, the elaborated value of
`certificate` and `nextStates`, the types of `certificate_checks`, the headline
`certificate_decided` and `certificate_states_safe`, and the axioms of all five (`collectAxioms`).
It elaborates no syntax of the modules' closure, so a macro or a name there cannot change what it
reads, while tools/AxiomReport.lean, which elaborates its own code with the closure's syntax in
scope, can be made to drop an axiom from its gate and its record. The output must equal
cert_lean.expected_terms: the literal and `nextStates` derived from the committed certificate.json,
the theorems' types from the table (`checks_type`, `headline_type`, `safe_type`), and exactly the
axioms of cert_lean.TERM_AXIOMS. It fails, exit 1, with one FAIL line per difference, naming the
constant and the first differing character. It does not see what the constants the theorems name
are defined as (review reads those; ADR 0006), nor whether the proofs type-check (leanchecker).

--self-test runs `lake env lean` (cwd at the repository root, after `lake build`) on files in a
temporary directory outside the tree, one run per variant, each in its own namespace
CertSelfTest.<Case>.<variant> except the term controls (below). First a printer test, then per
case two controls, fourteen mutants that `decide` must refute, and four attacks that the term check
must refute:
- printer: `lake env lean --run tools/CertTerms.lean --printer-test`. The canonical printer must
  print apart each of its PRINTER_PAIRS pairs of different terms, which printed alike before every
  node kind but an application, a `Nat` literal and a bound variable was printed behind `(@`: a
  constant named `Sort`, `proj`, `fun`, `pi`, `fvar`, `mvar`, `x.y` or `5` against the node or the
  string literal it imitated, two level metavariables, and a constant named `@Sort`.
- control: the committed certificate, emitted. It must build with no error and no warning.
- unless_reversed: the committed certificate, then a Lean-built certificate with the steps reversed
  and every column recomputed from the pin. It is a different certificate and the gate's own run
  from the pinned s0, so it must build: the "unless" half of the done criterion, "a permuted and
  renumbered certificate fails unless it is itself the gate's run from the pinned s0".
- the five order probes of validate.order_probes (reorder_rows, reorder_keep_init, reorder_mid,
  reorder_last, initial_state_tamper), emitted.
- five column probes, one cell of the committed certificate changed each, with k = n // 2 and +1 on
  the value's first field in the JSON's key order: state_only (row k's state; row k - 1's next state
  unchanged), next_only (row k's next state; row k + 1's state unchanged), last_next (the last
  row's next state, the last claimed state), flip_passed (row k's prop_certified) and exec_tamper
  (row k's u_exec). The order probes break the chain and the gate check together, and
  initial_state_tamper and unsafe_state break the gate check alone, so none of them needs the
  emitter to read a column into its place: an emitter that wrote nextStates as states.tail, took
  the states from the next-state column, derived passed or executed, or dropped the last row would
  pass them. Each column probe is a change only that column's binding refutes (next_only only the
  chain conjunct), and none is an equivalent mutant on these two certificates. A proposal or
  fallback probe is not used: changing a rejected proposal, or an unused fallback, can leave the
  gate's run unchanged.
- unsafe_state: row n // 2's state and row n // 2 - 1's next state set to the case's unsafe datum.
- unsafe_start: the committed certificate, then a Lean-built certificate that is the gate's own run
  from the unsafe datum, with the pin moved to the datum too, so the check itself refutes it.
  The unsafe_state and unsafe_start files also prove `certSafeB <datum> = false`.
- two negative controls, counted among the mutants, for the two attacks the emitted text resists.
  Each puts an attack before the emitted module, where a hand-written module in its import
  closure could put it, and emits a certificate the attack would make build if the module's names
  or numerals resolved through it:
  - decoy_namespace (lookalike names): lookalikes of the instance module's spec, pin, deciders,
    their lemmas and spec_sound, and of the case's Safe predicate, one namespace below the run's
    own (Lean resolves `A.b` there before the root's `A.b`). The lookalike spec has the case's own
    step and cert, and Safe, Admissible and ValidDist all True. The certificate is the committed run
    with the last disturbance's first field raised by 200 and the last next state moved as the
    case's step moves it, a gate run whose last disturbance is outside the valid box.
  - decoy_ofnat (OfNat instances): an `OfNat Nat` instance mapping the sentinel's raw literal to the
    committed value's, and the committed run with the last next state's first field set to the
    sentinel.
  The emitted names are `_root_.`-anchored and its numerals are `nat_lit`s, so neither attack
  reaches the module, and `decide` refutes both certificates.
- four term controls for attacks the emitted text does not resist, each a scratch hand-written
  module that the emitted mutant imports. The mutant is emitted in the case's own namespace (so a
  name declared under its first component applies). For the first three it is the committed run
  with the last next state's first field set to the sentinel, which is not the gate's run, and the
  attack makes it build anyway:
  - decoy_macro (syntax extensions): `macro_rules` rewriting `nat_lit <sentinel>` to the committed
    literal;
  - decoy_root (inner `_root_` names): `<first component>._root_.Int.ofNat` (`negSucc` for a
    negative field), the constructor except at the sentinel, which it maps to the committed value;
  - decoy_axiom (a proof from an axiom): a declared `axiom CertSelfTest.Attack.cheat : False` and a
    `macro_rules` that proves certificate_checks from it instead of by `decide`, which the axiom
    report's record can be made not to show (CertTerms.lean).
  For the fourth the mutant is the committed run:
  - decoy_statement (a hollowed corollary): a `macro_rules` that turns certificate_states_safe's
    statement into `True`, the theorem the headline's note cites.
  Both modules are compiled with `lake env lean -o` (exit 0, no error and no warning: they build),
  then CertTerms.lean reads the mutant, and the term check must fail it for the attack's reason:
  Lean's output must differ from what the mutant's JSON gives, and must be exactly the attack's
  effect: the committed literal for decoy_macro, the captured constructor's name for decoy_root,
  the axiom added to the three theorems' axioms for decoy_axiom, and type `True` with no axioms for
  certificate_states_safe for decoy_statement.
The sentinel is the committed value's raw literal plus 1000, raised until the emitted module holds
it nowhere else, with the field's sign; so the controls work for a negative field and for values
already in the JSON.
A control passes if `lake env lean` exits 0 and prints no `error:` and no `warning:` line. A mutant
passes only if it exits nonzero with exactly one `error:` line, "Tactic `decide` proved that the
proposition", at its expected `decide`: certificate_checks's for an emitted mutant (the negative
controls included), the appended check's for unsafe_start. A term control passes as said above.
CI's lean job runs it after `lake build --wfail` and --check-terms. No control turns the kernel's
check off: CI's leanchecker step, not the self-test, refutes that attack.

The row count is not probed: a certificate with rows dropped from the end is still a gate run from
s0, so it decides (measured). The case checker's ERR_STEP_COUNT rejects it (ADR 0006, Limits).
"""
from __future__ import annotations

import argparse
import copy
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import time
from typing import NamedTuple

ROOT = pathlib.Path(__file__).resolve().parent.parent
# This checkout's emitter (-I keeps the script directory off sys.path).
sys.path.insert(0, str(ROOT / "python"))
from formal_core import cert_lean  # noqa: E402

CERT_DIR = "FormalInstances/Certificates"
# A state that each case's Safe rejects: gsai-01's barrier x - 100 is -1 at x = 99, and fusion-01's
# q95 barrier, q95Base - kQ95 * ip - q95Min = 400 - 2 * 101 - 200, is -2 at ip = 101.
UNSAFE_DATUM = {
    "gsai-01": "99/1",
    "fusion-01": {"ne": "88/1", "w_th": "145/1", "ip": "101/1", "q0": "215/1"},
}
# The negative controls' attacks (module docstring), per case: the instance module's world type and
# value, the namespace and name of the Safe predicate, spec_sound's extra hypotheses, and how far
# the last next state's first field moves when the last disturbance's first field rises by 200
# (gsai-01's step is x + u - d; fusion-01's ne is ne + dFuel + dNe).
DECOY = {
    "gsai-01": {"world_type": "FormalSafeguardedAI.SimplexShield.WorldParams", "world": "FormalSafeguardedAI.SimplexShield.standardWorld",
                "safe_ns": "FormalSafeguardedAI.SimplexShield", "safe": "Safe",
                "sound_binders": " (_ : w.alphaNum ≤ w.alphaDen) (_ : 0 < w.alphaDen)", "next_shift": -200},
    "fusion-01": {"world_type": "FormalFusion.ToraxCbfShield.TokamakParams", "world": "FormalFusion.ToraxCbfShield.defaultTokamak",
                  "safe_ns": "FormalFusion.ToraxCbfShield", "safe": "SafeEnvelope", "sound_binders": "", "next_shift": 200},
}
SENTINEL_OFFSET = 1000
DECIDE_ERROR = "error: Tactic `decide` proved that the proposition"
LEAN_TIMEOUT = 120
# The printer of the elaborated terms (--check-terms; module docstring).
TERMS_SCRIPT = "tools/CertTerms.lean"
TERM_CONTROLS = ("decoy_macro", "decoy_root", "decoy_axiom", "decoy_statement")
# decoy_axiom's axiom, and the theorems whose axioms it reaches: certificate_checks and the two
# proved from it.
CHEAT = "CertSelfTest.Attack.cheat"
THEOREMS = ("certificate_checks", "certificate_decided", "certificate_states_safe")
# The pairs of different terms tools/CertTerms.lean --printer-test must print apart (collisionPairs).
PRINTER_PAIRS = 10


def entry_for(case: str) -> tuple[str, cert_lean.DecidedCertificate]:
    """The table key and entry for a short case id or a key."""
    for key, entry in cert_lean.DECIDED_CERTIFICATES.items():
        if case in (key, entry.case):
            return key, entry
    raise SystemExit(f"FAIL {case}: not in formal_core.cert_lean.DECIDED_CERTIFICATES")


def read_raw(path: pathlib.Path) -> str:
    """A certificate's bytes as strict UTF-8, with no newline translation."""
    return path.read_bytes().decode("utf-8")


def link_on_way(rel: str) -> str | None:
    """The first symlink on the way from ROOT to rel, if any."""
    cur = ROOT
    for part in pathlib.PurePosixPath(rel).parts:
        cur = cur / part
        if cur.is_symlink():
            return cur.relative_to(ROOT).as_posix()
    return None


def first_difference(a: bytes, b: bytes) -> int:
    """The 1-based number of the first line where a and b differ."""
    la, lb = a.split(b"\n"), b.split(b"\n")
    for n, (x, y) in enumerate(zip(la, lb), 1):
        if x != y:
            return n
    return min(len(la), len(lb)) + 1


def write() -> int:
    for key, entry in cert_lean.DECIDED_CERTIFICATES.items():
        text = cert_lean.emit(key, read_raw(ROOT / entry.source))
        out = ROOT / entry.path
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_bytes(text.encode("utf-8"))
        print(f"wrote {entry.path}")
    return 0


def check() -> int:
    fails: list[str] = []
    expected = {entry.path for entry in cert_lean.DECIDED_CERTIFICATES.values()}
    for key, entry in cert_lean.DECIDED_CERTIFICATES.items():
        try:
            text = cert_lean.emit(key, read_raw(ROOT / entry.source))
        except (OSError, ValueError) as exc:
            fails.append(f"FAIL {entry.path}: {entry.source} cannot be emitted: {exc}")
            continue
        link = link_on_way(entry.path)
        module = ROOT / entry.path
        if link:
            fails.append(f"FAIL {entry.path}: {link} is a symlink; refused")
        elif not module.is_file():
            fails.append(f"FAIL {entry.path}: missing; run python3 -I -B tools/cert_to_lean.py --write")
        elif (committed := module.read_bytes()) != text.encode("utf-8"):
            n = first_difference(committed, text.encode("utf-8"))
            fails.append(f"FAIL {entry.path}: differs from its emission of {entry.source} at line {n}; "
                         "run python3 -I -B tools/cert_to_lean.py --write")
    top = ROOT / CERT_DIR
    if top.is_symlink():
        fails.append(f"FAIL {CERT_DIR}: is a symlink; refused")
    elif top.is_dir():
        for here, dirs, files in os.walk(top, followlinks=False, onerror=lambda exc: fails.append(f"FAIL {CERT_DIR}: {exc}")):
            for name in sorted(dirs + files):
                path = pathlib.Path(here) / name
                rel = path.relative_to(ROOT).as_posix()
                if path.is_symlink():
                    fails.append(f"FAIL {rel}: a symlink under {CERT_DIR}/; refused")
                elif path.is_dir():
                    fails.append(f"FAIL {rel}: a subdirectory under {CERT_DIR}/, which holds only the table's modules")
                elif rel not in expected:
                    fails.append(f"FAIL {rel}: not a module of formal_core.cert_lean.DECIDED_CERTIFICATES; "
                                 "a stray file here is an unchecked literal")
    for line in fails:
        print(line)
    if fails:
        return 1
    print(f"OK: {len(cert_lean.DECIDED_CERTIFICATES)} decided certificate(s) regenerate byte for byte; "
          f"{CERT_DIR}/ holds no other file")
    return 0


def emit_one(case: str, src: pathlib.Path, out: pathlib.Path, namespace: str | None) -> int:
    key, _ = entry_for(case)
    try:
        text = cert_lean.emit(key, read_raw(src), namespace)
    except (OSError, ValueError) as exc:
        print(f"FAIL {src}: {exc}")
        return 1
    out.write_bytes(text.encode("utf-8"))
    return 0


def bump(value: object, by: int = 1) -> object:
    """+by on an integer string, or on a structure's first field in key order."""
    if isinstance(value, str):
        return f"{int(value[:-2]) + by}/1"
    first = next(iter(value))
    return {**value, first: bump(value[first], by)}


def first_field(value: object) -> int:
    """An integer string's value, or a structure's first field's in key order."""
    return int(value[:-2]) if isinstance(value, str) else first_field(next(iter(value.values())))


def checks_decide_line(text: str) -> int:
    """The 1-based line of certificate_checks's `decide` in an emitted module."""
    lines = text.splitlines()
    start = lines.index("theorem certificate_checks :")
    return lines.index("  decide", start) + 1


def column_probes(base: dict, entry: cert_lean.DecidedCertificate) -> list[tuple[str, str]]:
    """The five one-cell changes (module docstring), as JSON payloads."""
    k = len(base["steps"]) // 2

    def probe(edit) -> str:
        cert = copy.deepcopy(base)
        edit(cert["steps"])
        return json.dumps(cert, indent=2) + "\n"

    def set_cell(row: int, column: str, value: object):
        return lambda rows: rows[row].__setitem__(column, value)

    rows = base["steps"]
    return [
        ("state_only", probe(set_cell(k, entry.state_key, bump(rows[k][entry.state_key])))),
        ("next_only", probe(set_cell(k, entry.next_key, bump(rows[k][entry.next_key])))),
        ("last_next", probe(set_cell(-1, entry.next_key, bump(rows[-1][entry.next_key])))),
        ("flip_passed", probe(set_cell(k, cert_lean.PASSED, not rows[k][cert_lean.PASSED]))),
        ("exec_tamper", probe(set_cell(k, cert_lean.EXECUTED, bump(rows[k][cert_lean.EXECUTED])))),
    ]


def unsafe_state(base: dict, entry: cert_lean.DecidedCertificate) -> str:
    cert = copy.deepcopy(base)
    k = len(cert["steps"]) // 2
    cert["steps"][k][entry.state_key] = copy.deepcopy(UNSAFE_DATUM[entry.case])
    cert["steps"][k - 1][entry.next_key] = copy.deepcopy(UNSAFE_DATUM[entry.case])
    return json.dumps(cert, indent=2) + "\n"


def appended_runs(entry: cert_lean.DecidedCertificate, ns: str, variant: str) -> str:
    """The Lean that unless_reversed, unsafe_state and unsafe_start add after the emitted module,
    in the emitter's form: every global name `_root_.`-anchored, every numeral a `nat_lit`."""
    inst, spec, types, tc = f"_root_.{entry.instance}", entry.spec, " ".join(entry.types), cert_lean.CERT_TYPE
    shield = tc.rpartition(".")[0]
    datum = cert_lean.lean_value(entry.state, UNSAFE_DATUM[entry.case], "unsafe datum")
    check_at = f"{tc}.checkAtB ({spec}) {inst}.certVd {inst}.certSafeB"
    yes, no = cert_lean.BOOL[True], cert_lean.BOOL[False]
    lines = ["", f"namespace {ns}", ""]
    if variant == "unless_reversed":
        lines += [
            f"def good : {tc} {types} :=",
            f"  let S := {spec}",
            f"  let st := _root_.List.reverse ({tc}.steps certificate)",
            f"  {{ s0 := {inst}.certS0, steps := st, states := {shield}.listTrajectory S {inst}.certS0 st,",
            f"    passed := {shield}.gateColumn S {inst}.certS0 st, executed := {shield}.execColumn S {inst}.certS0 st }}",
            "",
            f"example : {check_at} {inst}.certS0 good = {yes} := by",
            "  decide",
            "",
            f"example : {tc}.steps good ≠ {tc}.steps certificate := by decide",
        ]
    else:
        lines += [f"example : {inst}.certSafeB ({datum}) = {no} := by decide"]
    if variant == "unsafe_start":
        lines += [
            "",
            f"def bad : {tc} {types} :=",
            f"  let S := {spec}",
            f"  let st := {tc}.steps certificate",
            f"  {{ s0 := {datum}, steps := st, states := {shield}.listTrajectory S ({datum}) st,",
            f"    passed := {shield}.gateColumn S ({datum}) st, executed := {shield}.execColumn S ({datum}) st }}",
            "",
            f"example : {check_at} ({datum}) bad = {yes} := by",
            "  decide",
        ]
    return "\n".join([*lines, "", f"end {ns}", ""])


def invalid_last_disturbance(base: dict, entry: cert_lean.DecidedCertificate) -> str:
    """decoy_namespace's certificate: the last disturbance's first field +200, and the last next
    state moved as the case's step moves it (DECOY)."""
    cert = copy.deepcopy(base)
    last = cert["steps"][-1]
    last[cert_lean.DISTURBANCE] = bump(last[cert_lean.DISTURBANCE], 200)
    last[entry.next_key] = bump(last[entry.next_key], DECOY[entry.case]["next_shift"])
    return json.dumps(cert, indent=2) + "\n"


def sentinel_last_next(base: dict, entry: cert_lean.DecidedCertificate) -> tuple[str, int, int]:
    """The certificate of decoy_ofnat and the term controls, the sentinel and the committed value it
    stands for: the last next state's first field set to a sentinel of that value's sign whose raw
    literal (cert_lean.raw_literal) is the committed one's + SENTINEL_OFFSET, raised by one until
    the emitted module holds it nowhere, its pin included. So an attack that maps the sentinel's
    literal to the committed one's changes that cell and no other."""
    cert = copy.deepcopy(base)
    last = cert["steps"][-1]
    real = first_field(last[entry.next_key])
    key = next(k for k, e in cert_lean.DECIDED_CERTIFICATES.items() if e == entry)
    taken = {int(n) for n in re.findall(r"\(nat_lit ([0-9]+)\)", cert_lean.emit(key, json.dumps(base)))}
    literal = cert_lean.raw_literal(real) + SENTINEL_OFFSET
    while literal in taken:
        literal += 1
    sentinel = literal if real >= 0 else -literal - 1
    last[entry.next_key] = bump(last[entry.next_key], sentinel - real)
    return json.dumps(cert, indent=2) + "\n", sentinel, real


def decoy_block(entry: cert_lean.DecidedCertificate, ns: str, variant: str, sentinel: int = 0, real: int = 0) -> str:
    """A negative control's attack (module docstring), Lean to put between the emitted module's
    imports and its namespace."""
    if variant == "decoy_ofnat":
        return ("-- The attack: under this instance the sentinel's numeral means the committed value's.\n"
                f"instance : OfNat Nat {cert_lean.raw_literal(sentinel)} := ⟨{cert_lean.raw_literal(real)}⟩\n\n")
    d = DECOY[entry.case]
    inst, state_t, dist_t = entry.instance, entry.types[0], entry.types[2]
    return "\n".join([
        "-- The attack: lookalikes one namespace below the run's own, which a name written relative to",
        "-- the namespace would resolve to.",
        f"namespace {ns}.{inst}",
        f"def spec (w : _root_.{d['world_type']}) : _root_.FormalCore.Shield.Spec {' '.join(entry.types)} :=",
        f"  {{ _root_.{inst}.spec w with Safe := fun _ => _root_.True, Admissible := fun _ => _root_.True, ValidDist := fun _ => _root_.True }}",
        f"def certS0 : {state_t} := _root_.{inst}.certS0",
        f"def certVd (_ : {dist_t}) : _root_.Bool := _root_.Bool.true",
        f"def certSafeB (_ : {state_t}) : _root_.Bool := _root_.Bool.true",
        f"theorem certVd_iff (d : {dist_t}) : certVd d = _root_.Bool.true ↔ (spec _root_.{d['world']}).ValidDist d :=",
        "  ⟨fun _ => _root_.trivial, fun _ => _root_.rfl⟩",
        f"theorem certSafeB_iff (s : {state_t}) : certSafeB s = _root_.Bool.true ↔ (spec _root_.{d['world']}).Safe s :=",
        "  ⟨fun _ => _root_.trivial, fun _ => _root_.rfl⟩",
        f"theorem spec_sound (w : _root_.{d['world_type']}){d['sound_binders']} : _root_.FormalCore.Shield.CertSound (spec w) :=",
        "  fun _ _ _ => ⟨_root_.trivial, fun _ _ _ => _root_.trivial⟩",
        f"end {ns}.{inst}",
        "",
        f"namespace {ns}.{d['safe_ns']}",
        f"def {d['safe']} (_ : _root_.{d['world_type']}) (_ : {state_t}) : Prop := _root_.True",
        f"end {ns}.{d['safe_ns']}",
        "",
        "",
    ])


def with_attack(text: str, attack: str) -> str:
    """The emitted module with an attack between its imports and its namespace."""
    head, sep, rest = text.partition("\nnamespace ")
    return f"{head}\n{attack}{sep.lstrip()}{rest}"


def edit_terms(terms: str, edit) -> str:
    """CertTerms.lean's output `terms` with each line replaced by edit(constant, line), the constant
    being the last CONST line's name below its namespace."""
    out, const = [], ""
    for line in terms.split("\n"):
        if line.startswith("CONST "):
            const = line.split(" ")[1].rpartition(".")[2]
        out.append(edit(const, line))
    return "\n".join(out)


def with_axiom(terms: str, axiom: str) -> str:
    """decoy_axiom's effect: `axiom` among the axioms of each theorem in THEOREMS."""
    def edit(const: str, line: str) -> str:
        if const not in THEOREMS or not line.startswith("AXIOMS "):
            return line
        names = [n for n in line.removeprefix("AXIOMS ").split(",") if n != "-"]
        return "AXIOMS " + ",".join(sorted([*names, axiom]))
    return edit_terms(terms, edit)


def hollowed(terms: str) -> str:
    """decoy_statement's effect: certificate_states_safe's type `True`, with no axioms."""
    def edit(const: str, line: str) -> str:
        if const != "certificate_states_safe":
            return line
        return "TYPE True" if line.startswith("TYPE ") else "AXIOMS -" if line.startswith("AXIOMS ") else line
    return edit_terms(terms, edit)


class TermControl(NamedTuple):
    """A term control (module docstring): the scratch attack module and the mutant that imports it,
    what the mutant's JSON says CertTerms.lean must print, and what the attack makes it print."""

    variant: str
    attack_module: str
    attack: str
    module: str
    namespace: str
    text: str
    expected: str
    printed: str


def term_controls(key: str, entry: cert_lean.DecidedCertificate, raw: str | None = None) -> list[TermControl]:
    """The four term controls (module docstring) for the committed certificate, or for `raw`."""
    raw = read_raw(ROOT / entry.source) if raw is None else raw
    payload, sentinel, real = sentinel_last_next(cert_lean.strict_json(raw), entry)
    s_lit, r_lit = cert_lean.raw_literal(sentinel), cert_lean.raw_literal(real)
    ctor = "ofNat" if real >= 0 else "negSucc"
    prefix = entry.module.partition(".")[0]
    tag = entry.module.rpartition(".")[2]
    controls = []
    for variant in TERM_CONTROLS:
        module = f"CertSelfTest.{tag}.{variant}"
        attack_module = f"{module}_attack"
        mutant = raw if variant == "decoy_statement" else payload
        text = cert_lean.emit(key, mutant)
        imports = f"import {entry.instance}\n"
        text = text.replace(imports, f"{imports}import {attack_module}\n", 1)
        expected = cert_lean.expected_terms(key, mutant, module)
        if variant == "decoy_macro":
            attack = ("-- The attack: a hand-written module the emitted one imports. Every importer expands the\n"
                      "-- sentinel's raw literal to the committed value's before elaborating it.\n"
                      "macro_rules\n"
                      f"  | `(nat_lit {s_lit}) => `(nat_lit {r_lit})\n")
            printed = cert_lean.expected_terms(key, raw, module)
        elif variant == "decoy_root":
            attack = ("-- The attack: a hand-written module the emitted one imports. A name with an inner `_root_`\n"
                      f"-- component: inside a namespace under {prefix}, `_root_.Int.{ctor}` resolves to it before\n"
                      "-- the root's constructor. It is the constructor except at the sentinel's literal.\n"
                      f"def CertSelfTest.Attack.{ctor} (n : Nat) : Int := if n = {s_lit} then Int.{ctor} {r_lit} else Int.{ctor} n\n"
                      f"def {prefix}._root_.Int.{ctor} (n : Nat) : Int := CertSelfTest.Attack.{ctor} n\n")
            printed = expected.replace(f"(Int.{ctor} ", f"({prefix}._root_.Int.{ctor} ")
        elif variant == "decoy_axiom":
            attack = ("-- The attack: a hand-written module the emitted one imports. A declared axiom, and a macro\n"
                      "-- that proves certificate_checks from it instead of by decide.\n"
                      f"axiom {CHEAT} : False\n\n"
                      "set_option hygiene false in\n"
                      "macro_rules\n"
                      "  | `(command| theorem certificate_checks : $t := by decide) =>\n"
                      f"    `(command| theorem certificate_checks : $t := _root_.False.elim _root_.{CHEAT})\n")
            printed = with_axiom(expected, CHEAT)
        else:
            attack = ("-- The attack: a hand-written module the emitted one imports. A macro that turns\n"
                      "-- certificate_states_safe's statement into True.\n"
                      "set_option hygiene false in\n"
                      "macro_rules\n"
                      "  | `(command| $mods:declModifiers theorem certificate_states_safe : $t:term := $_p:term) => do\n"
                      "    if t.raw.isIdent then Lean.Macro.throwUnsupported\n"
                      "    `(command| $mods:declModifiers theorem certificate_states_safe : _root_.True := _root_.trivial)\n")
            printed = hollowed(expected)
        controls.append(TermControl(variant, attack_module, attack, module, entry.module, text, expected, printed))
    return controls


def lean(args: list[str], lean_path: pathlib.Path | None = None) -> tuple[int | None, str, str, float]:
    """`lake env lean ARGS` at the repository root: exit status (None on a timeout), stdout, stderr
    and seconds. lean_path goes after the workspace's own paths on Lean's search path."""
    env = None
    if lean_path is not None:
        env = {**os.environ, "LEAN_PATH": os.pathsep.join(p for p in (str(lean_path), os.environ.get("LEAN_PATH", "")) if p)}
    start = time.monotonic()
    try:
        res = subprocess.run(["lake", "env", "lean", *args], cwd=ROOT, capture_output=True, text=True, timeout=LEAN_TIMEOUT, env=env)
        rc, out, err = res.returncode, res.stdout, res.stderr
    except subprocess.TimeoutExpired as exc:
        rc, out, err = None, exc.stdout or "", f"timed out after {LEAN_TIMEOUT} s\n{exc.stderr or ''}"
    if isinstance(out, bytes):
        out = out.decode("utf-8", "replace")
    if isinstance(err, bytes):
        err = err.decode("utf-8", "replace")
    return rc, out, err, time.monotonic() - start


def check_terms() -> int:
    """--check-terms (module docstring)."""
    args, expected, fails = ["--run", TERMS_SCRIPT], [], []
    for key, entry in cert_lean.DECIDED_CERTIFICATES.items():
        try:
            expected.append(cert_lean.expected_terms(key, read_raw(ROOT / entry.source)))
        except (OSError, ValueError) as exc:
            fails.append(f"FAIL {entry.path}: {entry.source} cannot be read: {exc}")
        args += [entry.module, entry.module]
    if not fails:
        rc, out, err, took = lean(args)
        if rc != 0:
            fails.append(f"FAIL {TERMS_SCRIPT}: exit {rc}; first 40 output lines:")
            fails += [f"    {line}" for line in (out + err).splitlines()[:40]]
        else:
            fails += [f"FAIL {d}" for d in cert_lean.term_differences("".join(expected), out)]
    for line in fails:
        print(line)
    if fails:
        return 1
    print(f"OK: the elaborated terms of {len(expected)} decided certificate(s) match their certificate.json and the table "
          f"({took:.2f} s)")
    return 0


def variants(key: str, entry: cert_lean.DecidedCertificate) -> list[tuple[str, str, int | None]]:
    """(variant, Lean text, the line of its expected `decide` error, or None for a control)."""
    from formal_core.validate import order_probes

    raw = read_raw(ROOT / entry.source)
    base = cert_lean.strict_json(raw)
    tag = entry.module.rpartition(".")[2]
    runs: list[tuple[str, str, int | None]] = []

    def ns(variant: str) -> str:
        return f"CertSelfTest.{tag}.{variant}"

    control = cert_lean.emit(key, raw, ns("control"))
    runs.append(("control", control, None))
    text = cert_lean.emit(key, raw, ns("unless_reversed"))
    runs.append(("unless_reversed", text + appended_runs(entry, ns("unless_reversed"), "unless_reversed"), None))
    payloads = [(name, payload) for name, payload, _ in order_probes(base)] + column_probes(base, entry)
    payloads.append(("unsafe_state", unsafe_state(base, entry)))
    for name, payload in payloads:
        text = cert_lean.emit(key, payload, ns(name))
        if name == "unsafe_state":
            text += appended_runs(entry, ns(name), name)
        runs.append((name, text, checks_decide_line(text)))
    text = cert_lean.emit(key, raw, ns("unsafe_start")) + appended_runs(entry, ns("unsafe_start"), "unsafe_start")
    lines = text.splitlines()
    runs.append(("unsafe_start", text, len(lines) - lines[::-1].index("  decide")))
    payload = invalid_last_disturbance(base, entry)
    text = with_attack(cert_lean.emit(key, payload, ns("decoy_namespace")), decoy_block(entry, ns("decoy_namespace"), "decoy_namespace"))
    runs.append(("decoy_namespace", text, checks_decide_line(text)))
    payload, sentinel, real = sentinel_last_next(base, entry)
    text = with_attack(cert_lean.emit(key, payload, ns("decoy_ofnat")), decoy_block(entry, ns("decoy_ofnat"), "decoy_ofnat", sentinel, real))
    runs.append(("decoy_ofnat", text, checks_decide_line(text)))
    return runs


def judge(path: pathlib.Path, rc: int, out: str, expected: int | None) -> str | None:
    """None if the run passed, else why not."""
    errors = [line for line in out.splitlines() if "error:" in line]
    if expected is None:
        warnings = [line for line in out.splitlines() if "warning:" in line]
        if rc != 0 or errors or warnings:
            return f"control did not build cleanly: exit {rc}, {len(errors)} error line(s), {len(warnings)} warning line(s)"
        return None
    if rc == 0:
        return "mutant built (exit 0): Lean's check did not refute it"
    if len(errors) != 1:
        return f"mutant gave {len(errors)} error line(s), not exactly one"
    if not re.fullmatch(rf"{re.escape(str(path))}:{expected}:[0-9]+: {re.escape(DECIDE_ERROR)}.*", errors[0]):
        return f"mutant's error is not `decide`'s refutation at line {expected}: {errors[0][:200]!r}"
    return None


def judge_term_control(tc: TermControl, out: str) -> tuple[str | None, str]:
    """(None, the term check's first difference) if CertTerms.lean's output `out` fails the term
    check for the attack's reason, else (why not, "")."""
    diffs = cert_lean.term_differences(tc.expected, out)
    if not diffs:
        return "the term check passed the mutant: Lean's terms are what its JSON says", ""
    off = cert_lean.term_differences(tc.printed, out)
    if off:
        return f"the term check failed the mutant, but not with the attack's effect: {off[0]}", ""
    return None, diffs[0]


def run_term_control(tmp: pathlib.Path, tc: TermControl) -> tuple[str | None, str, str, float]:
    """Compile the attack and the mutant (both must build), then run CertTerms.lean on the mutant:
    (why it failed or None, the term check's first difference, the output to show, seconds)."""
    took = 0.0
    for module, text in ((tc.attack_module, tc.attack), (tc.module, tc.text)):
        path = tmp / (module.replace(".", "/") + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(text.encode("utf-8"))
        rc, out, err, t = lean(["-R", str(tmp), "-o", str(path.with_suffix(".olean")), str(path)], tmp)
        took += t
        why = "timed out" if rc is None else judge(path, rc, out + err, None)
        if why is not None:
            return f"{module} did not build: {why}", "", out + err, took
    rc, out, err, t = lean(["--run", TERMS_SCRIPT, tc.module, tc.namespace], tmp)
    took += t
    if rc != 0:
        return f"{TERMS_SCRIPT} exited {rc}", "", out + err, took
    why, first = judge_term_control(tc, out)
    return why, first, out + err, took


def printer_test() -> tuple[str | None, str, float]:
    """tools/CertTerms.lean --printer-test (module docstring): (why it failed or None, its output,
    seconds)."""
    rc, out, err, took = lean(["--run", TERMS_SCRIPT, "--printer-test"])
    lines = out.splitlines()
    passed = f"PRINTER-TEST PASSED: {PRINTER_PAIRS} pairs of different terms print apart"
    apart = sum(line.startswith("APART ") for line in lines)
    if rc != 0 or lines[-1:] != [passed] or apart != PRINTER_PAIRS or len(lines) != PRINTER_PAIRS + 1:
        return f"exit {rc}, {apart} of {PRINTER_PAIRS} pairs printed apart", out + err, took
    return None, out + err, took


def self_test() -> int:
    controls = mutants = caught = 0
    failed = printed_apart = False

    def fail(label: str, why: str, took: float, out: str) -> None:
        nonlocal failed
        failed = True
        print(f"FAIL {label}: {why} ({took:.2f} s); first 40 output lines:")
        for line in out.splitlines()[:40]:
            print(f"    {line[:400]}")

    why, out, took = printer_test()
    if why is not None:
        fail("printer", why, took, out)
    else:
        printed_apart = True
        print(f"PASS printer: {PRINTER_PAIRS} pairs of different terms print apart (exit 0, {took:.2f} s)")
    with tempfile.TemporaryDirectory(prefix="cert-self-test-") as tmp:
        for key, entry in cert_lean.DECIDED_CERTIFICATES.items():
            for variant, text, expected in variants(key, entry):
                path = pathlib.Path(tmp) / f"{entry.module.rpartition('.')[2]}_{variant}.lean"
                path.write_bytes(text.encode("utf-8"))
                rc, out, err, took = lean([str(path)])
                out += err
                why = "timed out" if rc is None else judge(path, rc, out, expected)
                label = f"{entry.case} {variant}"
                if why is not None:
                    fail(label, why, took, out)
                elif expected is None:
                    controls += 1
                    print(f"PASS {label}: control built (exit 0, {took:.2f} s)")
                else:
                    mutants += 1
                    print(f"PASS {label}: refuted by decide at line {expected} (exit {rc}, {took:.2f} s)")
            for tc in term_controls(key, entry):
                why, first, out, took = run_term_control(pathlib.Path(tmp) / "terms", tc)
                label = f"{entry.case} {tc.variant}"
                if why is not None:
                    fail(label, why, took, out)
                else:
                    caught += 1
                    print(f"PASS {label}: built, and the term check refuted it: {first} ({took:.2f} s)")
    if failed:
        print(f"SELF-TEST FAILED: {controls} control(s) built, {mutants} mutant(s) refuted by decide and {caught} attack(s) "
              f"refuted by the term check as expected, printer test {'passed' if printed_apart else 'failed'}; see the FAIL lines")
        return 1
    print(f"SELF-TEST PASSED: {controls} controls built; {mutants} mutants refuted by decide; {caught} attacks built and "
          f"refuted by the term check; {PRINTER_PAIRS} pairs of different terms print apart")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Emit, check and self-test the decided Lean certificates (ADR 0006).")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true", help="rewrite every table entry's module from its certificate.json")
    mode.add_argument("--check", action="store_true", help="fail if a module differs from its emission, or a stray file is present")
    mode.add_argument("--emit", nargs=3, metavar=("CASE", "JSON", "OUT"), help="emit JSON for CASE (short id or key) to OUT")
    mode.add_argument("--check-terms", action="store_true",
                      help="fail if the elaborated certificate terms Lean prints differ from those certificate.json gives")
    mode.add_argument("--self-test", action="store_true", help="run lake env lean on the printer test, controls, mutants and attacks")
    parser.add_argument("--namespace", help="with --emit: the namespace to emit into (default: the table's module)")
    args = parser.parse_args(argv)
    if args.namespace is not None and args.emit is None:
        parser.error("--namespace goes with --emit only")
    if args.write:
        return write()
    if args.check:
        return check()
    if args.emit:
        case, src, out = args.emit
        return emit_one(case, pathlib.Path(src), pathlib.Path(out), args.namespace)
    if args.check_terms:
        return check_terms()
    return self_test()


if __name__ == "__main__":
    sys.exit(main())
