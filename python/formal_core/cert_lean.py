"""Decided trajectory certificates: each committed certificate.json as a Lean module (ADR 0006).

`emit` writes one case's certificate as a Lean module: the `TraceCertificate` literal, its
next-state column, and three theorems that `lake build` proves from them:
- `certificate_checks`, by `decide`: the literal is the gate's run from the case's pinned initial
  state (`checkAtB … certS0 = true`), and the next-state column is the claimed states' tail;
- `certificate_decided`, the headline: the pin's value, `HoldsAt` at the pin, and that tail;
- `certificate_states_safe`: every claimed state is safe, from the case's `CertSound` alone.

`DECIDED_CERTIFICATES` is the trusted table: per case, the schema the emitter accepts, where
each JSON column goes in the literal, and the Lean text of the template, the pin's value and the
headline's expected statement among it. The pin, `<instance>.certS0`, is a constant in the case's
hand-written instance module, so it is never read from the JSON.

`tools/cert_to_lean.py --check` pins the emitted bytes. What they elaborate to also depends on the
hand-written modules they import, so the text is written to resist the two ways found to change
that. Inside the generated namespace Lean resolves a name `A.b` to `<an enclosing namespace>.A.b`
before the root's `A.b`, and a numeral elaborates through whatever `OfNat` instance is in scope. So
every global name the template and the literal write is `_root_.`-anchored (`true` and `false`
included: they are names too), every numeral is a raw literal, `_root_.Int.ofNat (nat_lit n)` or
`_root_.Int.negSucc (nat_lit n)`, the pin's value among them, and the template opens no namespace.
That defeats a lookalike in a namespace below the generated one and an `OfNat` instance. It does
not defeat a syntax extension in the import closure (a `macro_rules` on `nat_lit` or on a name, a
`notation`), which rewrites the text before it is elaborated, nor a declaration whose name has an
inner `_root_` component (`FormalInstances._root_.Int.ofNat`), which Lean finds under an enclosing
prefix before the root. A macro can also rewrite a whole theorem: prove `certificate_checks` from a
declared axiom, or turn `certificate_states_safe`'s statement into `True`. So the bytes alone do not
fix the meaning. `expected_terms` gives what the elaborated terms must be instead: the literal and
`nextStates`, derived from the JSON; the types of the three theorems, pinned in the table
(`checks_type`, `headline_type`, `safe_type`, measured); and each constant's axioms (`TERM_AXIOMS`).
tools/CertTerms.lean prints the elaborated terms from the built modules without elaborating any of
their syntax, and `tools/cert_to_lean.py --check-terms`, a CI step, compares the two with
`term_differences`. Whether the stored proofs type-check is the kernel replay's (CI's leanchecker
step): a closure macro can turn the kernel's check off for a theorem. The module's own declarations
are named bare; the innermost namespace is theirs.

The emitter checks the schema only: the root and row key sets, `schema`, `step` equal to the row
index, `prop_certified` a JSON bool, and every value it reads a canonical integer string
`<n>/1`. It reads the state, next-state, proposal, fallback, disturbance, executed and passed
columns, and nothing else: the parameter block and the barrier, worst-case and slack columns stay
the case checker's. It makes no semantic check, chaining, safety or gate decisions included; a
reordered or unsafe certificate emits, and fails `lake build`.

`headline_record` and `module_row` read the axiom report's output (tools/AxiomReport.lean).
`tools/cert_to_lean.py --check` compares each committed module with `emit`'s output byte for byte.
tools/cert_to_lean.py is the command line.

Stdlib only; it imports nothing from this repository, and runs nothing.
"""

from __future__ import annotations

import hashlib
import json
import re
from typing import NamedTuple

# A JSON key's Lean field, in the order the emitter writes the fields.
Fields = tuple[tuple[str, str], ...]
# An encoding: INT for an integer, or a structure's fields.
INT = "int"
Encoding = str | Fields

# The columns every decided certificate shares.
PROPOSAL, FALLBACK, DISTURBANCE, EXECUTED, PASSED = "u_prop", "u_fallback", "d_actual", "u_exec", "prop_certified"
# A canonical integer as an exact-rational string: no sign on 0, no leading zeros, denominator 1.
CANONICAL_INT = re.compile(r"(0|-?[1-9][0-9]*)/1")
# The global names the template writes, anchored at the root (module docstring).
INT_OFNAT, INT_NEGSUCC = "_root_.Int.ofNat", "_root_.Int.negSucc"
BOOL = {True: "_root_.Bool.true", False: "_root_.Bool.false"}
CERT_TYPE = "_root_.FormalCore.Shield.TraceCertificate"
# The axioms of each constant tools/CertTerms.lean prints, as it prints them: sorted, comma-separated,
# `-` for none. Exactly what Lean 4.34.1 gives for both cases (measured), which is stricter than
# being a subset of {propext, Quot.sound}. A declared axiom that a macro in the import
# closure slips into a proof shows here, though the axiom report's record may hide it (CertTerms.lean).
TERM_AXIOMS = {
    "certificate": "-",
    "nextStates": "-",
    "certificate_checks": "-",
    "certificate_decided": "propext",
    "certificate_states_safe": "Quot.sound,propext",
}


class DecidedCertificate(NamedTuple):
    """One case's entry: where its certificate is, its schema, how each read column becomes Lean,
    and the Lean text of its theorems."""

    case: str
    source: str
    module: str
    instance: str
    schema: str
    root_keys: frozenset[str]
    row_keys: frozenset[str]
    state_key: str
    next_key: str
    state: Encoding
    action: Encoding
    disturbance: Encoding
    types: tuple[str, str, str]
    spec: str
    s0_value: str
    safe: str
    sound: str
    concl: str
    # The three theorems' types as tools/CertTerms.lean prints them: full names, raw literals, every
    # implicit argument and instance, binders as `(@pi …)` with de Bruijn indices. Measured on a
    # clean build and read against the intended statements.
    checks_type: str
    headline_type: str
    safe_type: str

    @property
    def path(self) -> str:
        """The generated module's path, relative to the repository root."""
        return self.module.replace(".", "/") + ".lean"


DECIDED_CERTIFICATES: dict[str, DecidedCertificate] = {
    "formal-safeguarded-ai/gsai-01-simplex-shield": DecidedCertificate(
        case="gsai-01",
        source="legacy/formal-safeguarded-ai/cases/gsai-01-simplex-shield/certificate.json",
        module="FormalInstances.Certificates.Gsai01",
        instance="FormalInstances.Gsai01",
        schema="gsai-01-simplex-shield-v1",
        root_keys=frozenset({"schema", "world", "steps"}),
        row_keys=frozenset({"step", "x", "b_curr", "u_prop", "u_fallback", "prop_certified", "u_exec", "d_actual",
                            "b_worst_exec", "b_rhs_bound", "certificate_slack", "x_next", "b_next"}),
        state_key="x",
        next_key="x_next",
        state=INT,
        action=INT,
        disturbance=INT,
        types=("_root_.Int", "_root_.Int", "_root_.Int"),
        spec="_root_.FormalInstances.Gsai01.spec _root_.FormalSafeguardedAI.SimplexShield.standardWorld",
        s0_value="_root_.Int.ofNat (nat_lit 100)",
        safe="_root_.FormalSafeguardedAI.SimplexShield.Safe _root_.FormalSafeguardedAI.SimplexShield.standardWorld",
        sound="_root_.FormalInstances.Gsai01.spec_sound _root_.FormalSafeguardedAI.SimplexShield.standardWorld (by decide) (by decide)",
        concl="certS0 = Int.ofNat 100 ∧ HoldsAt (spec standardWorld) certS0 certificate ∧ nextStates = certificate.states.tail",
        checks_type="(And (Eq.{1} Bool (FormalCore.Shield.TraceCertificate.checkAtB Int Int Int Int.instDecidableEq Int.instDecidableEq "
                    "(FormalInstances.Gsai01.spec FormalSafeguardedAI.SimplexShield.standardWorld) FormalInstances.Gsai01.certVd "
                    "FormalInstances.Gsai01.certSafeB FormalInstances.Gsai01.certS0 FormalInstances.Certificates.Gsai01.certificate) Bool.true) "
                    "(Eq.{1} (List.{0} Int) FormalInstances.Certificates.Gsai01.nextStates "
                    "(List.tail.{0} Int (FormalCore.Shield.TraceCertificate.states Int Int Int "
                    "FormalInstances.Certificates.Gsai01.certificate))))",
        headline_type="(And (Eq.{1} Int FormalInstances.Gsai01.certS0 (Int.ofNat 100)) "
                      "(And (FormalCore.Shield.TraceCertificate.HoldsAt Int Int Int "
                      "(FormalInstances.Gsai01.spec FormalSafeguardedAI.SimplexShield.standardWorld) "
                      "FormalInstances.Gsai01.certS0 FormalInstances.Certificates.Gsai01.certificate) "
                      "(Eq.{1} (List.{0} Int) FormalInstances.Certificates.Gsai01.nextStates "
                      "(List.tail.{0} Int (FormalCore.Shield.TraceCertificate.states Int Int Int "
                      "FormalInstances.Certificates.Gsai01.certificate)))))",
        safe_type="(@pi default Int (@pi default (Membership.mem.{0, 0} Int (List.{0} Int) (List.instMembership.{0} Int) "
                  "(FormalCore.Shield.TraceCertificate.states Int Int Int FormalInstances.Certificates.Gsai01.certificate) #0) "
                  "(FormalSafeguardedAI.SimplexShield.Safe FormalSafeguardedAI.SimplexShield.standardWorld #1)))",
    ),
    "formal-fusion/fusion-01-torax-cbf-shield": DecidedCertificate(
        case="fusion-01",
        source="legacy/formal-fusion/cases/fusion-01-torax-cbf-shield/certificate.json",
        module="FormalInstances.Certificates.Fusion01",
        instance="FormalInstances.Fusion01",
        schema="fusion-01-torax-cbf-shield-v1",
        root_keys=frozenset({"schema", "tokamak_params", "steps"}),
        row_keys=frozenset({"step", "state", "barriers_curr", "u_prop", "u_fallback", "prop_certified", "u_exec", "d_actual",
                            "barriers_worst_exec", "state_next", "barriers_next"}),
        state_key="state",
        next_key="state_next",
        state=(("ne", "ne"), ("w_th", "wTh"), ("ip", "ip"), ("q0", "q0")),
        action=(("d_fuel", "dFuel"), ("d_heat", "dHeat"), ("d_ip", "dIp")),
        disturbance=(("d_ne", "dNe"), ("d_w_th", "dWTh"), ("d_q0", "dQ0")),
        types=("_root_.FormalFusion.ToraxCbfShield.ToraxState", "_root_.FormalFusion.ToraxCbfShield.ToraxActuator",
               "_root_.FormalFusion.ToraxCbfShield.ToraxDisturbance"),
        spec="_root_.FormalInstances.Fusion01.spec _root_.FormalFusion.ToraxCbfShield.defaultTokamak",
        s0_value="{ ne := _root_.Int.ofNat (nat_lit 88), wTh := _root_.Int.ofNat (nat_lit 145), ip := _root_.Int.ofNat (nat_lit 96), "
                 "q0 := _root_.Int.ofNat (nat_lit 215) }",
        safe="_root_.FormalFusion.ToraxCbfShield.SafeEnvelope _root_.FormalFusion.ToraxCbfShield.defaultTokamak",
        sound="_root_.FormalInstances.Fusion01.spec_sound _root_.FormalFusion.ToraxCbfShield.defaultTokamak",
        concl="certS0 = { ne := Int.ofNat 88, wTh := Int.ofNat 145, ip := Int.ofNat 96, q0 := Int.ofNat 215 } ∧ "
              "HoldsAt (spec defaultTokamak) certS0 certificate ∧ "
              "nextStates = certificate.states.tail",
        checks_type="(And (Eq.{1} Bool (FormalCore.Shield.TraceCertificate.checkAtB FormalFusion.ToraxCbfShield.ToraxState "
                    "FormalFusion.ToraxCbfShield.ToraxActuator FormalFusion.ToraxCbfShield.ToraxDisturbance "
                    "FormalFusion.ToraxCbfShield.instDecidableEqToraxState FormalFusion.ToraxCbfShield.instDecidableEqToraxActuator "
                    "(FormalInstances.Fusion01.spec FormalFusion.ToraxCbfShield.defaultTokamak) FormalInstances.Fusion01.certVd "
                    "FormalInstances.Fusion01.certSafeB FormalInstances.Fusion01.certS0 FormalInstances.Certificates.Fusion01.certificate) "
                    "Bool.true) (Eq.{1} (List.{0} FormalFusion.ToraxCbfShield.ToraxState) FormalInstances.Certificates.Fusion01.nextStates "
                    "(List.tail.{0} FormalFusion.ToraxCbfShield.ToraxState (FormalCore.Shield.TraceCertificate.states "
                    "FormalFusion.ToraxCbfShield.ToraxState FormalFusion.ToraxCbfShield.ToraxActuator "
                    "FormalFusion.ToraxCbfShield.ToraxDisturbance FormalInstances.Certificates.Fusion01.certificate))))",
        headline_type="(And (Eq.{1} FormalFusion.ToraxCbfShield.ToraxState FormalInstances.Fusion01.certS0 "
                      "(FormalFusion.ToraxCbfShield.ToraxState.mk (Int.ofNat 88) (Int.ofNat 145) (Int.ofNat 96) (Int.ofNat 215))) "
                      "(And (FormalCore.Shield.TraceCertificate.HoldsAt FormalFusion.ToraxCbfShield.ToraxState "
                      "FormalFusion.ToraxCbfShield.ToraxActuator FormalFusion.ToraxCbfShield.ToraxDisturbance "
                      "(FormalInstances.Fusion01.spec FormalFusion.ToraxCbfShield.defaultTokamak) "
                      "FormalInstances.Fusion01.certS0 FormalInstances.Certificates.Fusion01.certificate) "
                      "(Eq.{1} (List.{0} FormalFusion.ToraxCbfShield.ToraxState) FormalInstances.Certificates.Fusion01.nextStates "
                      "(List.tail.{0} FormalFusion.ToraxCbfShield.ToraxState (FormalCore.Shield.TraceCertificate.states "
                      "FormalFusion.ToraxCbfShield.ToraxState FormalFusion.ToraxCbfShield.ToraxActuator "
                      "FormalFusion.ToraxCbfShield.ToraxDisturbance FormalInstances.Certificates.Fusion01.certificate)))))",
        safe_type="(@pi default FormalFusion.ToraxCbfShield.ToraxState (@pi default (Membership.mem.{0, 0} "
                  "FormalFusion.ToraxCbfShield.ToraxState (List.{0} FormalFusion.ToraxCbfShield.ToraxState) "
                  "(List.instMembership.{0} FormalFusion.ToraxCbfShield.ToraxState) (FormalCore.Shield.TraceCertificate.states "
                  "FormalFusion.ToraxCbfShield.ToraxState FormalFusion.ToraxCbfShield.ToraxActuator "
                  "FormalFusion.ToraxCbfShield.ToraxDisturbance FormalInstances.Certificates.Fusion01.certificate) #0) "
                  "(FormalFusion.ToraxCbfShield.SafeEnvelope FormalFusion.ToraxCbfShield.defaultTokamak #1)))",
    ),
}


class Flaw:
    """What the strict parse found at a place in the JSON: a duplicate key or a NaN/Infinity."""

    def __init__(self, why: str) -> None:
        self.why = why


class FlawedObject(dict):
    """A JSON object with a duplicate key."""

    flaw: Flaw


def place(path: tuple) -> str:
    """A place in the certificate as the emitter's messages name it: `row <i>: key <k>` in the
    row list, `root: key <k>` elsewhere."""
    if len(path) >= 2 and path[0] == "steps" and isinstance(path[1], int):
        rest = ".".join(str(p) for p in path[2:])
        return f"row {path[1]}" + (f": key {rest!r}" if rest else "")
    return "root" + (f": key {'.'.join(str(p) for p in path)!r}" if path else "")


def first_flaw(node: object, path: tuple = ()) -> tuple[tuple, Flaw] | None:
    """The place and flaw of the first Flaw or FlawedObject in document order, if any."""
    if isinstance(node, Flaw):
        return path, node
    if isinstance(node, FlawedObject):
        return path, node.flaw
    children = node.items() if isinstance(node, dict) else enumerate(node) if isinstance(node, list) else ()
    for key, child in children:
        found = first_flaw(child, (*path, key))
        if found:
            return found
    return None


def strict_json(raw: str) -> object:
    """json.loads that rejects duplicate keys and NaN/Infinity,
    and names the row and key where it found one."""

    def pairs(items: list[tuple[str, object]]) -> dict[str, object]:
        out: dict[str, object] = {}
        for key, value in items:
            if key in out:
                flawed = FlawedObject(out)
                flawed.flaw = Flaw(f"duplicate JSON key {key!r}")
                return flawed
            out[key] = value
        return out

    try:
        cert = json.loads(raw, object_pairs_hook=pairs, parse_constant=lambda token: Flaw(f"non-standard JSON constant {token!r}"))
    except json.JSONDecodeError as exc:
        raise ValueError(f"malformed JSON: {exc}") from exc
    found = first_flaw(cert)
    if found:
        raise ValueError(f"{place(found[0])}: {found[1].why}")
    return cert


def canonical_int(value: object, where: str) -> int:
    """A canonical integer string's value."""
    if not isinstance(value, str) or not CANONICAL_INT.fullmatch(value):
        raise ValueError(f"{where}: {value!r} is not a canonical integer string <n>/1")
    return int(value[:-2])


def raw_literal(n: int) -> int:
    """The raw literal the emitter writes for n: n itself under `Int.ofNat`, -n - 1 under `Int.negSucc`."""
    return n if n >= 0 else -n - 1


def lean_int(value: object, where: str) -> str:
    """A canonical integer string as `_root_.Int.ofNat (nat_lit n)` or `_root_.Int.negSucc (nat_lit n)`:
    a constructor no namespace below the generated one can shadow, applied to a raw literal no
    `OfNat` instance elaborates."""
    n = canonical_int(value, where)
    return f"{INT_OFNAT if n >= 0 else INT_NEGSUCC} (nat_lit {raw_literal(n)})"


def lean_value(encoding: Encoding, value: object, where: str) -> str:
    """value as Lean text: an integer, or a structure instance with the encoding's fields in order."""
    if encoding == INT:
        return lean_int(value, where)
    keys = [key for key, _ in encoding]
    if not isinstance(value, dict) or set(value) != set(keys):
        got = sorted(value) if isinstance(value, dict) else type(value).__name__
        raise ValueError(f"{where}: keys {got} are not exactly {keys}")
    return "{ " + ", ".join(f"{field} := {lean_int(value[key], f'{where} field {key!r}')}" for key, field in encoding) + " }"


def sha256_text(raw: str) -> str:
    return hashlib.sha256(raw.encode("utf-8")).hexdigest()


def rows_of(entry: DecidedCertificate, raw: str) -> list[dict]:
    """The rows, after every schema check the emitter makes."""
    cert = strict_json(raw)
    if not isinstance(cert, dict):
        raise ValueError("root: not a JSON object")
    if set(cert) != entry.root_keys:
        raise ValueError(f"root: keys {sorted(cert)} are not exactly {sorted(entry.root_keys)}")
    if cert["schema"] != entry.schema:
        raise ValueError(f"root: key 'schema': {cert['schema']!r} is not {entry.schema!r}")
    rows = cert["steps"]
    if not isinstance(rows, list) or not rows:
        raise ValueError("root: key 'steps': not a non-empty list of rows")
    for i, row in enumerate(rows):
        if not isinstance(row, dict):
            raise ValueError(f"row {i}: not a JSON object")
        if set(row) != entry.row_keys:
            missing, extra = sorted(entry.row_keys - set(row)), sorted(set(row) - entry.row_keys)
            raise ValueError(f"row {i}: keys differ from the schema's: missing {missing}, extra {extra}")
        if type(row["step"]) is not int or row["step"] != i:
            raise ValueError(f"row {i}: key 'step': {row['step']!r} is not the row index {i}")
        if type(row[PASSED]) is not bool:
            raise ValueError(f"row {i}: key {PASSED!r}: {row[PASSED]!r} is not a JSON bool")
    return rows


def lean_list(items: list[str], indent: str) -> list[str]:
    """One item per line, the last closing the list."""
    return [f"{indent}{item}" + ("," if i < len(items) - 1 else "]") for i, item in enumerate(items)]


def emit(key: str, raw: str, namespace: str | None = None) -> str:
    """The Lean module for one certificate. `raw` is certificate.json's bytes decoded as strict
    UTF-8 with no newline translation, so the header's sha256 is the file's own. Raises ValueError,
    naming the row and key, on anything outside the schema (see the module docstring)."""
    entry = DECIDED_CERTIFICATES[key]
    ns = entry.module if namespace is None else namespace
    rows = rows_of(entry, raw)

    def col(i: int, column: str, encoding: Encoding) -> str:
        return lean_value(encoding, rows[i][column], f"row {i}: key {column!r}")

    n = len(rows)
    steps = [f"({col(i, PROPOSAL, entry.action)}, {col(i, FALLBACK, entry.action)}, {col(i, DISTURBANCE, entry.disturbance)})"
             for i in range(n)]
    states = [col(i, entry.state_key, entry.state) for i in range(n)] + [col(n - 1, entry.next_key, entry.state)]
    executed = [col(i, EXECUTED, entry.action) for i in range(n)]
    next_states = [col(i, entry.next_key, entry.state) for i in range(n)]
    passed = ", ".join(BOOL[row[PASSED]] for row in rows)
    inst, spec, tc = f"_root_.{entry.instance}", entry.spec, CERT_TYPE
    tail = f"_root_.List.tail ({tc}.states certificate)"
    lines = [
        f"-- Generated by tools/cert_to_lean.py from {entry.source}",
        f"-- (sha256 {sha256_text(raw)}). Do not edit: cert-literal-regeneration compares this file with a fresh emission.",
        "import FormalCore.CertCheck",
        f"import {entry.instance}",
        "",
        f"namespace {ns}",
        "",
        "-- Every global name below is `_root_.`-anchored and every numeral is a `nat_lit`, so no lookalike",
        "-- in a namespace below this one and no `OfNat` instance changes what they elaborate to. A macro",
        "-- or notation in the imported modules, or a name with an inner `_root_`, still can: CI's",
        "-- tools/cert_to_lean.py --check-terms compares the elaborated terms with certificate.json.",
        "",
        f"def certificate : {tc} {' '.join(entry.types)} where",
        f"  s0 := {states[0]}",
        "  steps := [",
        *lean_list(steps, "    "),
        "  states := [",
        *lean_list(states, "    "),
        f"  passed := [{passed}]",
        "  executed := [",
        *lean_list(executed, "    "),
        "",
        f"def nextStates : _root_.List {entry.types[0]} := [",
        *lean_list(next_states, "  "),
        "",
        "theorem certificate_checks :",
        f"    {tc}.checkAtB ({spec}) {inst}.certVd {inst}.certSafeB {inst}.certS0 certificate = {BOOL[True]} ∧",
        f"      nextStates = {tail} := by",
        "  decide",
        "",
        "/-- The committed certificate is the gate's run from the case's pinned initial state, whose",
        "    value the statement gives, and its next-state column is its states' tail. -/",
        "theorem certificate_decided :",
        f"    {inst}.certS0 = {entry.s0_value} ∧",
        f"      {tc}.HoldsAt ({spec}) {inst}.certS0 certificate ∧",
        f"      nextStates = {tail} :=",
        f"  ⟨_root_.rfl, {tc}.checkAtB_sound _ _ _ (fun d => ({inst}.certVd_iff d).mp)",
        f"    (fun s => ({inst}.certSafeB_iff s).mp) _ _ certificate_checks.1, certificate_checks.2⟩",
        "",
        "/-- Every state the certificate claims is safe, from the case's `CertSound` alone. -/",
        f"theorem certificate_states_safe : ∀ s ∈ {tc}.states certificate, {entry.safe} s :=",
        f"  certificate_decided.2.1.holds.states_safe ({entry.sound})",
        "",
        f"end {ns}",
        "",
    ]
    return "\n".join(lines)


def term_int(value: object, where: str) -> str:
    """A canonical integer string as tools/CertTerms.lean prints the literal the emitter writes for it."""
    n = canonical_int(value, where)
    return f"({(INT_OFNAT if n >= 0 else INT_NEGSUCC).removeprefix('_root_.')} {raw_literal(n)})"


def term_value(encoding: Encoding, type_name: str, value: object, where: str) -> str:
    """value as CertTerms.lean prints it: an integer, or the structure's constructor applied to its
    fields in the encoding's order, which is the structure's own."""
    if encoding == INT:
        return term_int(value, where)
    keys = [key for key, _ in encoding]
    if not isinstance(value, dict) or set(value) != set(keys):
        got = sorted(value) if isinstance(value, dict) else type(value).__name__
        raise ValueError(f"{where}: keys {got} are not exactly {keys}")
    return f"({type_name}.mk " + " ".join(term_int(value[key], f"{where} field {key!r}") for key in keys) + ")"


def term_list(element_type: str, items: list[str]) -> str:
    """A list as CertTerms.lean prints it: `List.cons` applications ending in `List.nil`."""
    return "".join(f"(List.cons.{{0}} {element_type} {item} " for item in items) + f"(List.nil.{{0}} {element_type})" + ")" * len(items)


def expected_terms(key: str, raw: str, module: str | None = None) -> str:
    """What tools/CertTerms.lean must print for the table entry `key`, given its certificate's JSON
    `raw` (as `emit` takes it) and the module to load (default the table's): the `certificate`
    literal and `nextStates`, derived from the JSON column by column; the types of
    `certificate_checks`, the headline `certificate_decided` and `certificate_states_safe`, the
    table's `checks_type`, `headline_type` and `safe_type`; and each constant's axioms,
    `TERM_AXIOMS`. The constants are in the table's namespace. Raises ValueError as `emit` does.
    tools/cert_to_lean.py --check-terms compares the two with `term_differences`."""
    entry = DECIDED_CERTIFICATES[key]
    rows = rows_of(entry, raw)
    state_t, action_t, dist_t = (t.removeprefix("_root_.") for t in entry.types)
    cert_t = CERT_TYPE.removeprefix("_root_.")

    def col(i: int, column: str, encoding: Encoding, type_name: str) -> str:
        return term_value(encoding, type_name, rows[i][column], f"row {i}: key {column!r}")

    n = len(rows)
    pair_t = f"(Prod.{{0, 0}} {action_t} {dist_t})"
    step_t = f"(Prod.{{0, 0}} {action_t} {pair_t})"
    steps = [f"(Prod.mk.{{0, 0}} {action_t} {pair_t} {col(i, PROPOSAL, entry.action, action_t)} "
             f"(Prod.mk.{{0, 0}} {action_t} {dist_t} {col(i, FALLBACK, entry.action, action_t)} "
             f"{col(i, DISTURBANCE, entry.disturbance, dist_t)}))" for i in range(n)]
    states = [col(i, entry.state_key, entry.state, state_t) for i in range(n)] + [col(n - 1, entry.next_key, entry.state, state_t)]
    passed = [BOOL[row[PASSED]].removeprefix("_root_.") for row in rows]
    executed = [col(i, EXECUTED, entry.action, action_t) for i in range(n)]
    next_states = [col(i, entry.next_key, entry.state, state_t) for i in range(n)]
    certificate = (f"({cert_t}.mk {state_t} {action_t} {dist_t} {states[0]} {term_list(step_t, steps)} "
                   f"{term_list(state_t, states)} {term_list('Bool', passed)} {term_list(action_t, executed)})")
    ns = entry.module
    lines = [f"CASE {entry.module if module is None else module} {ns}"]
    for name, kind, typ, value in (
            ("certificate", "def", f"({cert_t} {state_t} {action_t} {dist_t})", certificate),
            ("nextStates", "def", f"(List.{{0}} {state_t})", term_list(state_t, next_states)),
            ("certificate_checks", "theorem", entry.checks_type, None),
            ("certificate_decided", "theorem", entry.headline_type, None),
            ("certificate_states_safe", "theorem", entry.safe_type, None)):
        lines += [f"CONST {ns}.{name} {kind}", f"TYPE {typ}", *([f"VALUE {value}"] if value is not None else []),
                  f"AXIOMS {TERM_AXIOMS[name]}"]
    lines.append("END")
    return "\n".join(lines) + "\n"


def term_excerpt(line: str, j: int) -> str:
    """`line` quoted, for a message about its character `j`. An AXIOMS line is shown whole: cut
    after a whole name, a list reads like a complete set Lean did not print (review F2). Any other
    line shows 30 characters on either side of `j`, with `...` outside the quotes where that cuts it."""
    if line.startswith("AXIOMS "):
        return repr(line)
    lo, hi = max(0, j - 30), j + 30
    return ("..." if lo > 0 else "") + repr(line[lo:hi]) + ("..." if hi < len(line) else "")


def term_differences(expected: str, printed: str) -> list[str]:
    """Each line where CertTerms.lean's output `printed` differs from `expected`, named by its
    constant, with the first differing character and an excerpt of both (`term_excerpt`). Empty if
    they are equal."""
    want, got = expected.split("\n"), printed.split("\n")
    out: list[str] = []
    label = "output"
    for i, (w, g) in enumerate(zip(want, got), 1):
        head = w.split(" ", 2)
        if head[0] in ("CASE", "CONST") and len(head) > 1:
            label = head[1]
        if w != g:
            j = next((k for k, (a, b) in enumerate(zip(w, g)) if a != b), min(len(w), len(g)))
            what = f"{head[0]} of {label}" if head[0] in ("TYPE", "VALUE", "AXIOMS") else head[0]
            out.append(f"line {i} ({what}) differs at character {j + 1}: expected {term_excerpt(w, j)}, "
                       f"Lean printed {term_excerpt(g, j)}")
    if len(want) != len(got):
        out.append(f"expected {len(want)} lines, Lean printed {len(got)}")
    return out


HEADLINE_LINE = re.compile(r"HEADLINE (\S+) module=(\S+) (general|closed) vars=([0-9]+) insts=([0-9]+) hyps=([0-9]+) "
                           r"atoms=([0-9]+) levels=(\S+)")
BINDER_KINDS = ("VAR", "INST", "HYP", "FIELD", "LET")


def headline_record(report: str, name: str) -> dict:
    """The axiom report's record for headline `name`, in the format tools/gen_metrics.py parses:
    one `HEADLINE <name> module=…` line, then binder lines, `CONCL …`, `AXIOMS …` and `END`.
    Returns its line, module, class, counts, binder lines, conclusion and axioms (`-` is none).
    Raises ValueError on a missing, duplicated or malformed record. Lines end at LF only, as Lean
    writes them: a CR stays in its line, so a CRLF copy of the report has no well-formed record."""
    lines = report.split("\n")
    starts = [i for i, line in enumerate(lines) if line.startswith(f"HEADLINE {name} ")]
    if not starts:
        raise ValueError(f"no HEADLINE record for {name}")
    if len(starts) > 1:
        raise ValueError(f"{len(starts)} HEADLINE records for {name}")
    head = lines[starts[0]]
    m = HEADLINE_LINE.fullmatch(head)
    if not m or m[1] != name:
        raise ValueError(f"malformed HEADLINE line for {name}: {head!r}")
    record = {"line": head, "module": m[2], "class": m[3], "vars": int(m[4]), "insts": int(m[5]), "hyps": int(m[6]),
              "atoms": int(m[7]), "levels": m[8], "binders": [], "concl": None, "axioms": None}
    for line in lines[starts[0] + 1:]:
        kind = line.split(" ", 1)[0]
        if kind == "END" and line == "END" and record["axioms"] is not None:
            return record
        if kind in BINDER_KINDS and record["concl"] is None and " : " in line:
            record["binders"].append(line)
        elif kind == "CONCL" and line.startswith("CONCL ") and record["concl"] is None:
            record["concl"] = line[len("CONCL "):]
        elif kind == "AXIOMS" and line.startswith("AXIOMS ") and record["concl"] is not None and record["axioms"] is None:
            axioms = line[len("AXIOMS "):]
            record["axioms"] = [] if axioms == "-" else axioms.split(",")
        else:
            raise ValueError(f"malformed record for {name}: unexpected line {line!r}")
    raise ValueError(f"malformed record for {name}: no END")


def module_row(report: str, module: str) -> bool:
    """Whether the axiom report has a `MODULE <module> <general> <closed> <Classical.choice>` row."""
    row = re.compile(rf"MODULE {re.escape(module)} [0-9]+ [0-9]+ [0-9]+")
    return any(row.fullmatch(line) for line in report.split("\n"))
