#!/usr/bin/env python3
"""Tests for python/formal_core/cert_lean.py and tools/cert_to_lean.py (ADR 0006). No Lean.

The emitter regenerates the committed modules byte for byte; it accepts only canonical integer
strings in the columns it reads and only the table's schema, and makes no semantic check (a
reordered certificate emits and fails `lake build`). The decode test reads the emitted literal
back with a decoder written here and compares it with the JSON row by row, on the committed
certificates and on the self-test's column probes: in a committed certificate the state and
next-state columns agree link by link and the gate columns agree with the gate, so only a payload
where they disagree shows a column filled from the wrong key, and no Lean check sees that while
the result is still a gate run. The header's pin is the table's, never row 0's. Every name the
emitted text and the self-test's appended runs write is `_root_.`-anchored and every numeral is a
`nat_lit`, which defeats lookalikes in a namespace below the generated one and `OfNat` instances
(the self-test's decoy_namespace and decoy_ofnat runs show it in Lean). It does not defeat a macro
or a name with an inner `_root_` in the import closure, so the bytes alone do not fix the meaning:
expected_terms derives what tools/CertTerms.lean must print for the elaborated terms (the literal
and nextStates, read back here by a second decoder and compared with the JSON; the three theorems'
types; every constant's axioms, exactly), and term_differences and the CLI's --check-terms compare
it with Lean's output (the self-test's decoy_macro, decoy_root, decoy_axiom and decoy_statement
runs show it in Lean, and its printer test that the printed form keeps different terms apart).
The sentinel the decoys use keeps the field's sign and is free in the module. headline_record reads
one axiom report record strictly, LF lines only. The CLI's --check fails on an edited, stale,
missing or stray module, and --emit reports the emitter's message.
"""

from __future__ import annotations

import contextlib
import copy
import hashlib
import io
import importlib.util
import json
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))
from formal_core import cert_lean  # noqa: E402
from formal_core import validate as v  # noqa: E402

CLI = ROOT / "tools" / "cert_to_lean.py"
GSAI = "formal-safeguarded-ai/gsai-01-simplex-shield"
FUSION = "formal-fusion/fusion-01-torax-cbf-shield"
FIXTURE = ROOT / "python" / "tests" / "fixtures" / "metrics" / "axiom_report.out"


def load_cli():
    spec = importlib.util.spec_from_file_location("cert_to_lean", CLI)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


cli = load_cli()


def raw(key: str) -> str:
    return (ROOT / cert_lean.DECIDED_CERTIFICATES[key].source).read_bytes().decode("utf-8")


def cert(key: str) -> dict:
    return json.loads(raw(key))


def dump(payload: dict) -> str:
    return json.dumps(payload, indent=2) + "\n"


# The JSON-key-to-Lean-field maps, written out here, not read from the table.
FIELDS = {
    GSAI: None,
    FUSION: {"state": {"ne": "ne", "w_th": "wTh", "ip": "ip", "q0": "q0"},
             "action": {"d_fuel": "dFuel", "d_heat": "dHeat", "d_ip": "dIp"},
             "disturbance": {"d_ne": "dNe", "d_w_th": "dWTh", "d_q0": "dQ0"}},
}
COLUMNS = {GSAI: ("x", "x_next"), FUSION: ("state", "state_next")}

TOKEN = re.compile(r"\s*(_root_\.Int\.ofNat|_root_\.Int\.negSucc|_root_\.Bool\.true|_root_\.Bool\.false|nat_lit|[0-9]+"
                   r"|[A-Za-z][A-Za-z0-9]*|:=|[{}(),\[\]])")


def parse_lean_value(text: str):
    """A Lean term of the emitter's literal grammar: `_root_.Int.ofNat (nat_lit n)`,
    `_root_.Int.negSucc (nat_lit n)`, `_root_.Bool.true`/`false`, a tuple, a list, or a named-field
    structure, as Python ints, bools, tuples, lists and dicts."""
    tokens: list[str] = []
    pos = 0
    while pos < len(text):
        m = TOKEN.match(text, pos)
        if not m:
            if text[pos:].strip() == "":
                break
            raise AssertionError(f"cannot read {text[pos:pos + 40]!r}")
        tokens.append(m.group(1))
        pos = m.end()

    def value(i: int):
        t = tokens[i]
        if t in ("_root_.Int.ofNat", "_root_.Int.negSucc"):
            assert tokens[i + 1 : i + 3] == ["(", "nat_lit"] and tokens[i + 4] == ")", tokens[i : i + 5]
            n = int(tokens[i + 3])
            return (n if t == "_root_.Int.ofNat" else -n - 1), i + 5
        if t in ("(", "["):
            close = ")" if t == "(" else "]"
            items = []
            i += 1
            while True:
                item, i = value(i)
                items.append(item)
                if tokens[i] == ",":
                    i += 1
                    continue
                assert tokens[i] == close, tokens[i]
                return (tuple(items) if t == "(" else items), i + 1
        if t == "{":
            out = {}
            i += 1
            while True:
                field = tokens[i]
                assert tokens[i + 1] == ":=", tokens[i + 1]
                out[field], i = value(i + 2)
                if tokens[i] == ",":
                    i += 1
                    continue
                assert tokens[i] == "}", tokens[i]
                return out, i + 1
        if t in ("_root_.Bool.true", "_root_.Bool.false"):
            return t == "_root_.Bool.true", i + 1
        raise AssertionError(f"unexpected token {t!r}")

    result, end = value(0)
    assert end == len(tokens), tokens[end:]
    return result


def decode(text: str) -> dict:
    """The emitted `certificate` fields and `nextStates`, read back from the module text."""
    lines = text.splitlines()
    start = next(i for i, line in enumerate(lines) if line.startswith("def certificate : _root_.FormalCore.Shield.TraceCertificate "))
    fields: dict[str, str] = {}
    i = start + 1
    current = None
    while lines[i].startswith("  "):
        m = re.match(r"  (s0|steps|states|passed|executed) := (.*)", lines[i])
        if m:
            current = m.group(1)
            fields[current] = m.group(2)
        else:
            fields[current] += lines[i]
        i += 1
    out = {name: parse_lean_value(body) for name, body in fields.items()}
    ns_start = next(i for i, line in enumerate(lines) if line.startswith("def nextStates : _root_.List "))
    body = lines[ns_start].split(":= ", 1)[1]
    j = ns_start + 1
    while lines[j].startswith("  "):
        body += lines[j]
        j += 1
    out["nextStates"] = parse_lean_value(body)
    return out


def json_value(key: str, kind: str, value):
    """A JSON value as the decoder's Python value: an int, or a dict keyed by Lean field."""
    fields = FIELDS[key]
    if fields is None:
        assert re.fullmatch(r"-?[0-9]+/1", value), value
        return int(value[:-2])
    return {fields[kind][k]: int(val[:-2]) for k, val in value.items()}


def expected_columns(key: str, payload: dict) -> dict:
    rows = payload["steps"]
    sk, nk = COLUMNS[key]
    state = [json_value(key, "state", r[sk]) for r in rows]
    nxt = [json_value(key, "state", r[nk]) for r in rows]
    return {
        "s0": state[0],
        "steps": [(json_value(key, "action", r["u_prop"]), json_value(key, "action", r["u_fallback"]),
                   json_value(key, "disturbance", r["d_actual"])) for r in rows],
        "states": state + [nxt[-1]],
        "passed": [r["prop_certified"] for r in rows],
        "executed": [json_value(key, "action", r["u_exec"]) for r in rows],
        "nextStates": nxt,
    }


# The keywords and holes the emitter's template uses; any other identifier must be `_root_.`-anchored,
# a declaration of the text's own, a bound variable, or a field name.
KEYWORDS = {"def", "theorem", "example", "where", "by", "decide", "fun", "let", "nat_lit", "_"}
LEAN_TOKEN = re.compile(r"(?P<proj>\.(?:[0-9]+|[A-Za-z_][\w']*))|(?P<ident>[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*)"
                        r"|(?P<num>[0-9]+)|(?P<assign>:=)|(?P<other>\S)")


def unanchored(text: str) -> list[str]:
    """The identifiers and numerals in Lean text that could mean something else under another import
    closure: an identifier that is not `_root_.`-anchored, a keyword, a single-component name the
    text declares (`def`/`theorem`), binds (`fun`, `∀`, `let`) or assigns as a field (`f :=`), or a
    projection; and a numeral not right after `nat_lit`. Comments and the `import`, `namespace`
    and `end` lines, which name modules and namespaces rather than terms, are skipped."""
    body = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    body = "\n".join(re.sub(r"--.*", "", line) for line in body.split("\n")
                     if not re.match(r"(import|namespace|end) ", line))
    tokens = [(m.lastgroup, m.group()) for m in LEAN_TOKEN.finditer(body)]
    own, bound = set(), set()
    for i, (kind, tok) in enumerate(tokens):
        prev = tokens[i - 1][1] if i else ""
        if kind == "ident" and prev in ("def", "theorem", "let", "∀"):
            (own if prev in ("def", "theorem") else bound).add(tok)
        if kind == "ident" and prev == "fun":
            bound.add(tok)
    bad = []
    for i, (kind, tok) in enumerate(tokens):
        prev = tokens[i - 1][1] if i else ""
        nxt = tokens[i + 1][0] if i + 1 < len(tokens) else ""
        if kind == "num" and prev != "nat_lit":
            bad.append(tok)
        elif kind == "ident" and not (tok.startswith("_root_.") or tok in KEYWORDS or tok in own | bound or
                                      ("." not in tok and nxt == "assign")):
            bad.append(tok)
    return bad


class EmitTests(unittest.TestCase):
    def test_committed_modules_regenerate(self) -> None:
        """emit of each committed JSON is the committed module, byte for byte, and deterministic.
        The header's hash is the JSON file's own sha256."""
        for key, entry in cert_lean.DECIDED_CERTIFICATES.items():
            with self.subTest(case=entry.case):
                text = cert_lean.emit(key, raw(key))
                self.assertEqual(text.encode("utf-8"), (ROOT / entry.path).read_bytes())
                self.assertEqual(text, cert_lean.emit(key, raw(key)))
                sha = hashlib.sha256((ROOT / entry.source).read_bytes()).hexdigest()
                self.assertEqual(text.splitlines()[1].split()[2].rstrip(")."), sha)
                self.assertTrue(text.endswith(f"end {entry.module}\n"))
                self.assertFalse(any(line != line.rstrip() for line in text.splitlines()))
                self.assertNotIn("\r", text)

    def test_integer_encoding(self) -> None:
        for value, lean in (("0/1", "_root_.Int.ofNat (nat_lit 0)"), ("5/1", "_root_.Int.ofNat (nat_lit 5)"),
                            ("-1/1", "_root_.Int.negSucc (nat_lit 0)"), ("-20/1", "_root_.Int.negSucc (nat_lit 19)")):
            with self.subTest(value=value):
                self.assertEqual(cert_lean.lean_int(value, "here"), lean)

    def test_names_anchored_and_numerals_raw(self) -> None:
        """Every identifier the committed modules and the self-test's appended runs write, other than
        their own declarations, bound variables and field names, is `_root_.`-anchored, and every
        numeral is a `nat_lit`; the template opens no namespace. A name written relative to the
        generated namespace, or a numeral, could be taken over by a lookalike or an `OfNat` instance
        in an imported module, with the bytes unchanged (verifiers' F1/F2, 2026-10-31)."""
        for key, entry in cert_lean.DECIDED_CERTIFICATES.items():
            tag = entry.module.rpartition(".")[2]
            texts = {"committed": cert_lean.emit(key, raw(key))}
            for variant in ("unless_reversed", "unsafe_state", "unsafe_start"):
                ns = f"CertSelfTest.{tag}.{variant}"
                texts[variant] = cert_lean.emit(key, raw(key), ns) + cli.appended_runs(entry, ns, variant)
            for what, text in texts.items():
                with self.subTest(case=entry.case, text=what):
                    self.assertEqual(unanchored(text), [])
                    self.assertNotRegex(text, r"(?m)^\s*open\b")
            # The checker sees what it must: the old template's forms.
            for old in ("certificate.states.tail", "Int.ofNat 100", "= true", "TraceCertificate.checkAtB",
                        "certificate.HoldsAt", "FormalInstances.Gsai01.certS0", "nat_lit 5 + 1"):
                with self.subTest(case=entry.case, planted=old):
                    self.assertNotEqual(unanchored(f"theorem t : ({old}) := by\n  decide\n"), [])

    def test_strictness(self) -> None:
        """Each malformed input raises ValueError naming the row or key; a half in a column the
        emitter does not read does not."""
        base = cert(GSAI)

        def payload(edit) -> str:
            p = copy.deepcopy(base)
            edit(p)
            return dump(p)

        cases: list[tuple[str, str, str]] = []
        for bad in ("1/2", "4/2", "-0/1", "5", 5):
            cases.append((f"x = {bad!r}", payload(lambda p, bad=bad: p["steps"][3].__setitem__("x", bad)), r"^row 3: key 'x': "))
        for column in ("x_next", "u_prop", "u_fallback", "d_actual", "u_exec"):
            cases.append((f"{column} = '1/2'", payload(lambda p, c=column: p["steps"][7].__setitem__(c, "1/2")), rf"^row 7: key '{column}': "))
        dup = raw(GSAI).replace('"x": "100/1",', '"x": "100/1",\n      "x": "100/1",', 1)
        cases.append(("duplicate key", dup, r"^row 0: duplicate JSON key 'x'$"))
        cases.append(("NaN", raw(GSAI).replace('"b_curr": "0/1"', '"b_curr": NaN', 1), r"^row 0: key 'b_curr': non-standard JSON constant 'NaN'$"))
        cases.append(("malformed", raw(GSAI)[:-5], r"^malformed JSON: "))
        cases.append(("extra row key", payload(lambda p: p["steps"][2].__setitem__("extra", "0/1")), r"^row 2: keys differ .*extra \['extra'\]"))
        cases.append(("missing row key", payload(lambda p: p["steps"][2].pop("b_next")), r"^row 2: keys differ .*missing \['b_next'\]"))
        cases.append(("extra root key", payload(lambda p: p.__setitem__("extra", 1)), r"^root: keys .* are not exactly"))
        cases.append(("wrong schema", payload(lambda p: p.__setitem__("schema", "gsai-01-simplex-shield-v2")), r"^root: key 'schema': "))
        cases.append(("R1: reversed, not renumbered", payload(lambda p: p.__setitem__("steps", p["steps"][::-1])), r"^row 0: key 'step': 39 is not the row index 0$"))
        cases.append(("step: true", payload(lambda p: p["steps"][0].__setitem__("step", True)), r"^row 0: key 'step': True "))
        cases.append(("prop_certified: 1", payload(lambda p: p["steps"][4].__setitem__("prop_certified", 1)), r"^row 4: key 'prop_certified': 1 is not a JSON bool$"))
        cases.append(("zero rows", payload(lambda p: p.__setitem__("steps", [])), r"^root: key 'steps': "))
        fusion = cert(FUSION)
        f_extra = copy.deepcopy(fusion)
        f_extra["steps"][5]["state"]["extra"] = "0/1"
        cases.append(("structure keys", dump(f_extra), r"^row 5: key 'state': keys \[.*\] are not exactly \['ne', 'w_th', 'ip', 'q0'\]$"))
        f_half = copy.deepcopy(fusion)
        f_half["steps"][6]["d_actual"]["d_w_th"] = "1/2"
        cases.append(("structure field", dump(f_half), r"^row 6: key 'd_actual' field 'd_w_th': '1/2' is not a canonical"))
        for what, text, message in cases:
            with self.subTest(what=what):
                key = FUSION if what.startswith("structure") else GSAI
                with self.assertRaisesRegex(ValueError, message):
                    cert_lean.emit(key, text)
        # Unread columns may hold halves: the committed world.alpha is "1/2", and so may a slack.
        self.assertEqual(base["world"]["alpha"], "1/2")
        cert_lean.emit(GSAI, payload(lambda p: p["steps"][0].__setitem__("certificate_slack", "1/2")))

    def test_no_semantic_check(self) -> None:
        """R2 and R3 emit: chaining and the gate are Lean's to check."""
        for key in (GSAI, FUSION):
            probes = {name: payload for name, payload, _ in v.order_probes(cert(key))}
            for name in ("reorder_rows", "reorder_keep_init"):
                with self.subTest(case=key, probe=name):
                    self.assertNotEqual(cert_lean.emit(key, probes[name]), cert_lean.emit(key, raw(key)))

    def test_decode_matches_json(self) -> None:
        """The decoder above reads back exactly the JSON's columns, row by row, on the committed
        certificates and the five column probes (the check on the emitter's column map)."""
        for key, entry in cert_lean.DECIDED_CERTIFICATES.items():
            base = cert(key)
            n = len(base["steps"])
            self.assertEqual(n, {GSAI: 40, FUSION: 50}[key])
            payloads = [("committed", raw(key)), *cli.column_probes(base, entry)]
            self.assertEqual([name for name, _ in payloads[1:]], ["state_only", "next_only", "last_next", "flip_passed", "exec_tamper"])
            for name, payload in payloads:
                with self.subTest(case=entry.case, payload=name):
                    got = decode(cert_lean.emit(key, payload))
                    want = expected_columns(key, json.loads(payload))
                    self.assertEqual(got, want)
                    for column in ("steps", "passed", "executed", "nextStates"):
                        self.assertEqual(len(got[column]), n)
                    self.assertEqual(len(got["states"]), n + 1)

    def test_decoder_sees_a_wrong_column_map(self) -> None:
        """The decode test fails an emitter that writes nextStates as the states' tail, or drops the
        last row: on a column probe, not on the committed certificate."""
        key, entry = GSAI, cert_lean.DECIDED_CERTIFICATES[GSAI]
        probes = dict(cli.column_probes(cert(key), entry))
        text = cert_lean.emit(key, probes["next_only"])
        lines = text.splitlines()
        start = lines.index("def nextStates : _root_.List _root_.Int := [")
        states = decode(text)["states"][1:]
        lines[start + 1 : start + 41] = [f"  {cert_lean.lean_int(f'{s}/1', 'here')}" + ("," if i < 39 else "]") for i, s in enumerate(states)]
        wrong = decode("\n".join(lines))
        self.assertNotEqual(wrong, expected_columns(key, json.loads(probes["next_only"])))
        committed = decode(cert_lean.emit(key, raw(key)))
        self.assertEqual(committed["nextStates"], committed["states"][1:])

    def test_pin_is_the_tables(self) -> None:
        """The headline's `certS0 = …` comes from the table: a payload whose row 0 state differs
        changes `s0 := …` and leaves the pin line as it is."""
        for key, entry in cert_lean.DECIDED_CERTIFICATES.items():
            with self.subTest(case=entry.case):
                moved = dict((name, p) for name, p, _ in v.order_probes(cert(key)))["initial_state_tamper"]
                a, b = cert_lean.emit(key, raw(key)).splitlines(), cert_lean.emit(key, moved).splitlines()
                pin = f"    _root_.{entry.instance}.certS0 = {entry.s0_value} ∧"
                self.assertIn(pin, a)
                self.assertIn(pin, b)
                s0 = next(i for i, line in enumerate(a) if line.startswith("  s0 := "))
                self.assertNotEqual(a[s0], b[s0])
                self.assertNotIn("certS0 = " + b[s0][len("  s0 := "):], "\n".join(b))


class HeadlineRecordTests(unittest.TestCase):
    NAME = "FormalInstances.Certificates.Gsai01.certificate_decided"

    def test_reads_the_fixture_records(self) -> None:
        report = FIXTURE.read_text(encoding="utf-8")
        for entry in cert_lean.DECIDED_CERTIFICATES.values():
            with self.subTest(case=entry.case):
                rec = cert_lean.headline_record(report, f"{entry.module}.certificate_decided")
                self.assertEqual(rec["module"], entry.module)
                self.assertEqual(rec["class"], "closed")
                self.assertEqual((rec["vars"], rec["insts"], rec["hyps"], rec["atoms"], rec["levels"]), (0, 0, 0, 0, "-"))
                self.assertEqual(rec["binders"], [])
                self.assertEqual(rec["concl"], entry.concl)
                self.assertEqual(rec["axioms"], ["propext"])
                self.assertTrue(cert_lean.module_row(report, entry.module))
        self.assertFalse(cert_lean.module_row(report, "FormalInstances.Certificates.Nope"))

    def test_strict(self) -> None:
        head = f"HEADLINE {self.NAME} module=FormalInstances.Certificates.Gsai01 closed vars=0 insts=0 hyps=0 atoms=0 levels=-"
        good = f"{head}\nCONCL a = a\nAXIOMS -\nEND\n"
        rec = cert_lean.headline_record("MODULE X 1 2 0\n" + good, self.NAME)
        self.assertEqual((rec["concl"], rec["axioms"], rec["line"]), ("a = a", [], head))
        general = (f"HEADLINE {self.NAME} module=M general vars=1 insts=0 hyps=1 atoms=1 levels=-\nVAR x : Int\nHYP h : x = 1\n"
                   "CONCL x = 1\nAXIOMS Quot.sound,propext\nEND\n")
        rec = cert_lean.headline_record(general, self.NAME)
        self.assertEqual((rec["binders"], rec["axioms"]), (["VAR x : Int", "HYP h : x = 1"], ["Quot.sound", "propext"]))
        bad = {
            "missing": "MODULE X 1 2 0\n",
            "duplicated": good + good,
            "a HYP line": f"{head}\nCONCL a = a\nHYP h : p\nAXIOMS -\nEND\n",
            "no END": f"{head}\nCONCL a = a\nAXIOMS -\n",
            "no CONCL": f"{head}\nAXIOMS -\nEND\n",
            "two CONCL": f"{head}\nCONCL a\nCONCL b\nAXIOMS -\nEND\n",
            "malformed HEADLINE": f"HEADLINE {self.NAME} module=M closed vars=x\nCONCL a\nAXIOMS -\nEND\n",
            "a stray line": f"{head}\nCONCL a\nAXIOMS -\nsomething\nEND\n",
        }
        for what, report in bad.items():
            with self.subTest(what=what), self.assertRaises(ValueError):
                cert_lean.headline_record(report, self.NAME)
        # A record with binders is read; whether a headline may have them is the caller's call.
        rec = cert_lean.headline_record(f"{head}\nHYP h : p\nCONCL a = a\nAXIOMS -\nEND\n", self.NAME)
        self.assertEqual(rec["binders"], ["HYP h : p"])


def run_cli(script: pathlib.Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run([sys.executable, "-I", "-B", str(script), *args], capture_output=True, text=True)


class CliTests(unittest.TestCase):
    def copy_tree(self, dest: pathlib.Path) -> pathlib.Path:
        """The files --check reads, at their paths: the CLI, the emitter's package, the two
        certificates and the generated modules."""
        shutil.copytree(ROOT / "python" / "formal_core", dest / "python" / "formal_core",
                        ignore=shutil.ignore_patterns("__pycache__"))
        (dest / "tools").mkdir()
        shutil.copy2(CLI, dest / "tools" / "cert_to_lean.py")
        for entry in cert_lean.DECIDED_CERTIFICATES.values():
            for rel in (entry.source, entry.path):
                (dest / rel).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(ROOT / rel, dest / rel)
        return dest / "tools" / "cert_to_lean.py"

    def test_check_passes_on_the_tree(self) -> None:
        res = run_cli(CLI, "--check")
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertEqual(res.stdout, "OK: 2 decided certificate(s) regenerate byte for byte; FormalInstances/Certificates/ holds no other file\n")

    def test_check_fails(self) -> None:
        gsai = cert_lean.DECIDED_CERTIFICATES[GSAI]
        r2 = dict((name, p) for name, p, _ in v.order_probes(cert(GSAI)))["reorder_rows"]

        def edit_module(dest: pathlib.Path) -> None:
            path = dest / gsai.path
            path.write_text(path.read_text(encoding="utf-8").replace("s0 := _root_.Int.ofNat (nat_lit 100)", "s0 := _root_.Int.ofNat (nat_lit 101)", 1),
                            encoding="utf-8")

        def r2_json(dest: pathlib.Path) -> None:
            (dest / gsai.source).write_text(r2, encoding="utf-8")

        def stray_dir(dest: pathlib.Path) -> None:
            (dest / "FormalInstances" / "Certificates" / "Sub").mkdir()

        def stray_link(dest: pathlib.Path) -> None:
            (dest / "FormalInstances" / "Certificates" / "Link.lean").symlink_to(dest / gsai.path)

        def bad_json(dest: pathlib.Path) -> None:
            (dest / gsai.source).write_text(raw(GSAI).replace('"x": "100/1"', '"x": "1/2"', 1), encoding="utf-8")

        variants = {
            "a one-character edit": (edit_module, rf"^FAIL {re.escape(gsai.path)}: differs from its emission of .* at line 14; "),
            "an R2 certificate.json": (r2_json, rf"^FAIL {re.escape(gsai.path)}: differs from its emission of "),
            "a deleted module": (lambda d: (d / gsai.path).unlink(), rf"^FAIL {re.escape(gsai.path)}: missing; "),
            "a stray module": (lambda d: (d / "FormalInstances" / "Certificates" / "Extra.lean").write_text("-- x\n", encoding="utf-8"),
                               r"^FAIL FormalInstances/Certificates/Extra\.lean: not a module of "),
            "a subdirectory": (stray_dir, r"^FAIL FormalInstances/Certificates/Sub: a subdirectory "),
            "a symlink": (stray_link, r"^FAIL FormalInstances/Certificates/Link\.lean: a symlink "),
            "an emitter error": (bad_json, rf"^FAIL {re.escape(gsai.path)}: {re.escape(gsai.source)} cannot be emitted: row 0: key 'x': "),
        }
        for what, (edit, pattern) in variants.items():
            with self.subTest(what=what), tempfile.TemporaryDirectory() as tmp:
                script = self.copy_tree(pathlib.Path(tmp))
                self.assertEqual(run_cli(script, "--check").returncode, 0)
                edit(pathlib.Path(tmp))
                res = run_cli(script, "--check")
                self.assertEqual(res.returncode, 1, res.stdout)
                self.assertRegex(res.stdout.splitlines()[0], pattern)
                self.assertFalse(any(line.startswith("OK") for line in res.stdout.splitlines()))

    def test_emit(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            r1 = pathlib.Path(tmp) / "r1.json"
            base = cert(GSAI)
            r1.write_text(dump({**base, "steps": base["steps"][::-1]}), encoding="utf-8")
            out = pathlib.Path(tmp) / "out.lean"
            res = run_cli(CLI, "--emit", "gsai-01", str(r1), str(out))
            self.assertEqual(res.returncode, 1)
            self.assertIn("row 0: key 'step': 39 is not the row index 0", res.stdout)
            self.assertFalse(out.exists())
            good = pathlib.Path(tmp) / "good.json"
            good.write_bytes((ROOT / cert_lean.DECIDED_CERTIFICATES[FUSION].source).read_bytes())
            res = run_cli(CLI, "--emit", FUSION, str(good), str(out), "--namespace", "Scratch.Fusion")
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            self.assertEqual(out.read_text(encoding="utf-8"), cert_lean.emit(FUSION, raw(FUSION), "Scratch.Fusion"))
            self.assertNotEqual(run_cli(CLI, "--check", "--namespace", "X").returncode, 0)

    def test_self_test_variants(self) -> None:
        """Without Lean: the self-test's 16 `decide` runs per case (TermControlTests covers its four
        term controls and its printer test), their namespaces, and the line each mutant's `decide` error must name. The
        two negative controls put their attack between the emitted module's imports and its
        namespace, and emit a certificate the attack would pass:
        decoy_namespace's last disturbance is outside the valid box, with the next state the step
        gives; decoy_ofnat's last next state is a sentinel numeral its instance maps to the
        committed value."""
        for key, entry in cert_lean.DECIDED_CERTIFICATES.items():
            runs = cli.variants(key, entry)
            names = [name for name, _, _ in runs]
            self.assertEqual(names, ["control", "unless_reversed", "reorder_rows", "reorder_keep_init", "reorder_mid", "reorder_last",
                                     "initial_state_tamper", "state_only", "next_only", "last_next", "flip_passed", "exec_tamper",
                                     "unsafe_state", "unsafe_start", "decoy_namespace", "decoy_ofnat"])
            tag = entry.module.rpartition(".")[2]
            for name, text, line in runs:
                with self.subTest(case=entry.case, variant=name):
                    self.assertIn(f"namespace CertSelfTest.{tag}.{name}\n", text)
                    self.assertEqual(line is None, name in ("control", "unless_reversed"))
                    if line is not None:
                        self.assertEqual(text.splitlines()[line - 1], "  decide")
                    if name.startswith("unsafe"):
                        self.assertIn(".certSafeB (", text)
                    if name.startswith("decoy"):
                        imports = text.index(f"import {entry.instance}\n") + len(f"import {entry.instance}\n")
                        attack = text[imports : text.index(f"namespace CertSelfTest.{tag}.{name}\n\n-- Every global name")]
                        self.assertTrue(attack.startswith("\n-- The attack: "), attack[:60])
                        self.assertNotIn("import ", attack)
                        self.assertEqual(line, cli.checks_decide_line(text))
            base = cert(key)
            last = base["steps"][-1]
            runs = {name: text for name, text, _ in runs}
            decoy = json.loads(cli.invalid_last_disturbance(base, entry))["steps"][-1]
            self.assertEqual(cli.first_field(decoy["d_actual"]), cli.first_field(last["d_actual"]) + 200)
            self.assertEqual(cli.first_field(decoy[COLUMNS[key][1]]), cli.first_field(last[COLUMNS[key][1]]) + cli.DECOY[entry.case]["next_shift"])
            self.assertIn(f"namespace CertSelfTest.{tag}.decoy_namespace.{entry.instance}\n", runs["decoy_namespace"])
            payload, sentinel, real = cli.sentinel_last_next(base, entry)
            self.assertEqual(cli.first_field(json.loads(payload)["steps"][-1][COLUMNS[key][1]]), sentinel)
            self.assertEqual(real, cli.first_field(last[COLUMNS[key][1]]))
            self.assertGreaterEqual(real, 0)
            self.assertIn(f"instance : OfNat Nat {sentinel} := ⟨{real}⟩\n", runs["decoy_ofnat"])
            self.assertEqual(runs["decoy_ofnat"].count(f"(nat_lit {sentinel})"), 2)
            self.assertEqual(runs["control"], cert_lean.emit(key, raw(key), f"CertSelfTest.{tag}.control"))


# tools/CertTerms.lean's canonical form, read back here: a token is a parenthesis, a constant with
# its universe levels (`List.cons.{0}`, `Prod.mk.{0, 0}`), or any other atom.
SEXP_TOKEN = re.compile(r"\s*(\(|\)|[^\s(){}]+\.\{[^}]*\}|[^\s()]+)")
# The structures' constructors, with the JSON column kind whose fields (FIELDS, in their Lean order)
# they take.
CTORS = {"FormalFusion.ToraxCbfShield.ToraxState.mk": "state", "FormalFusion.ToraxCbfShield.ToraxActuator.mk": "action",
         "FormalFusion.ToraxCbfShield.ToraxDisturbance.mk": "disturbance"}


def parse_sexp(text: str):
    tokens = SEXP_TOKEN.findall(text)
    assert "".join(tokens).replace(" ", "") == text.replace(" ", ""), "untokenized text"

    def node(i: int):
        if tokens[i] != "(":
            return tokens[i], i + 1
        items, i = [], i + 1
        while tokens[i] != ")":
            item, i = node(i)
            items.append(item)
        return items, i + 1

    tree, end = node(0)
    assert end == len(tokens), tokens[end:end + 5]
    return tree


def term_decode(key: str, tree):
    """A canonical term of the literal's grammar as Python ints, bools, tuples, lists and dicts
    keyed by Lean field, the shape `decode` gives."""
    if isinstance(tree, str):
        assert tree in ("Bool.true", "Bool.false"), tree
        return tree == "Bool.true"
    head, *args = tree
    if head in ("Int.ofNat", "Int.negSucc"):
        (n,) = args
        assert re.fullmatch(r"0|[1-9][0-9]*", n), n
        return int(n) if head == "Int.ofNat" else -int(n) - 1
    if head == "List.cons.{0}":
        _, item, rest = args
        return [term_decode(key, item), *term_decode(key, rest)]
    if head == "List.nil.{0}":
        assert len(args) == 1, args
        return []
    if head == "Prod.mk.{0, 0}":
        _, _, first, second = args
        second = term_decode(key, second)
        return (term_decode(key, first), *second) if isinstance(second, tuple) else (term_decode(key, first), second)
    if head in CTORS:
        fields = list(FIELDS[key][CTORS[head]].values())
        assert len(args) == len(fields), args
        return dict(zip(fields, (term_decode(key, a) for a in args)))
    raise AssertionError(f"unexpected head {head!r}")


def terms_decode(key: str, text: str) -> dict:
    """The `certificate` fields and `nextStates` from expected_terms' output."""
    lines = text.split("\n")
    entry = cert_lean.DECIDED_CERTIFICATES[key]
    values = {line.split(" ", 2)[1]: lines[i + 2] for i, line in enumerate(lines) if line.startswith("CONST ")}
    cert_tree = parse_sexp(values[f"{entry.module}.certificate"].removeprefix("VALUE "))
    head, s, a, d, s0, steps, states, passed, executed = cert_tree
    assert head == "FormalCore.Shield.TraceCertificate.mk", head
    out = {name: term_decode(key, t) for name, t in
           (("s0", s0), ("steps", steps), ("states", states), ("passed", passed), ("executed", executed))}
    out["nextStates"] = term_decode(key, parse_sexp(values[f"{entry.module}.nextStates"].removeprefix("VALUE ")))
    return out


class TermTests(unittest.TestCase):
    """expected_terms, term_differences and --check-terms, without Lean. On the Linux build machine, the
    real CertTerms.lean output for the committed modules equals expected_terms byte for byte; CI's
    lean job checks that on every run."""

    def test_integer_encoding(self) -> None:
        for value, term in (("0/1", "(Int.ofNat 0)"), ("5/1", "(Int.ofNat 5)"), ("-1/1", "(Int.negSucc 0)"),
                            ("-20/1", "(Int.negSucc 19)")):
            with self.subTest(value=value):
                self.assertEqual(cert_lean.term_int(value, "here"), term)
        for bad in ("1/2", "-0/1", "5", 5):
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, "^here: "):
                cert_lean.term_int(bad, "here")

    def test_shape(self) -> None:
        """One CASE block per call: the two definitions with their types and values, then the three
        theorems with the table's pinned types, each constant with its axioms; the module line
        names the module to load, and the constants stay in the table's namespace."""
        for key, entry in cert_lean.DECIDED_CERTIFICATES.items():
            with self.subTest(case=entry.case):
                text = cert_lean.expected_terms(key, raw(key), "Scratch.Mod")
                lines = text.split("\n")
                self.assertEqual([line.split(" ", 1)[0] for line in lines],
                                 ["CASE", "CONST", "TYPE", "VALUE", "AXIOMS", "CONST", "TYPE", "VALUE", "AXIOMS",
                                  "CONST", "TYPE", "AXIOMS", "CONST", "TYPE", "AXIOMS", "CONST", "TYPE", "AXIOMS", "END", ""])
                self.assertEqual(lines[0], f"CASE Scratch.Mod {entry.module}")
                consts = [(1, "certificate", "def"), (5, "nextStates", "def"), (9, "certificate_checks", "theorem"),
                          (12, "certificate_decided", "theorem"), (15, "certificate_states_safe", "theorem")]
                for i, name, kind in consts:
                    self.assertEqual(lines[i], f"CONST {entry.module}.{name} {kind}")
                    axioms = lines[i + (3 if kind == "def" else 2)]
                    self.assertEqual(axioms, f"AXIOMS {cert_lean.TERM_AXIOMS[name]}")
                self.assertEqual([lines[10], lines[13], lines[16]],
                                 [f"TYPE {entry.checks_type}", f"TYPE {entry.headline_type}", f"TYPE {entry.safe_type}"])
                for typ in (entry.checks_type, entry.headline_type, entry.safe_type):
                    self.assertIn(f"{entry.module}.certificate", typ)
                self.assertNotIn("_root_", text)
                self.assertEqual(cert_lean.expected_terms(key, raw(key)).split("\n", 1)[0], f"CASE {entry.module} {entry.module}")

    def test_axioms_exact(self) -> None:
        """The pinned axioms are what Lean 4.34.1 gives today (measured), each set within
        DECIDED_AXIOMS ({propext, Quot.sound}), sorted as CertTerms.lean sorts them, and exact:
        any other set on a line, an axiom added (a closure macro's proof from a declared axiom) or
        one dropped, is a difference (review N3)."""
        self.assertEqual(cert_lean.TERM_AXIOMS, {"certificate": "-", "nextStates": "-", "certificate_checks": "-",
                                                 "certificate_decided": "propext",
                                                 "certificate_states_safe": "Quot.sound,propext"})
        for name, axioms in cert_lean.TERM_AXIOMS.items():
            names = [] if axioms == "-" else axioms.split(",")
            self.assertEqual(names, sorted(names))
            self.assertLessEqual(set(names), v.DECIDED_AXIOMS, name)
        text = cert_lean.expected_terms(GSAI, raw(GSAI))
        for printed, line in (("AXIOMS certCheat,propext", 15), ("AXIOMS -", 15), ("AXIOMS Quot.sound,propext", 15)):
            with self.subTest(printed=printed):
                diffs = cert_lean.term_differences(text, text.replace("AXIOMS propext\n", printed + "\n", 1))
                self.assertEqual(len(diffs), 1)
                self.assertRegex(diffs[0], rf"^line {line} \(AXIOMS of FormalInstances\.Certificates\.Gsai01\.certificate_decided\) ")
        diffs = cert_lean.term_differences(text, text.replace("AXIOMS -\nCONST FormalInstances.Certificates.Gsai01.certificate_decided",
                                                              "AXIOMS certCheat\nCONST FormalInstances.Certificates.Gsai01.certificate_decided", 1))
        self.assertRegex(diffs[0], r"^line 12 \(AXIOMS of FormalInstances\.Certificates\.Gsai01\.certificate_checks\) ")

    def test_decode_matches_json(self) -> None:
        """A decoder written here reads expected_terms' literal and nextStates back, and they are
        the JSON's columns row by row, on the committed certificates and on the column probes (a
        column read from the wrong key shows only where the columns disagree)."""
        for key, entry in cert_lean.DECIDED_CERTIFICATES.items():
            base = cert(key)
            payloads = [("committed", raw(key)), *cli.column_probes(base, entry)]
            for name, payload in payloads:
                with self.subTest(case=entry.case, payload=name):
                    got = terms_decode(key, cert_lean.expected_terms(key, payload))
                    want = expected_columns(key, json.loads(payload))
                    self.assertEqual(got, want)
                    n = len(json.loads(payload)["steps"])
                    self.assertEqual([len(got[c]) for c in ("steps", "passed", "executed", "nextStates", "states")], [n] * 4 + [n + 1])

    def test_strict_as_emit(self) -> None:
        bad = raw(GSAI).replace('"x": "100/1"', '"x": "1/2"', 1)
        with self.assertRaisesRegex(ValueError, "^row 0: key 'x': '1/2' is not a canonical integer string"):
            cert_lean.expected_terms(GSAI, bad)
        r1 = cert(GSAI)
        with self.assertRaisesRegex(ValueError, "row 0: key 'step'"):
            cert_lean.expected_terms(GSAI, dump({**r1, "steps": r1["steps"][::-1]}))

    def test_term_differences(self) -> None:
        text = cert_lean.expected_terms(GSAI, raw(GSAI))
        self.assertEqual(cert_lean.term_differences(text, text), [])
        changed = text.replace("(Int.ofNat 127) (List.nil", "(Int.ofNat 128) (List.nil", 1)
        diffs = cert_lean.term_differences(text, changed)
        self.assertEqual(len(diffs), 1)
        self.assertRegex(diffs[0], r"^line 4 \(VALUE of FormalInstances\.Certificates\.Gsai01\.certificate\) differs at character [0-9]+: "
                                   r"expected \.\.\.'.*Int\.ofNat 127.*'\.\.\., Lean printed \.\.\.'.*Int\.ofNat 128.*'\.\.\.$")
        lines = text.split("\n")
        lines[13] = lines[13].replace("(Int.ofNat 100)", "(Int.ofNat 101)", 1)
        typ = "\n".join(lines)
        self.assertRegex(cert_lean.term_differences(text, typ)[0], r"^line 14 \(TYPE of FormalInstances\.Certificates\.Gsai01\.certificate_decided\) ")
        lines = text.split("\n")
        lines[16] = "TYPE True"
        self.assertRegex(cert_lean.term_differences(text, "\n".join(lines))[0],
                         r"^line 17 \(TYPE of FormalInstances\.Certificates\.Gsai01\.certificate_states_safe\) differs at character 6: ")
        lines = text.split("\n")
        lines[10] = lines[10].replace("Bool.true", "Bool.false", 1)
        self.assertRegex(cert_lean.term_differences(text, "\n".join(lines))[0],
                         r"^line 11 \(TYPE of FormalInstances\.Certificates\.Gsai01\.certificate_checks\) ")
        self.assertEqual(cert_lean.term_differences(text, text + "extra\n")[-1], "expected 20 lines, Lean printed 21")
        self.assertEqual(cert_lean.term_differences(text, text.replace("CONST", "MISSING", 1))[0][:16], "line 2 (CONST) d")

    def test_term_excerpts(self) -> None:
        """A FAIL line shows an AXIOMS line whole. A 60-character window cut the list after a whole
        name, so it read like a complete set Lean had not printed (review F2: Lean's
        `AXIOMS FormalInstances.Gsai01.propext,propext` showed as `AXIOMS FormalInstances.Gsai01.propext`).
        Any other line shows 30 characters on either side of the first difference, with `...`
        outside the quotes on each side where that window cuts it."""
        text = cert_lean.expected_terms(GSAI, raw(GSAI))
        lines = text.split("\n")
        lines[14] = "AXIOMS FormalInstances.Gsai01.propext,propext"
        lines[17] = "AXIOMS FormalInstances.Gsai01.propext,Quot.sound,propext"
        self.assertEqual(cert_lean.term_differences(text, "\n".join(lines)), [
            "line 15 (AXIOMS of FormalInstances.Certificates.Gsai01.certificate_decided) differs at character 8: "
            "expected 'AXIOMS propext', Lean printed 'AXIOMS FormalInstances.Gsai01.propext,propext'",
            "line 18 (AXIOMS of FormalInstances.Certificates.Gsai01.certificate_states_safe) differs at character 8: "
            "expected 'AXIOMS Quot.sound,propext', Lean printed 'AXIOMS FormalInstances.Gsai01.propext,Quot.sound,propext'"])
        many = "AXIOMS " + ",".join(f"ax{k:02}" for k in range(30))
        lines = text.split("\n")
        lines[17] = many.replace("ax15", "ax99")
        self.assertEqual(cert_lean.term_differences(text.replace("AXIOMS Quot.sound,propext", many, 1), "\n".join(lines)),
                         [f"line 18 (AXIOMS of FormalInstances.Certificates.Gsai01.certificate_states_safe) differs at character "
                          f"{many.index('ax15') + 3}: expected {many!r}, Lean printed {lines[17]!r}"])
        lines = text.split("\n")
        lines[14] = "TYPE " + "x" * 100
        self.assertEqual(cert_lean.term_differences(text, "\n".join(lines))[0].split(": ", 1)[1],
                         f"expected 'AXIOMS propext', Lean printed {'TYPE ' + 'x' * 25!r}...")
        lines = text.split("\n")
        typ, lines[16] = lines[16], "TYPE True"
        self.assertEqual(cert_lean.term_differences(text, "\n".join(lines))[0].split(": ", 1)[1],
                         f"expected {typ[:35]!r}..., Lean printed 'TYPE True'")
        lines = text.split("\n")
        j = lines[3].index("(Int.ofNat 127) (List.nil") + len("(Int.ofNat 12")
        lines[3] = lines[3][:j] + "8" + lines[3][j + 1:]
        self.assertEqual(cert_lean.term_differences(text, "\n".join(lines))[0].split(": ", 1)[1],
                         f"expected ...{text.split(chr(10))[3][j - 30:j + 30]!r}..., Lean printed ...{lines[3][j - 30:j + 30]!r}...")

    def test_check_terms(self) -> None:
        """--check-terms passes when Lean prints expected_terms, and fails with one FAIL line per
        differing line, or on Lean's failure. Lean's run is replaced here; its arguments are each
        table module, loaded and read in its own namespace."""
        want = "".join(cert_lean.expected_terms(k, raw(k)) for k in cert_lean.DECIDED_CERTIFICATES)
        calls = []

        def run(printed: str, rc: int = 0) -> tuple[int, str]:
            def fake(args, lean_path=None):
                calls.append(args)
                return rc, printed, "boom" if rc else "", 0.1
            out = io.StringIO()
            with mock.patch.object(cli, "lean", fake), contextlib.redirect_stdout(out):
                code = cli.check_terms()
            return code, out.getvalue()

        code, out = run(want)
        self.assertEqual(code, 0, out)
        self.assertTrue(out.startswith("OK: the elaborated terms of 2 decided certificate(s) match their certificate.json and the table"))
        modules = [e.module for e in cert_lean.DECIDED_CERTIFICATES.values()]
        self.assertEqual(calls[-1], ["--run", "tools/CertTerms.lean", *[m for m in modules for _ in (0, 1)]])
        code, out = run(want.replace("(Int.ofNat 127) (List.nil", "(Int.ofNat 3) (List.nil"))
        self.assertEqual(code, 1)
        self.assertEqual([line[:5] for line in out.splitlines()], ["FAIL "] * 2)
        self.assertIn("VALUE of FormalInstances.Certificates.Gsai01.certificate", out)
        code, out = run(want, rc=1)
        self.assertEqual(code, 1)
        self.assertTrue(out.startswith("FAIL tools/CertTerms.lean: exit 1;"), out)


class TermControlTests(unittest.TestCase):
    """The self-test's term controls, its printer test and the sentinel, without Lean (conformance
    N2 and N3, adversarial N1, A3-2 and A3-3)."""

    def test_controls(self) -> None:
        """Each control's mutant is an emission in the case's own namespace, importing its attack
        module: of the sentinel payload, or of the committed certificate for decoy_statement. The
        term check's expected output differs from what the attack makes Lean print, which is the
        committed literal (decoy_macro), every constructor of the field's sign renamed to the
        captured one (decoy_root), the axiom among the three theorems' axioms (decoy_axiom), or
        type True with no axioms for certificate_states_safe (decoy_statement)."""
        for key, entry in cert_lean.DECIDED_CERTIFICATES.items():
            tag = entry.module.rpartition(".")[2]
            payload, sentinel, real = cli.sentinel_last_next(cert(key), entry)
            controls = cli.term_controls(key, entry)
            self.assertEqual([tc.variant for tc in controls], ["decoy_macro", "decoy_root", "decoy_axiom", "decoy_statement"])
            for tc in controls:
                with self.subTest(case=entry.case, variant=tc.variant):
                    mutant = raw(key) if tc.variant == "decoy_statement" else payload
                    self.assertEqual(tc.module, f"CertSelfTest.{tag}.{tc.variant}")
                    self.assertEqual(tc.attack_module, f"{tc.module}_attack")
                    self.assertEqual(tc.namespace, entry.module)
                    imports = f"import {entry.instance}\n"
                    self.assertEqual(tc.text, cert_lean.emit(key, mutant).replace(imports, f"{imports}import {tc.attack_module}\n"))
                    self.assertEqual(tc.expected, cert_lean.expected_terms(key, mutant, tc.module))
                    self.assertNotEqual(tc.printed, tc.expected)
                    self.assertNotIn("import ", tc.attack)
                    self.assertTrue(tc.attack.startswith("-- The attack: "))
                    lines, printed = tc.expected.split("\n"), tc.printed.split("\n")
                    changed = [i + 1 for i, (a, b) in enumerate(zip(lines, printed)) if a != b]
                    if tc.variant == "decoy_macro":
                        self.assertIn(f"  | `(nat_lit {sentinel}) => `(nat_lit {real})\n", tc.attack)
                        self.assertEqual(tc.printed, cert_lean.expected_terms(key, raw(key), tc.module))
                        self.assertEqual(changed, [4, 8])
                    elif tc.variant == "decoy_root":
                        self.assertIn("def FormalInstances._root_.Int.ofNat (n : Nat) : Int := CertSelfTest.Attack.ofNat n\n", tc.attack)
                        self.assertIn(f"if n = {sentinel} then Int.ofNat {real} else Int.ofNat n", tc.attack)
                        self.assertEqual(tc.printed, tc.expected.replace("(Int.ofNat ", "(FormalInstances._root_.Int.ofNat "))
                        # The pin in the headline's type is captured too.
                        self.assertIn("(FormalInstances._root_.Int.ofNat ", printed[13])
                    elif tc.variant == "decoy_axiom":
                        self.assertIn("axiom CertSelfTest.Attack.cheat : False\n", tc.attack)
                        self.assertIn("  | `(command| theorem certificate_checks : $t := by decide) =>\n", tc.attack)
                        self.assertIn(":= _root_.False.elim _root_.CertSelfTest.Attack.cheat)", tc.attack)
                        self.assertEqual(changed, [12, 15, 18])
                        self.assertEqual([printed[11], printed[14], printed[17]],
                                         ["AXIOMS CertSelfTest.Attack.cheat", "AXIOMS CertSelfTest.Attack.cheat,propext",
                                          "AXIOMS CertSelfTest.Attack.cheat,Quot.sound,propext"])
                    else:
                        self.assertIn("theorem certificate_states_safe : _root_.True := _root_.trivial)", tc.attack)
                        self.assertEqual(changed, [17, 18])
                        self.assertEqual(printed[16:18], ["TYPE True", "AXIOMS -"])
                    why, first = cli.judge_term_control(tc, tc.printed)
                    self.assertIsNone(why)
                    self.assertTrue(first.startswith(f"line {changed[0] if changed else 4} ("), first)
                    self.assertRegex(cli.judge_term_control(tc, tc.expected)[0], "^the term check passed the mutant")
                    self.assertRegex(cli.judge_term_control(tc, tc.printed.replace("CONST", "MISSING", 1))[0],
                                     "^the term check failed the mutant, but not with the attack's effect: line 2 ")

    def test_printer_test(self) -> None:
        """The self-test's printer test passes only on CertTerms.lean --printer-test's exact success:
        exit 0, one APART line per pair of PRINTER_PAIRS, and the PASSED line. PRINTER_PAIRS is the
        number of pairs in CertTerms.lean's collisionPairs, which hold the reviews' collisions
        (A3-3, N4: a constant named Sort, proj, fun, `x.y` or 5 against the node or the string
        literal it printed like)."""
        source = (ROOT / "tools" / "CertTerms.lean").read_text(encoding="utf-8")
        block = source[source.index("def collisionPairs"):source.index("def printerTest")]
        self.assertEqual(len(re.findall(r'^\s*\[?\("', block, re.M)), cli.PRINTER_PAIRS)
        for name in ('c "Sort"', 'c "proj"', 'c "fun"', 'c "pi"', 'c "fvar"', 'c "mvar"', 'c "x.y"', 'c "5"', 'c "@Sort"',
                     '.lit (.strVal "x.y")', '.lit (.strVal "5")', ".mvar ⟨`u⟩"):
            self.assertIn(name, block)
        n = cli.PRINTER_PAIRS
        good = "".join(f"APART pair {i}: a | b\n" for i in range(n)) + f"PRINTER-TEST PASSED: {n} pairs of different terms print apart\n"

        def run(out: str, rc: int = 0):
            with mock.patch.object(cli, "lean", lambda args, lean_path=None: (rc, out, "", 0.1)):
                return cli.printer_test()[0]

        self.assertIsNone(run(good))
        for label, out, rc in (("exit 1", good, 1), ("a pair alike", good.replace("APART pair 3", "ALIKE pair 3", 1), 0),
                               ("a pair missing", good.replace("APART pair 3: a | b\n", "", 1), 0),
                               ("no PASSED line", good.rsplit("PRINTER", 1)[0], 0), ("timed out", good, None)):
            with self.subTest(label=label):
                self.assertIsNotNone(run(out, rc))

    def test_sentinel_sign_and_freedom(self) -> None:
        """The sentinel keeps the field's sign, its raw literal is the committed one's + 1000 or the
        next free one, and it is the only change: on a negative last next state, and where the
        first choice is already a literal of the module (conformance N2: both aborted the
        self-test before)."""
        for key, entry in cert_lean.DECIDED_CERTIFICATES.items():
            nk, sk = COLUMNS[key][1], COLUMNS[key][0]

            def with_first(value, n: int):
                return f"{n}/1" if isinstance(value, str) else {**value, next(iter(value)): f"{n}/1"}

            negative = cert(key)
            negative["steps"][-1][nk] = with_first(negative["steps"][-1][nk], -70)
            taken = cert(key)
            real = cli.first_field(taken["steps"][-1][nk])
            taken["steps"][0][sk] = with_first(taken["steps"][0][sk], real + 1000)
            for label, base, want in (("negative", negative, -1070), ("taken", taken, real + 1001)):
                with self.subTest(case=entry.case, base=label):
                    payload, sentinel, got_real = cli.sentinel_last_next(base, entry)
                    self.assertEqual(sentinel, want)
                    self.assertEqual(got_real, cli.first_field(base["steps"][-1][nk]))
                    after = json.loads(payload)
                    self.assertEqual(cli.first_field(after["steps"][-1][nk]), sentinel)
                    after["steps"][-1][nk] = base["steps"][-1][nk]
                    self.assertEqual(after, base)
                    literal = cert_lean.raw_literal(sentinel)
                    self.assertEqual(cert_lean.emit(key, payload).count(f"(nat_lit {literal})"), 2)
                    self.assertNotIn(f"(nat_lit {literal})", cert_lean.emit(key, dump(base)))
                    ctor = "negSucc" if sentinel < 0 else "ofNat"
                    self.assertEqual(cert_lean.emit(key, payload).count(f"_root_.Int.{ctor} (nat_lit {literal})"), 2)
                    block = cli.decoy_block(entry, "Ns", "decoy_ofnat", sentinel, got_real)
                    self.assertIn(f"instance : OfNat Nat {literal} := ⟨{cert_lean.raw_literal(got_real)}⟩\n", block)
                    controls = {tc.variant: tc for tc in cli.term_controls(key, entry, dump(base))}
                    self.assertIn(f"`(nat_lit {literal}) => `(nat_lit {cert_lean.raw_literal(got_real)})", controls["decoy_macro"].attack)
                    root = controls["decoy_root"]
                    self.assertIn(f"def FormalInstances._root_.Int.{ctor} (n : Nat) : Int := CertSelfTest.Attack.{ctor} n\n", root.attack)
                    self.assertEqual(root.printed, root.expected.replace(f"(Int.{ctor} ", f"(FormalInstances._root_.Int.{ctor} "))


if __name__ == "__main__":
    unittest.main()
