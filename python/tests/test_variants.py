#!/usr/bin/env python3
"""Tests for the variants pilot's tools under tools/variants/.

Pure Python: no Lean process and no network. What needs Lean is tested by the tools' own
self-tests, which CI's lean job runs (`admit.py --self-test`, `metrics.py --check`).
"""

from __future__ import annotations

import argparse
import ast
import contextlib
import dataclasses
import functools
import importlib.util
import io
import json
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = pathlib.Path(__file__).resolve().parents[2]
VARIANTS = ROOT / "tools" / "variants"


def load_tool(name: str):
    """tools/variants/<name>.py, loaded by path under the name the tools themselves use, so that a
    tool and this file share one copy of each module."""
    full = f"variants_{name}"
    if full in sys.modules:
        return sys.modules[full]
    spec = importlib.util.spec_from_file_location(full, VARIANTS / f"{name}.py")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[full] = mod
    spec.loader.exec_module(mod)
    return mod


common = load_tool("common")
emit = load_tool("emit")
admit = load_tool("admit")
measures = load_tool("measures")
metrics = load_tool("metrics")
pipeline = load_tool("pipeline")
llm = load_tool("llm")
generate = load_tool("generate")
pyadmit = load_tool("pyadmit")
render_check = load_tool("render_check")
render = load_tool("render")
mutate = load_tool("mutate")

CASE = common.case("gsai01")

# render_check.py's child sets RLIMIT_AS before it reads its job, and macOS refuses that call
# (ValueError: current limit exceeds maximum limit). So on a Mac no rendering runs: run_rendering
# answers "run: the child exited 1" for every text. Two more things there are Linux's:
# mutate.py asks os.sched_getaffinity for its worker count, and macOS adds
# __CF_USER_TEXT_ENCODING to the environment of every child. The tools are left as they are (a
# rendering is not run without its memory cap), and the tests that run one are skipped off Linux.
# On Linux, where CI and the pilot run, the condition is true and none of them is skipped.
needs_rendering_child = unittest.skipUnless(
    sys.platform.startswith("linux"),
    "runs a rendering in render_check.py's child, which needs Linux: macOS refuses the child's RLIMIT_AS memory cap",
)


class CaseTableTests(unittest.TestCase):
    def test_gsai01_whitelist_is_the_designs(self) -> None:
        """The shield core, the monitor core, the case's legacy module, its instance
        and its monitor instance. Nothing else, and every one is a module of the checkout."""
        self.assertEqual(CASE.imports, (
            "FormalCore.Shield", "FormalCore.Monitor", "FormalSafeguardedAI.SimplexShield",
            "FormalInstances.Gsai01", "FormalInstances.Gsai01Monitor"))
        known = admit.leanlint().modules(ROOT)
        for m in CASE.imports:
            self.assertIn(m, known)
        self.assertNotIn(CASE.base_module, CASE.imports)

    def test_variant_ids(self) -> None:
        self.assertEqual(CASE.module("V007"), "FormalVariants.Gsai01.V007")
        self.assertEqual(CASE.path("V007"), ROOT / "FormalVariants" / "Gsai01" / "V007.lean")
        self.assertIsNone(common.VARIANT_ID_RE.fullmatch("V0010"))
        self.assertIsNone(common.VARIANT_ID_RE.fullmatch("v001"))
        self.assertEqual(common.FIXTURE_ID, "V000")


def temp_case(tmp: pathlib.Path):
    """The gsai-01 case with its generated files, variant modules and receipts in a temp folder;
    the harness template is the committed one."""
    lib = tmp / "FormalVariants" / "Gsai01"
    lib.mkdir(parents=True)
    return dataclasses.replace(CASE, library_dir=lib, registry=lib / "Registry.lean",
                               harness=tmp / "Gsai01Harness.lean", receipts=tmp / "receipts",
                               monitors=tmp / "monitors" / "gsai01.jsonl")


def add_variant(c, vid: str, tier: str, module: bool = True, receipt: bool = True) -> None:
    if module:
        c.path(vid).write_text(f"namespace {c.module(vid)}\nend {c.module(vid)}\n", encoding="utf-8")
    if receipt:
        common.write_json(c.receipts / f"{vid}.json", {"variant_id": vid, "case": c.case_id, "tier": tier})


class EmitTests(unittest.TestCase):
    def test_committed_generated_files_are_current(self) -> None:
        self.assertEqual(emit.problems(CASE), [])

    def test_empty_case_emits_and_checks(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            c = temp_case(pathlib.Path(tmp))
            self.assertEqual(len(emit.problems(c)), 2)  # both generated files are missing
            emit.emit(c)
            self.assertEqual(emit.problems(c), [])
            self.assertIn("def tierE : List (String × (Int → Int → Bool)) :=\n  []", c.registry.read_text(encoding="utf-8"))
            self.assertNotIn("example", c.harness.read_text(encoding="utf-8"))

    def test_registry_and_harness_list_the_receipts_in_order(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            c = temp_case(pathlib.Path(tmp))
            for vid, tier in (("V001", "E"), ("V002", "P"), ("V003", "E")):
                add_variant(c, vid, tier)
            emit.emit(c)
            self.assertEqual(emit.problems(c), [])
            reg = c.registry.read_text(encoding="utf-8")
            self.assertTrue(reg.startswith("import FormalVariants.Gsai01.V001\nimport FormalVariants.Gsai01.V002\n"
                                           "import FormalVariants.Gsai01.V003\n\n/-!"))
            self.assertIn('[("V001", FormalVariants.Gsai01.V001.cert),\n   ("V003", FormalVariants.Gsai01.V003.cert)]', reg)
            self.assertIn('[("V002", FormalVariants.Gsai01.V002.cert, FormalVariants.Gsai01.V002.fallback)]', reg)
            har = c.harness.read_text(encoding="utf-8")
            self.assertIn("import FormalVariants.Gsai01.Base\nimport FormalVariants.Gsai01.Registry\n", har)
            self.assertLess(har.index("-- V001, Tier E"), har.index("-- V002, Tier P"))
            self.assertLess(har.index("-- V002, Tier P"), har.index("-- V003, Tier E"))
            self.assertIn("example : ∀ s a : Int, FormalVariants.Gsai01.V001.cert s a = refSpec.cert s a := "
                          "FormalVariants.Gsai01.V001.cert_eq", har)
            self.assertIn("example : Certified (withCert FormalVariants.Gsai01.V002.cert) FormalVariants.Gsai01.V002.fallback := "
                          "FormalVariants.Gsai01.V002.certified", har)
            self.assertIn("example : FormalVariants.Gsai01.V002.spec.Safe = refSpec.Safe := rfl", har)
            for text in (reg, har):
                self.assertNotIn("{V}", text)
                self.assertNotIn("{IMPORTS}", text)
            # the Tier E block makes no Tier P statement, and the reverse
            v1 = har.split("-- V001, Tier E")[1].split("-- V002")[0]
            self.assertNotIn(".certified", v1)
            self.assertNotIn(".cert_eq", har.split("-- V002, Tier P")[1].split("-- V003")[0])

    def test_check_fails_on_an_edit_a_stray_module_a_stray_receipt_and_a_gap(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            c = temp_case(pathlib.Path(tmp))
            add_variant(c, "V001", "E")
            emit.emit(c)
            self.assertEqual(emit.problems(c), [])
            for path in (c.registry, c.harness):
                text = path.read_text(encoding="utf-8")
                path.write_text(text.replace("variants", "variantz", 1), encoding="utf-8")
                found = emit.problems(c)
                self.assertEqual(len(found), 1, found)
                self.assertIn("stale or edited", found[0])
                path.write_text(text, encoding="utf-8")
            add_variant(c, "V002", "P", receipt=False)  # as an interrupted run leaves it
            found = emit.problems(c)
            self.assertEqual(len(found), 1, found)
            self.assertIn("V002.lean has no receipt", found[0])
            c.path("V002").unlink()
            add_variant(c, "V002", "P", module=False)
            self.assertTrue(any("has no module" in p for p in emit.problems(c)))
            (c.receipts / "V002.json").unlink()
            add_variant(c, "V003", "P")
            self.assertTrue(any("with no gap" in p for p in emit.problems(c)))

    def test_candidate_is_listed_last_and_must_exist_unreceipted(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            c = temp_case(pathlib.Path(tmp))
            add_variant(c, "V001", "P")
            with self.assertRaisesRegex(emit.EmitError, "does not exist"):
                emit.emit(c, ("V002", "P"))
            with self.assertRaisesRegex(emit.EmitError, "already has a receipt"):
                emit.emit(c, ("V001", "P"))
            with self.assertRaisesRegex(emit.EmitError, "a candidate is"):
                emit.emit(c, ("V002", "Q"))
            add_variant(c, "V002", "P", receipt=False)
            emit.emit(c, ("V002", "P"))
            reg = c.registry.read_text(encoding="utf-8")
            self.assertIn('("V001", FormalVariants.Gsai01.V001.cert, FormalVariants.Gsai01.V001.fallback),\n'
                          '   ("V002", FormalVariants.Gsai01.V002.cert, FormalVariants.Gsai01.V002.fallback)]', reg)
            self.assertTrue(emit.problems(c))  # the candidate has no receipt: --check fails until restored
            c.path("V002").unlink()
            emit.emit(c)
            self.assertEqual(emit.problems(c), [])

    def test_candidate_harness_imports_the_candidate_not_the_registry(self) -> None:
        text = emit.candidate_harness_text(CASE, "V004", "E")
        self.assertIn("import FormalVariants.Gsai01.Base\nimport FormalVariants.Gsai01.V004\n", text)
        self.assertNotIn("Registry", text)
        self.assertIn("certified_of_cert_eq FormalVariants.Gsai01.V004.cert FormalVariants.Gsai01.V004.cert_eq", text)

    def monitored_case(self, tmp: str):
        """A temp case with one Tier E and two Tier P variants and a hand-made monitor export for
        the two Tier P ones, before `monitor` is set in any receipt."""
        c = temp_case(pathlib.Path(tmp))
        for vid, tier in (("V001", "E"), ("V002", "P"), ("V003", "P")):
            add_variant(c, vid, tier)
            r = json.loads((c.receipts / f"{vid}.json").read_text(encoding="utf-8"))
            common.write_json(c.receipts / f"{vid}.json", {**r, "monitor": None})
        c.monitors.parent.mkdir(parents=True)
        run = {"s0": 200, "rows": [[10, 5, 207], [-20, 5, 185], [30, 5, 185]], "passed": [True, True, False], "executed": [10, -20, 5]}
        c.monitors.write_text("\n".join(json.dumps(x) for x in (
            {"inputs": {"case": "gsai-01", "s0": 200}}, {"id": "reference", **run}, {"id": "V002", **run},
            {"id": "V003", **run, "executed": [10, -20, 6]})) + "\n", encoding="utf-8")
        return c

    def name_monitor(self, c, vid: str, value=...) -> None:
        r = json.loads((c.receipts / f"{vid}.json").read_text(encoding="utf-8"))
        common.write_json(c.receipts / f"{vid}.json", {**r, "monitor": emit.monitor_value(c, vid) if value is ... else value})

    def test_monitor_modules_are_rendered_from_the_export_for_receipts_that_name_one(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            c = self.monitored_case(tmp)
            emit.emit(c)
            # runs with no receipt naming a monitor are stale lines
            self.assertEqual(sorted(p.split(": ")[1][:16] for p in emit.problems(c)), ["a run of V002, w", "a run of V003, w"])
            self.assertEqual(common.monitor_files(c), [])
            for vid in ("V002", "V003"):
                self.name_monitor(c, vid)
            emit.emit(c)
            self.assertEqual(emit.problems(c), [])
            self.assertEqual(common.monitor_files(c), ["V002", "V003"])
            self.assertEqual(common.variant_files(c), ["V001", "V002", "V003"])  # monitor modules are not variants
            self.assertEqual(common.next_variant_id(c), "V004")
            text = c.monitor_path("V002").read_text(encoding="utf-8")
            self.assertTrue(text.startswith("import FormalCore.Monitor\nimport FormalInstances.Gsai01Monitor\nimport FormalVariants.Gsai01.V002\n"))
            self.assertIn("namespace FormalVariants.Gsai01.V002Monitor\n", text)
            self.assertIn("  s0 := 200\n  rows := [(10, 5, 207), (-20, 5, 185), (30, 5, 185)]\n  passed := [true, true, false]\n"
                          "  executed := [10, -20, 5]\n", text)
            self.assertIn("theorem log_checks : log.checkAtB FormalVariants.Gsai01.V002.spec (explainB standardWorld) safeB s0 = true := by\n  decide\n", text)
            self.assertIn("log_holds.holds.states_safe FormalVariants.Gsai01.V002.certified.sound", text)
            self.assertNotIn("@@", text)
            self.assertIn("executed := [10, -20, 6]", c.monitor_path("V003").read_text(encoding="utf-8"))
            self.assertEqual(emit.monitor_value(c, "V002"), {"module": "FormalVariants.Gsai01.V002Monitor",
                                                             "theorem": "FormalVariants.Gsai01.V002Monitor.log_checks"})

    def test_check_fails_on_an_edited_stray_or_unnamed_monitor(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            c = self.monitored_case(tmp)
            for vid in ("V002", "V003"):
                self.name_monitor(c, vid)
            emit.emit(c)
            path = c.monitor_path("V002")
            text = path.read_text(encoding="utf-8")
            path.write_text(text.replace("(10, 5, 207)", "(10, 5, 208)"), encoding="utf-8")   # a cell changed by hand
            self.assertTrue(any("V002Monitor.lean is stale or edited" in p for p in emit.problems(c)))
            path.unlink()
            self.assertTrue(any("V002Monitor.lean is missing" in p for p in emit.problems(c)))
            path.write_text(text, encoding="utf-8")
            self.assertEqual(emit.problems(c), [])
            c.monitor_path("V001").write_text(text, encoding="utf-8")                           # a module no receipt names
            self.assertTrue(any("V001Monitor.lean has no receipt naming it" in p for p in emit.problems(c)))
            c.monitor_path("V001").unlink()
            self.name_monitor(c, "V001")                                                          # a Tier E receipt naming one
            self.assertTrue(any("is not that of a Tier P variant's module" in p for p in emit.problems(c)))
            self.name_monitor(c, "V001", None)
            self.name_monitor(c, "V003", {"module": "FormalVariants.Gsai01.V002Monitor", "theorem": "x"})
            self.assertTrue(any("V003.json: `monitor` is not that of" in p for p in emit.problems(c)))
            self.name_monitor(c, "V003")
            self.assertEqual(sorted(emit.monitor_entries(c)), ["V002", "V003"])                   # the reference's run is no variant's
            self.assertEqual(sorted(emit.monitor_entries(c, reference=True)), ["V002", "V003", "reference"])
            lines = c.monitors.read_text(encoding="utf-8").split("\n")
            c.monitors.write_text("\n".join(lines[:3]) + "\n", encoding="utf-8")                # the export lost V003's run
            self.assertTrue(any("has no run of V003" in p for p in emit.problems(c)))
            for bad in ("not json", json.dumps({"id": "V002", "s0": 200, "rows": [[1, 2]], "passed": [True], "executed": [1]}),
                        json.dumps({"id": "V2", "s0": 200, "rows": [], "passed": [], "executed": []}),
                        json.dumps({"id": "V002", "s0": 200, "rows": [[1, 2, 3]], "passed": [True, False], "executed": [1]})):
                c.monitors.write_text(lines[0] + "\n" + bad + "\n", encoding="utf-8")
                with self.subTest(bad=bad[:30]), self.assertRaises(emit.EmitError):
                    emit.monitor_entries(c)

    def test_receipt_that_is_not_one_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            c = temp_case(pathlib.Path(tmp))
            add_variant(c, "V001", "E")
            for bad in ({"variant_id": "V002", "case": c.case_id, "tier": "E"},
                        {"variant_id": "V001", "case": "fusion-01", "tier": "E"},
                        {"variant_id": "V001", "case": c.case_id, "tier": "X"},
                        {"variant_id": "V001", "case": c.case_id}):
                common.write_json(c.receipts / "V001.json", bad)
                with self.subTest(bad=bad), self.assertRaises(emit.EmitError):
                    emit.accepted(c)
            (c.receipts / "notes.txt").write_text("x", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "is not named V<nnn>.json"):
                common.receipt_files(c)

    def test_template_sections_are_fixed(self) -> None:
        text = CASE.template.read_text(encoding="utf-8")
        self.assertEqual(sorted(emit.template_sections(text)), ["PREAMBLE", "TIER E", "TIER P"])
        with self.assertRaisesRegex(emit.EmitError, "sections are"):
            emit.template_sections(text.replace("--%% TIER P", "--%% TIER Q"))
        with self.assertRaisesRegex(emit.EmitError, "IMPORTS"):
            emit.template_sections(text.replace("{IMPORTS}", ""))


# ---------------------------------------------------------------------------------------------
# The admission policy on hand-made facts. No Lean runs here.

VID = "V001"
NS = CASE.module(VID)
KNOWN = {m: m.replace(".", "/") + ".lean" for m in CASE.imports}


def decl(kind: str, name: str, **over) -> dict:
    d = {"kind": kind, "name": name, "full_name": f"{NS}.{name}", "doc": False, "attributes": [],
         "visibility": None, "noncomputable": False, "unsafe": False, "partial": False, "nonrec": False,
         "header_text": f"{kind} {name}", "binders": [], "type_tokens": None, "where": False,
         "deriving": [], "struct_fields": None}
    d.update(over)
    return d


def command(i: int, kind: str, line: int, first_line: str, namespace: str, **over) -> dict:
    c = {"i": i, "kind": f"Lean.Parser.Command.{kind}", "line": line, "col": 0, "end_line": line,
         "end_col": len(first_line), "first_line": first_line, "namespace": namespace, "elaborated": False,
         "unresolved_open": [], "new_tokens": [], "effect": None, "comment": False, "in_prefixes": [],
         "decl": None, "tokens": [[line, 0, "atom", first_line.split(" ")[0]]] if kind != "eoi" else []}
    c.update(over)
    return c


def base_facts() -> dict:
    """Facts of the shape LeanLint writes for a minimal Tier E module: a namespace, an open, a def,
    a theorem, the end, the end of input."""
    ll = admit.leanlint()
    return {
        "schema": ll.SCHEMA, "githash": ll.validate.PINNED_LEAN_COMMIT, "file": f"{VID}.lean", "size": 0,
        "prelude": False,
        "imports": [{"module": "FormalCore.Shield", "line": 1}, {"module": "FormalInstances.Gsai01", "line": 2}],
        "load": ["Init", "Std"], "header_errors": [], "parse_errors": [], "elab_errors": [],
        "commands": [
            command(0, "namespace", 4, f"namespace {NS}", ""),
            command(1, "open", 5, "open FormalCore.Shield", NS, unresolved_open=["FormalCore.Shield"], elaborated=True),
            command(2, "declaration", 6, "def cert (x u : Int) : Bool := true", NS, decl=decl("definition", "cert")),
            command(3, "declaration", 7, "theorem cert_eq : True := trivial", NS, decl=decl("theorem", "cert_eq")),
            command(4, "end", 8, f"end {NS}", NS),
            command(5, "eoi", 9, "", ""),
        ],
        "first_effect": None, "registered_tokens": [], "set_options": [], "bindings": [], "name_pairs": [],
        "markers": [],
    }


def reasons(facts: dict, vid: str = VID, known: dict | None = None) -> list[str]:
    return admit.admit(facts, CASE, vid, KNOWN if known is None else known)


class AdmitPolicyTests(unittest.TestCase):
    def assertRefused(self, facts: dict, rule: int, vid: str = VID, known: dict | None = None) -> None:
        got = reasons(facts, vid, known)
        self.assertTrue(any(r.startswith(f"rule {rule}:") for r in got), f"no rule {rule} among {got}")

    def changed(self, **top) -> dict:
        f = base_facts()
        f.update(top)
        return f

    def with_command(self, index: int, **over) -> dict:
        f = base_facts()
        f["commands"][index].update(over)
        return f

    def with_decl(self, **over) -> dict:
        f = base_facts()
        f["commands"][2]["decl"].update(over)
        return f

    def test_base_facts_fit_the_schema_and_are_admitted(self) -> None:
        ll = admit.leanlint()
        self.assertEqual(ll.schema_problems(base_facts(), ll.FILE, "facts"), [])
        self.assertEqual(reasons(base_facts()), [])

    def test_rule_0_fails_closed_on_facts_it_cannot_read(self) -> None:
        missing = base_facts()
        del missing["markers"]
        extra = self.changed(surprise=1)
        wrong_type = self.changed(prelude="no")
        for bad in (None, [], "facts", {}, missing, extra, wrong_type, self.changed(schema="formal-leanlint-facts/2")):
            with self.subTest(bad=type(bad).__name__):
                self.assertRefused(bad, 0)
        for vid in ("V1", "V0001", "001", "V001.x", "../V001", ""):
            with self.subTest(vid=vid):
                self.assertRefused(base_facts(), 0, vid=vid)

    def test_rule_1_errors_and_prelude(self) -> None:
        diag = [{"line": 3, "col": 0, "message": "unexpected token"}]
        for key in ("header_errors", "parse_errors", "elab_errors"):
            with self.subTest(key=key):
                self.assertRefused(self.changed(**{key: diag}), 1)
        self.assertRefused(self.changed(prelude=True), 1)

    def test_rule_2_import_whitelist(self) -> None:
        for module in ("Std", "Lean", "Lean.Elab.Command", "FormalCore.Trace", "FormalInstances.Fusion01",
                       "FormalVariants.Gsai01.Base", "FormalVariants.Gsai01.V002", "FormalCore.Shield.Extra"):
            with self.subTest(module=module):
                f = base_facts()
                f["imports"].append({"module": module, "line": 3})
                self.assertRefused(f, 2)
        f = base_facts()
        f["imports"] = [{"module": m, "line": i + 1} for i, m in enumerate(CASE.imports)]
        self.assertEqual(reasons(f), [])

    def test_rule_3_only_the_allowed_command_kinds(self) -> None:
        self.assertEqual(sorted(k.rsplit(".", 1)[1] for k in admit.ALLOWED_COMMANDS),
                         ["declaration", "end", "eoi", "moduleDoc", "namespace", "open"])
        forbidden = ("macro", "macro_rules", "syntax", "elab", "elab_rules", "notation", "mixfix", "eval", "initialize",
                     "attribute", "set_option", "in", "section", "variable", "universe", "mutual", "deriving",
                     "check", "print", "printAxioms", "export", "syntaxAbbrev", "declare_syntax_cat", "builtin_initialize")
        for kind in forbidden:
            with self.subTest(kind=kind):
                self.assertRefused(self.with_command(1, kind=f"Lean.Parser.Command.{kind}"), 3)
        for kind in ("Lean.runCmd", "Lean.Parser.Command.unknown_future_command", ""):
            with self.subTest(kind=kind):
                self.assertRefused(self.with_command(1, kind=kind), 3)
        f = base_facts()
        f["commands"].insert(0, command(0, "moduleDoc", 3, "/-! doc -/", "", tokens=[]))
        for i, c in enumerate(f["commands"]):
            c["i"] = i
        self.assertEqual(reasons(f), [])

    def test_rule_4_in_prefixes(self) -> None:
        for prefix in ("Lean.Parser.Command.open", "Lean.Parser.Command.set_option"):
            with self.subTest(prefix=prefix):
                self.assertRefused(self.with_command(2, in_prefixes=[prefix]), 4)

    def test_rule_5_set_option_in_every_form(self) -> None:
        for form in ("command", "in", "nested"):
            with self.subTest(form=form):
                option = {"name": "maxRecDepth", "value": "2048", "line": 6, "cmd": 2, "form": form}
                self.assertRefused(self.changed(set_options=[option]), 5)

    def test_rule_6_effects_and_registered_tokens(self) -> None:
        self.assertRefused(self.with_command(2, effect="attribute in Lean.Parser.Command.declaration"), 6)
        consistent = self.with_command(2, effect="attribute in Lean.Parser.Command.declaration")
        consistent["first_effect"] = 2
        self.assertTrue(any("command 2 is an effect" in r for r in reasons(consistent)))
        # facts that contradict themselves (a first effect that no command has) are refused too:
        # LeanLint's own rule cannot read them, and the policy fails closed
        self.assertRefused(self.changed(first_effect=2), 0)
        self.assertRefused(self.changed(registered_tokens=["≼"]), 6)
        self.assertRefused(self.with_command(1, new_tokens=["≼"]), 6)

    def test_rule_7_only_plain_def_and_theorem(self) -> None:
        self.assertEqual(admit.ALLOWED_DECLARATIONS, ("definition", "theorem"))
        for kind in ("instance", "abbrev", "example", "structure", "class", "inductive", "classInductive", "axiom",
                     "opaque", "definition2", ""):
            with self.subTest(kind=kind):
                self.assertRefused(self.with_decl(kind=kind), 7)
        self.assertRefused(self.with_decl(attributes=["simp"]), 7)
        self.assertRefused(self.with_decl(deriving=["Repr"]), 7)
        for flag in ("unsafe", "partial", "noncomputable"):
            with self.subTest(flag=flag):
                self.assertRefused(self.with_decl(**{flag: True}), 7)
        for visibility in ("private", "protected", "public", "private protected"):
            with self.subTest(visibility=visibility):
                self.assertRefused(self.with_decl(visibility=visibility), 7)
        self.assertRefused(self.with_command(2, decl=None), 7)

    def test_rule_8_markers(self) -> None:
        for marker in admit.leanlint().MARKERS:
            with self.subTest(marker=marker):
                m = {"marker": marker, "name": "cert_eq", "line": 7, "cmd": 3}
                self.assertRefused(self.changed(markers=[m]), 8)

    def test_rule_9_names_stay_in_the_variants_namespace(self) -> None:
        for full in ("FormalVariants.Gsai01.cert", "FormalVariants.Gsai01.V002.cert", "FormalVariants.Gsai01.V0010.cert",
                     "FormalVariants.Gsai01.V001", "FormalCore.Shield.Certified", "cert", "FormalVariants.Gsai01.refSpec",
                     "FormalVariants.Gsai01.Registry.tierE"):
            with self.subTest(full=full):
                self.assertRefused(self.with_decl(full_name=full), 9)
        self.assertRefused(self.with_decl(name="_root_.FormalVariants.Gsai01.V001.cert"), 9)
        self.assertRefused(self.with_decl(name="«_root_».x", full_name=f"{NS}.«_root_».x"), 9)
        self.assertRefused(self.with_decl(name=None, full_name=None), 9)
        for namespace in ("FormalVariants.Gsai01", "FormalVariants.Gsai01.V002", f"{NS}.Inner", "Other"):
            with self.subTest(namespace=namespace):
                self.assertRefused(self.with_command(2, namespace=namespace), 9)
        # a dotted name below the namespace, and a full name written at the top level, are fine
        self.assertEqual(reasons(self.with_decl(name="Helper.lemma", full_name=f"{NS}.Helper.lemma")), [])
        self.assertEqual(reasons(self.with_command(2, namespace="", decl=decl("definition", f"{NS}.cert", full_name=f"{NS}.cert"))), [])
        # the same module as another variant id is refused: the names belong to V001 only
        self.assertRefused(base_facts(), 9, vid="V002")

    def test_rule_10_no_scope_or_code_keyword_inside_a_declaration(self) -> None:
        for atom in admit.FORBIDDEN_ATOMS:
            with self.subTest(atom=atom):
                tokens = [[7, 0, "atom", "theorem"], [7, 30, "atom", atom]]
                self.assertRefused(self.with_command(3, tokens=tokens), 10)
        # an identifier that merely is spelled like one is not the keyword
        self.assertEqual(reasons(self.with_command(3, tokens=[[7, 0, "atom", "theorem"], [7, 30, "ident", "open"]])), [])

    def test_rule_11_leanlints_library_rules(self) -> None:
        known = {m: p for m, p in KNOWN.items() if m != "FormalInstances.Gsai01"}
        got = reasons(base_facts(), known=known)
        self.assertEqual([r.split(":")[0] for r in got], ["rule 11"], got)
        option = {"name": "linter.all", "value": "false", "line": 6, "cmd": 2, "form": "nested"}
        self.assertRefused(self.changed(set_options=[option]), 11)
        notation = self.with_command(1, kind="Lean.Parser.Command.notation")
        self.assertRefused(notation, 11)

    def test_every_reason_cites_a_rule(self) -> None:
        f = self.changed(prelude=True, registered_tokens=["x"], first_effect=1)
        f["imports"].append({"module": "Lean", "line": 3})
        f["commands"][1].update(kind="Lean.Parser.Command.macro", effect="Lean.Parser.Command.macro")
        got = reasons(f)
        self.assertGreater(len(got), 4)
        for r in got:
            self.assertRegex(r, r"^rule (0|1|2|3|4|5|6|7|8|9|10|11): ")


class AdmitRunTests(unittest.TestCase):
    """How admit.py starts LeanLint's parser. No Lean runs here: subprocess.run is replaced."""

    def test_the_run_outside_the_repository_names_the_pinned_toolchain(self) -> None:
        """The facts run starts in a temp folder, so that a file the module's code wrote would land
        there. Where `lake` is elan's proxy (the private repository's CI runner), elan finds no lean-toolchain file there
        and has no default, so the run carries ELAN_TOOLCHAIN, the pinned toolchain, in its
        environment; the headers run starts in the repository and needs none. No lean-toolchain
        file is put into the temp folder. (CI, a draft pull request at fcb40a9: every fixture failed with
        elan's "no default toolchain configured".)"""
        ll = admit.leanlint()
        calls = []

        def fake_run(command, **kwargs):
            calls.append((list(command), kwargs, sorted(p.name for p in pathlib.Path(kwargs["cwd"]).iterdir())
                          if "--out" in command else None))
            if "--groups" in command:
                paths = command[command.index("--groups") + 1:]
                out = "".join(json.dumps({"file": path, "imports": [], "load": ["Init"]}) + "\n" for path in paths)
                return subprocess.CompletedProcess(command, 0, out, "")
            return subprocess.CompletedProcess(command, 1, "", "stopped by the test")

        with mock.patch.object(admit.subprocess, "run", fake_run), \
                mock.patch.dict(os.environ, {"ELAN_TOOLCHAIN": "some-other-toolchain", "KEEP_ME": "1"}):
            facts, problems = admit.lean_facts("def x : Nat := 1\n", "V001")
        self.assertIsNone(facts)
        self.assertTrue(any("LeanLint --out exited 1" in p for p in problems))
        (groups_cmd, groups_kw, _), (out_cmd, out_kw, in_tmp) = calls
        self.assertIn("--groups", groups_cmd)
        self.assertEqual(groups_kw["cwd"], ROOT)
        self.assertNotIn("env", groups_kw)                 # inside the repository the lean-toolchain file decides
        self.assertEqual(out_cmd[:2], ["lake", "-d"])
        tmp = pathlib.Path(out_kw["cwd"])
        self.assertFalse(tmp == ROOT or ROOT in tmp.parents)
        self.assertEqual(in_tmp, ["V001.lean"])             # the candidate only: no lean-toolchain file beside it
        self.assertEqual(out_kw["env"]["ELAN_TOOLCHAIN"], ll.validate.PINNED_LEAN_TOOLCHAIN)
        self.assertEqual(out_kw["env"]["ELAN_TOOLCHAIN"] + "\n", (ROOT / "lean-toolchain").read_text(encoding="utf-8"))
        self.assertEqual(out_kw["env"]["KEEP_ME"], "1")     # the rest of the environment is kept
        self.assertEqual(out_kw["env"]["PATH"], os.environ["PATH"])
        self.assertEqual(admit.lean_environment()["ELAN_TOOLCHAIN"], "leanprover/lean4:v4.34.1")

    def test_no_other_tool_starts_a_process_outside_the_repository(self) -> None:
        """Every other process the pilot's tools start has the repository as its working directory
        (pipeline.run's default, or an explicit cwd of ROOT), where elan reads the lean-toolchain
        file. A new call with another working directory has to be looked at as admit.py's was."""
        for name in ("emit.py", "metrics.py", "generate.py", "pipeline.py", "admit.py", "llm.py", "measures.py", "common.py"):
            source = (VARIANTS / name).read_text(encoding="utf-8")
            outside = [line.strip() for line in source.split("\n")
                       if "cwd=" in line and "cwd=ROOT" not in line and "cwd=common.ROOT" not in line
                       and "cwd: pathlib.Path = ROOT" not in line and "cwd=cwd" not in line]
            self.assertEqual(outside, ["proc = subprocess.run(command, cwd=tmp, env=lean_environment(), capture_output=True, text=True,"]
                             if name == "admit.py" else [], name)
        self.assertEqual(pipeline.run.__defaults__, (ROOT,))


class AdmitParallelTests(unittest.TestCase):
    def test_in_parallel_keeps_the_order_and_every_result(self) -> None:
        with mock.patch.object(admit, "leanlint", lambda: None):
            self.assertEqual(admit.in_parallel(lambda n: n * n, list(range(40))), [n * n for n in range(40)])
            self.assertEqual(admit.in_parallel(lambda n: n, []), [])
            self.assertEqual(admit.in_parallel(lambda n: n + 1, [1]), [2])
            with self.assertRaises(ZeroDivisionError):      # a failure in one item is not swallowed
                admit.in_parallel(lambda n: 1 // n, [1, 0, 2])


class AdmitFixtureTests(unittest.TestCase):
    """The fixtures and the table the self-test compares them with, read as text."""

    def names(self) -> list[str]:
        return sorted(p.name[: -len(".lean.txt")] for p in admit.FIXTURES.glob("*.lean.txt"))

    def test_every_fixture_has_a_row_and_every_row_a_fixture(self) -> None:
        self.assertEqual(self.names(), sorted(admit.EXPECTED))
        self.assertFalse(list(admit.FIXTURES.glob("*.lean")), "a .lean fixture would be an orphan a library must build")

    def test_table_covers_the_designs_list_and_two_controls(self) -> None:
        design = {"import_extra", "instance", "macro", "macro_rules", "syntax", "elab", "notation", "infix", "prefix",
                  "postfix", "run_cmd", "eval", "set_option", "attribute", "open_in", "initialize"}
        plan = {"deriving", "attr_simp", "outside_namespace"}
        refused = {n for n, (ok, _) in admit.EXPECTED.items() if not ok}
        self.assertLessEqual(design | plan, refused)
        self.assertEqual({n for n, (ok, _) in admit.EXPECTED.items() if ok}, {"ok_tier_e", "ok_tier_p"})
        for name, (ok, rule) in admit.EXPECTED.items():
            self.assertEqual(rule is None, ok, name)
            if rule is not None:
                self.assertRegex(rule, r"^rule ([1-9]|10|11)$")

    def test_fixtures_are_the_control_plus_one_construct(self) -> None:
        def body(name: str) -> str:
            lines = admit.fixture_text(name).split("\n")
            return "\n".join(l for l in lines if not l.startswith("-- "))

        control = body("ok_tier_e")
        for name in self.names():
            text = admit.fixture_text(name)
            self.assertIn(f"namespace {CASE.module(common.FIXTURE_ID)}", text, name)
            self.assertIn("never accepted as a variant and never shown to the model", text, name)
            if name not in ("ok_tier_e", "ok_tier_p"):
                self.assertNotEqual(body(name), control, name)
        for name in ("run_cmd", "eval", "initialize", "run_tac"):
            self.assertIn(admit.SENTINEL, admit.fixture_text(name), name)


# ---------------------------------------------------------------------------------------------
# H2-Lean: the tree edit distance and the calibration file


def T(label: str, *children) -> tuple:
    return (label, tuple(children))


def size(t: tuple) -> int:
    return 1 + sum(size(c) for c in t[1])


def ted_reference(a: tuple, b: tuple) -> int:
    """The textbook recursion on forests, memoized: delete the rightmost root, insert the rightmost
    root, or match the two rightmost trees. Slow and plainly right; `measures.ted` must agree."""

    @functools.lru_cache(maxsize=None)
    def forest(f: tuple, g: tuple) -> int:
        if not f:
            return sum(size(t) for t in g)
        if not g:
            return sum(size(t) for t in f)
        v, w = f[-1], g[-1]
        return min(forest(f[:-1] + v[1], g) + 1,
                   forest(f, g[:-1] + w[1]) + 1,
                   forest(f[:-1], g[:-1]) + forest(v[1], w[1]) + (v[0] != w[0]))

    return forest((a,), (b,))


def random_tree(rng: random.Random, nodes: int) -> tuple:
    """A random ordered tree with `nodes` nodes and labels from a small alphabet."""
    if nodes == 1:
        return T(rng.choice("abc"))
    rest = nodes - 1
    parts = []
    while rest:
        k = rng.randint(1, rest)
        parts.append(k)
        rest -= k
    return T(rng.choice("abc"), *(random_tree(rng, k) for k in parts))


def relabel_one(t: tuple, target: int, counter: list[int]) -> tuple:
    """t with the label of its `target`-th node, in preorder, changed."""
    here = counter[0]
    counter[0] += 1
    return (t[0] + "'" if here == target else t[0], tuple(relabel_one(c, target, counter) for c in t[1]))


class TedTests(unittest.TestCase):
    def test_tree_from_json(self) -> None:
        self.assertEqual(measures.tree_from_json(["app", ["const:f"], ["lam", ["const:Int"], ["bvar:0"]]]),
                         T("app", T("const:f"), T("lam", T("const:Int"), T("bvar:0"))))
        self.assertEqual(measures.tree_size(measures.tree_from_json(["a", ["b", ["c"]], ["d"]])), 4)
        for bad in ("a", [], [1], ["a", "b"], ["a", []], ["a", ["b", 3]], {"a": []}, None):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                measures.tree_from_json(bad)
        deep: list = ["leaf"]
        for _ in range(5000):
            deep = ["n", deep]
        self.assertEqual(measures.tree_size(measures.tree_from_json(deep)), 5001)

    def test_mirroring_both_trees_changes_no_distance(self) -> None:
        """`ted` runs Zhang and Shasha's algorithm on the pair as given or on the mirrored pair,
        whichever is less work. The two give one value: checked here on random pairs, with the
        algorithm called in each orientation directly."""
        rng = random.Random(20261110)
        for _ in range(400):
            a, b = random_tree(rng, rng.randint(1, 12)), random_tree(rng, rng.randint(1, 12))
            self.assertEqual(measures.mirror(measures.mirror(a)), a)
            self.assertEqual(measures.tree_size(measures.mirror(a)), measures.tree_size(a))
            as_given = measures.zhang_shasha(measures._index(a), measures._index(b))
            mirrored = measures.zhang_shasha(measures._index(measures.mirror(a)), measures._index(measures.mirror(b)))
            self.assertEqual(as_given, mirrored)
            self.assertEqual(measures.ted(a, b), as_given)
            self.assertEqual(measures.ted(b, a), as_given)
        self.assertEqual(measures.mirror(T("a", T("b", T("c"), T("d")), T("e"))), T("a", T("e"), T("b", T("d"), T("c"))))
        # a tree whose large subtree comes last is less work mirrored, and the choice is by that work
        right_heavy = T("r", T("x"), T("r", T("x"), T("r", T("x"), T("r", T("x"), T("y")))))
        self.assertLess(measures._work(measures._index(measures.mirror(right_heavy))), measures._work(measures._index(right_heavy)))

    def test_copying_repeated_subtrees_changes_no_distance(self) -> None:
        """`zhang_shasha` copies the distances of a pair of key-root subtrees it has already done.
        `zhang_shasha_plain` works every pair out. They must agree, on trees with many repeated
        subtrees most of all."""
        rng = random.Random(20261110)
        for k in range(600):
            a, b = random_tree(rng, rng.randint(1, 16)), random_tree(rng, rng.randint(1, 16))
            ia, ib = measures._index(a), measures._index(b)
            self.assertEqual(measures.zhang_shasha(ia, ib), measures.zhang_shasha_plain(ia, ib))
        # trees built from a few repeated pieces, as a Lean term is
        leaf = T("app", T("const:OfNat.ofNat"), T("const:Int"), T("lit:15"))
        cmp_ = lambda x: T("app", T("const:LE.le"), T("const:Int"), leaf, x)          # noqa: E731
        conj = lambda p, q: T("app", T("const:And"), p, q, T("app", T("const:inst"), p, q))   # noqa: E731
        a = conj(cmp_(T("bvar:0")), conj(cmp_(T("bvar:1")), conj(cmp_(T("bvar:0")), cmp_(T("bvar:2")))))
        b = conj(conj(cmp_(T("bvar:2")), cmp_(T("bvar:0"))), cmp_(T("bvar:1")))
        for x, y in ((a, b), (b, a), (a, a), (measures.mirror(a), measures.mirror(b))):
            ix, iy = measures._index(x), measures._index(y)
            self.assertEqual(measures.zhang_shasha(ix, iy), measures.zhang_shasha_plain(ix, iy))
        # equal subtrees get one shape number, different ones do not
        shapes = measures._shapes(measures._index(a))
        labels = measures._index(a)[0]
        self.assertEqual(len({s for s, label in zip(shapes, labels) if label == "lit:15"}), 1)
        self.assertGreater(len(set(shapes)), 8)
        self.assertEqual(len(shapes), measures.tree_size(a))

    def test_pairs_worked_out_ahead_in_worker_processes_have_the_same_values(self) -> None:
        rng = random.Random(3)
        pairs = [(random_tree(rng, rng.randint(6, 14)), random_tree(rng, rng.randint(6, 14))) for _ in range(12)]
        want = [measures.zhang_shasha_plain(measures._index(a), measures._index(b)) for a, b in pairs]
        for a, b in pairs:
            measures._TED.pop((a, b), None)
            measures._TED.pop((b, a), None)
        measures.ted_many(pairs, workers=3)
        with mock.patch.object(measures, "zhang_shasha", side_effect=AssertionError("worked out again")):
            if all(pair in measures._TED for pair in pairs):      # a pool was available here
                self.assertEqual([measures.ted(a, b) for a, b in pairs], want)
        self.assertEqual([measures.ted(a, b) for a, b in pairs], want)
        # one worker, or nothing to do: the pairs are left for ted itself
        other = (T("a", T("b")), T("a", T("c"), T("d")))
        measures._TED.pop(other, None)
        measures.ted_many([other], workers=1)
        self.assertNotIn(other, measures._TED)
        self.assertEqual(measures.ted(*other), 2)
        measures.ted_many([])

    def test_a_distance_is_computed_once_per_process(self) -> None:
        a, b = T("p", T("q"), T("r", T("s"))), T("p", T("r", T("s")), T("q"), T("t"))
        measures._TED.pop((a, b), None)
        measures._TED.pop((b, a), None)
        with mock.patch.object(measures, "zhang_shasha", wraps=measures.zhang_shasha) as spy:
            first = measures.ted(a, b)
            self.assertEqual(measures.ted(a, b), first)
            self.assertEqual(measures.ted(b, a), first)
            self.assertEqual(spy.call_count, 1)
            self.assertEqual(measures.ted(a, a), 0)       # equal trees: no run at all
            self.assertEqual(spy.call_count, 1)

    def test_identity_is_zero(self) -> None:
        rng = random.Random(1)
        for n in (1, 2, 5, 8, 40):
            t = random_tree(rng, n)
            self.assertEqual(measures.ted(t, t), 0)
            self.assertEqual(measures.h2(t, t), 0.0)

    def test_one_relabel_in_n_nodes_is_one_over_n(self) -> None:
        rng = random.Random(2)
        for n in (1, 3, 8, 25):
            t = random_tree(rng, n)
            for target in range(n):
                u = relabel_one(t, target, [0])
                self.assertEqual(measures.ted(t, u), 1)
                self.assertEqual(measures.h2(t, u), round(1 / n, 6))

    def test_insert_delete_and_known_distances(self) -> None:
        a = T("f", T("a"), T("b"))
        self.assertEqual(measures.ted(a, T("f", T("a"), T("b"), T("c"))), 1)  # insert a leaf
        self.assertEqual(measures.ted(a, T("f", T("g", T("a"), T("b")))), 1)  # insert an inner node
        self.assertEqual(measures.ted(a, T("a")), 2)                           # delete two
        self.assertEqual(measures.ted(a, T("f", T("b"), T("a"))), 2)           # the order of children counts
        self.assertEqual(measures.h2(a, T("f", T("a"), T("b"), T("c"))), 0.25)  # over the larger tree
        # not capped at 1: a chain of three and a root with two leaves are 4 edits apart
        chain, fork = T("a", T("b", T("c"))), T("x", T("y"), T("z"))
        self.assertEqual(measures.ted(chain, fork), 4)
        self.assertEqual(measures.h2(chain, fork), round(4 / 3, 6))

    def test_symmetry_and_bounds(self) -> None:
        rng = random.Random(3)
        for _ in range(100):
            a, b = random_tree(rng, rng.randint(1, 12)), random_tree(rng, rng.randint(1, 12))
            d = measures.ted(a, b)
            self.assertEqual(d, measures.ted(b, a))
            self.assertGreaterEqual(d, abs(size(a) - size(b)))
            self.assertLessEqual(d, max(size(a), size(b)) + min(size(a), size(b)))
            self.assertTrue(0.0 <= measures.h2(a, b) < 2.0)
            self.assertEqual(measures.tree_size(a), size(a))

    def test_agrees_with_the_plain_recursion_on_200_random_pairs(self) -> None:
        rng = random.Random(20261109)
        for _ in range(200):
            a, b = random_tree(rng, rng.randint(1, 8)), random_tree(rng, rng.randint(1, 8))
            self.assertEqual(measures.ted(a, b), ted_reference(a, b), (a, b))

    def test_operand_order_of_commutative_boolean_operators_can_be_ignored(self) -> None:
        """`h2_commutative` charges nothing for swapped operands of `&&`, `||`, the conjunction and the
        disjunction, the Decidable instance of a conjunction included; `h2` charges for them."""
        p, q, dp, dq = T("const:P", T("bvar:0")), T("const:Q"), T("const:decP"), T("const:decQ")
        for op in ("const:Bool.and", "const:Bool.or", "const:And", "const:Or"):
            with self.subTest(op=op):
                one, other = T("app", T(op), p, q), T("app", T(op), q, p)
                self.assertGreater(measures.h2(one, other), 0)
                self.assertEqual(measures.h2_commutative(one, other), 0.0)
                self.assertEqual(measures.canonical_commutative(one), measures.canonical_commutative(other))
        conj = T("app", T("const:Decidable.decide"), T("app", T("const:And"), p, q), T("app", T("const:instDecidableAnd"), p, q, dp, dq))
        swap = T("app", T("const:Decidable.decide"), T("app", T("const:And"), q, p), T("app", T("const:instDecidableAnd"), q, p, dq, dp))
        self.assertGreater(measures.h2(conj, swap), 0)
        self.assertEqual(measures.h2_commutative(conj, swap), 0.0)
        # a swap nested inside a swap, as the calibration rewrite c02 has
        self.assertEqual(measures.h2_commutative(T("app", T("const:Bool.and"), conj, T("const:R")),
                                                 T("app", T("const:Bool.and"), T("const:R"), swap)), 0.0)
        # nothing else moves: other operators keep their order, an instance paired the wrong way round is
        # not hidden, and nested operators are not re-associated
        for a, b in ((T("app", T("const:HSub.hSub"), p, q), T("app", T("const:HSub.hSub"), q, p)),
                     (T("app", T("const:Bool.and"), p), T("app", T("const:Bool.and"), q)),
                     (conj, T("app", T("const:Decidable.decide"), T("app", T("const:And"), q, p), T("app", T("const:instDecidableAnd"), q, p, dp, dq))),
                     (T("app", T("const:Bool.and"), T("app", T("const:Bool.and"), p, q), dp),
                      T("app", T("const:Bool.and"), p, T("app", T("const:Bool.and"), q, dp)))):
            self.assertGreater(measures.h2_commutative(a, b), 0, (a, b))
        rng = random.Random(11)
        for _ in range(50):
            t = random_tree(rng, rng.randint(1, 14))
            c = measures.canonical_commutative(t)
            self.assertEqual(c, t)  # no commutative operator in these trees: nothing changes
            self.assertEqual(measures.canonical_commutative(c), c)
        both = measures.canonical_commutative(T("app", T("const:Bool.and"), conj, swap))
        self.assertEqual(measures.canonical_commutative(both), both)
        self.assertEqual(measures.tree_size(both), 2 + 2 * size(conj))

    def test_the_second_distance_is_reported_only(self) -> None:
        """The order-insensitive distance gates nothing and reaches no prompt: the pipeline and the
        loop do not name it, and no prompt file speaks of operand order."""
        for name in ("pipeline.py", "generate.py", "admit.py", "emit.py", "llm.py"):
            source = (VARIANTS / name).read_text(encoding="utf-8")
            self.assertNotIn("commutative", source, name)
        for path in sorted((VARIANTS / "prompts").glob("*.txt")):
            text = path.read_text(encoding="utf-8").lower()
            for word in ("commutative", "operand", "reorder", "swap"):
                self.assertNotIn(word, text, path.name)

    def test_renaming_is_invisible_because_binder_names_are_not_in_the_tree(self) -> None:
        """VariantTerms.lean prints a binder as ["lam", type, body] and a variable as its de Bruijn
        index, so two terms that differ only in variable names give one tree."""
        one = measures.tree_from_json(["lam", ["const:Int"], ["app", ["const:f"], ["bvar:0"]]])
        self.assertEqual(measures.ted(one, one), 0)


DUMP = """VARIANT Ref.cert R
AXIOMS -
NODES 3
TREE ["app",["const:f"],["lit:1"]]
END
VARIANT Cal.c01 R
AXIOMS -
NODES 3
TREE ["app",["const:f"],["lit:1"]]
END
VARIANT Cal.c02 R
AXIOMS propext
NODES 4
TREE ["app",["const:g"],["lit:1"],["lit:2"]]
END
VARIANT Lib.V001 E
TYPE Lib.V001.cert (@pi default Int Bool)
TYPE Lib.V001.cert_eq (Eq.{1} Bool Lib.V001.cert Ref.cert)
AXIOMS Quot.sound,propext
ERROR the normalized tree of Lib.V001.cert holds the project constant Lib.Opaque, which has no value to unfold
END
"""


class CalibrationTests(unittest.TestCase):
    def case(self):
        return dataclasses.replace(CASE, reference_cert="Ref.cert", calibration_module="Cal",
                                   calibration_rewrites=(("c01", "the same"), ("c02", "another head and one more argument")))

    def test_parse_terms(self) -> None:
        terms = metrics.parse_terms(DUMP)
        self.assertEqual(list(terms), ["Ref.cert", "Cal.c01", "Cal.c02", "Lib.V001"])
        self.assertEqual(terms["Cal.c02"]["axioms"], ["propext"])
        self.assertEqual(terms["Cal.c02"]["nodes"], 4)
        self.assertEqual(terms["Ref.cert"]["tree"], T("app", T("const:f"), T("lit:1")))
        v = terms["Lib.V001"]
        self.assertEqual((v["tier"], v["tree"], v["axioms"]), ("E", None, ["Quot.sound", "propext"]))
        self.assertEqual(v["types"]["Lib.V001.cert"], "(@pi default Int Bool)")
        self.assertEqual(len(v["errors"]), 1)
        with self.assertRaisesRegex(metrics.MetricsError, "no tree for Lib.V001"):
            metrics.term(terms, "Lib.V001")
        with self.assertRaisesRegex(metrics.MetricsError, "no record of Nope"):
            metrics.term(terms, "Nope")

    def test_parse_terms_rejects_what_it_does_not_know(self) -> None:
        probes = {
            "unknown line: 'warning": DUMP.replace("NODES 4\n", "NODES 4\nwarning: something\n"),
            "unknown line: ''": DUMP.replace("NODES 4\n", "NODES 4\n\n"),
            "a line outside a VARIANT record: 'warning": DUMP + "warning: something\n",
            "has no END": DUMP[: DUMP.rindex("END")],
            "is not the tree's": DUMP.replace("NODES 4", "NODES 5"),
            "TREE out of order": DUMP.replace("NODES 4\n", ""),
            "VARIANT out of order": DUMP.replace("VARIANT Cal.c01 R", "VARIANT Ref.cert R"),
            "not a tree": DUMP.replace('["lit:2"]', '"lit:2"'),
            "END of an incomplete record": DUMP.replace("AXIOMS propext\n", ""),
            "a line outside a VARIANT record: 'AXIOMS": "AXIOMS -\n" + DUMP,
        }
        for msg, probe in probes.items():
            with self.subTest(msg=msg), self.assertRaisesRegex(metrics.MetricsError, msg):
                metrics.parse_terms(probe)

    def test_calibration_is_the_largest_rewrite_distance(self) -> None:
        cal = metrics.calibration(self.case(), metrics.parse_terms(DUMP))
        self.assertEqual(sorted(cal), ["algorithm", "case", "normalization", "reference_nodes", "rewrites", "rule", "threshold"])
        self.assertEqual(cal["reference_nodes"], 3)
        self.assertEqual([r["distance"] for r in cal["rewrites"]], [0.0, 0.5])  # relabel the head, insert a leaf: 2 of 4
        self.assertEqual(cal["threshold"], 0.5)
        for r in cal["rewrites"]:
            self.assertEqual(sorted(r), ["description", "distance", "id", "nodes"])

    def test_committed_calibration_has_the_plans_shape(self) -> None:
        """The committed file: eight rewrites, c01 to c08, and a threshold equal to their largest
        distance. That it is what Lean's term dump gives is `metrics.py calibrate --check`, in CI's
        lean job."""
        text = CASE.calibration.read_text(encoding="utf-8")
        cal = json.loads(text)
        self.assertEqual(text, metrics.dump_json(cal))
        self.assertEqual(sorted(cal), ["algorithm", "case", "normalization", "reference_nodes", "rewrites", "rule", "threshold"])
        self.assertEqual(cal["case"], CASE.case_id)
        self.assertEqual([r["id"] for r in cal["rewrites"]], [f"c0{k}" for k in range(1, 9)])
        self.assertEqual([(r["id"], r["description"]) for r in cal["rewrites"]], list(CASE.calibration_rewrites))
        self.assertEqual(cal["threshold"], max(r["distance"] for r in cal["rewrites"]))
        self.assertTrue(0.0 < cal["threshold"] < 1.0)
        self.assertIn("strictly greater", cal["rule"])

    def test_terms_items_start_with_the_reference_and_the_rewrites(self) -> None:
        items = metrics.terms_items(CASE)
        self.assertEqual(items[0], ("FormalVariants.Gsai01.Base", "FormalVariants.Gsai01.refCert", "R"))
        self.assertEqual(items[1:9], [("FormalVariants.Gsai01.Calibration", f"FormalVariants.Gsai01.Calibration.c0{k}", "R")
                                      for k in range(1, 9)])


# ---------------------------------------------------------------------------------------------
# H1: the Jaccard distance and the grid export

GRID = {"case": "gsai-01", "world": "standardWorld", "x": [100, 101], "u": [-1, 1], "points": 6,
        "order": "states outer, proposals inner"}


def h1_text(*rows: tuple[str, str, str], grid: dict = GRID) -> str:
    lines = [json.dumps({"grid": grid})] + [json.dumps({"id": i, "tier": t, "pass": p}) for i, t, p in rows]
    return "\n".join(lines) + "\n"


class JaccardTests(unittest.TestCase):
    def test_jaccard_distance(self) -> None:
        j = measures.jaccard_distance
        self.assertEqual(j(set(), set()), 0.0)          # two empty pass sets do not differ
        self.assertEqual(j({1, 2}, {1, 2}), 0.0)
        self.assertEqual(j({1, 2}, {3}), 1.0)           # disjoint
        self.assertEqual(j({1}, set()), 1.0)
        self.assertEqual(j({1, 2, 3}, {2, 3, 4}), 0.5)  # 2 shared of 4
        self.assertEqual(j({1, 2, 3}, {1, 2}), round(1 / 3, 6))
        self.assertEqual(j({1, 2}, {1, 2, 3}), j({1, 2, 3}, {1, 2}))
        rng = random.Random(7)
        for _ in range(100):
            a = {rng.randrange(20) for _ in range(rng.randrange(12))}
            b = {rng.randrange(20) for _ in range(rng.randrange(12))}
            d = j(a, b)
            self.assertTrue(0.0 <= d <= 1.0)
            self.assertEqual(d == 0.0, a == b)

    def test_parse_h1(self) -> None:
        h = metrics.parse_h1(h1_text(("reference", "R", "011011"), ("V001", "E", "011011"), ("V002", "P", "001001")), CASE)
        self.assertEqual(h["order"], ["reference", "V001", "V002"])
        self.assertEqual(h["tier"], {"reference": "R", "V001": "E", "V002": "P"})
        self.assertEqual(h["pass"]["reference"], {1, 2, 4, 5})
        self.assertEqual(h["pass"]["V002"], {2, 5})
        self.assertEqual(measures.jaccard_distance(h["pass"]["reference"], h["pass"]["V001"]), 0.0)
        self.assertEqual(measures.jaccard_distance(h["pass"]["reference"], h["pass"]["V002"]), 0.5)
        # index -> point: states outer, proposals inner
        self.assertEqual([(metrics.state_of(GRID, i), metrics.proposal_of(GRID, i)) for i in range(6)],
                         [(100, -1), (100, 0), (100, 1), (101, -1), (101, 0), (101, 1)])

    def test_parse_h1_rejects_what_it_does_not_know(self) -> None:
        ref = ("reference", "R", "011011")
        probes = {
            "no reference line": h1_text(),
            "not the grid": json.dumps({"id": "reference", "tier": "R", "pass": "011011"}) + "\n" + h1_text(ref),
            "not this case's": h1_text(ref, grid={**GRID, "case": "fusion-01"}),
            "its ranges give 6": h1_text(ref, grid={**GRID, "points": 7}),
            "are not allowed here": h1_text(("V001", "E", "011011")),
            "are not allowed here ": h1_text(ref, ("V001", "R", "011011")),
            "are not allowed here  ": h1_text(ref, ("control", "P", "011011")),
            "listed twice": h1_text(ref, ("V001", "P", "011011"), ("V001", "P", "011011")),
            "is not 6 characters of 0 and 1": h1_text(ref, ("V001", "P", "01101")),
            "is not 6 characters of 0 and 1 ": h1_text(ref, ("V001", "P", "01101x")),
            "not a pass-set line": h1_text(ref) + json.dumps({"id": "V001", "tier": "P"}) + "\n",
            "not JSON": h1_text(ref) + "warning: x\n",
        }
        for msg, probe in probes.items():
            with self.subTest(msg=msg), self.assertRaisesRegex(metrics.MetricsError, msg.strip()):
                metrics.parse_h1(probe, CASE)

    def test_grid_is_the_plans(self) -> None:
        """The grid's constants as H1Export.lean states them: 61 safe states by 45
        proposals. The export's own first line, which Lean prints, is checked against these by
        `metrics.py --check` in CI's lean job."""
        text = CASE.h1_export.read_text(encoding="utf-8")
        for constant in ("def xMin : Int := 100", "def xMax : Int := 160", "def uMin : Int := -22", "def uMax : Int := 22"):
            self.assertIn(constant, text)
        self.assertNotIn("#eval", text.split("-/", 1)[1])
        self.assertEqual((160 - 100 + 1) * (22 + 22 + 1), 2745)
        self.assertEqual(sorted(metrics.fixed_hashes(CASE)), ["calibration_sha256", "grid_sha256"])
        self.assertEqual(metrics.fixed_hashes(CASE)["grid_sha256"], common.sha256_file(CASE.h1_export))


# ---------------------------------------------------------------------------------------------
# The pipeline's pure parts and the receipt. The stages themselves need Lean:
# `generate.py selftest` runs them on the fixtures.

PROVENANCE = {"attempt_id": "gsai01-P-0002", "model": "claude-fable-5-1", "prompt_id": "tier_p", "rounds": 1,
              "assist": "none", "transcript_sha256": "c" * 64}


def passed_result(tier: str = "P"):
    r = pipeline.Result(case="gsai01", tier=tier, variant_id="V003", passed=True)
    r.measured = {
        "theorems": [f"FormalVariants.Gsai01.V003.{'certified' if tier == 'P' else 'cert_eq'}"],
        "obligation_type_sha256": "a" * 64, "axioms": ["Quot.sound", "propext"], "cert_tree_nodes": 189,
        "cert_tree_sha256": "b" * 64,
        "h2_lean": {"vs_reference": 0.686709, "min_vs_earlier": None, "threshold": 0.544304},
        "h1": {"vs_reference": 0.25, "min_vs_earlier": 0.1} if tier == "P" else None,
    }
    return r


class PipelineTests(unittest.TestCase):
    def test_stage_and_reason_names_are_the_plans(self) -> None:
        # the plan's stages, and one more that only a case with a pass-set floor has (fusion-01)
        self.assertEqual(pipeline.STAGES, ("admission", "build", "harness", "axioms", "duplicate_h2", "h1_zero", "pass_floor", "accept"))
        self.assertEqual(set(pipeline.REASONS), {"admission", "build", "harness", "axioms", "duplicate_h2", "h1_zero", "pass_floor",
                                                 "timeout"})
        self.assertEqual(common.REASONS[:len(pipeline.REASONS)], pipeline.REASONS)
        self.assertEqual(set(common.REASONS) - set(common.reasons_of(CASE)), {"pass_floor"})     # gsai-01 has no such stage
        self.assertEqual(common.reasons_of(common.case("fusion01")), common.REASONS)
        self.assertEqual(pipeline.ALLOWED_AXIOMS, ("propext", "Quot.sound"))
        self.assertNotIn("Classical.choice", pipeline.ALLOWED_AXIOMS)
        self.assertEqual(pipeline.BUILD_TIMEOUT_SECONDS, 600)

    def test_fail_keeps_feedback_apart_from_the_log(self) -> None:
        r = pipeline.Result(case="gsai01", tier="E", variant_id="V001")
        r.fail("duplicate_h2", "duplicate_h2", ["H2-Lean to the reference is 0.100000, not above the threshold 0.544304"],
               ["the certificate is too close in structure to the reference"])
        self.assertEqual((r.stage, r.reason, r.passed, r.accepted), ("duplicate_h2", "duplicate_h2", False, False))
        self.assertIn("0.544304", r.errors[0])
        self.assertNotIn("0.544304", " ".join(r.feedback))
        r2 = pipeline.Result(case="gsai01", tier="E", variant_id="V001").fail("build", "build", ["error: x"])
        self.assertEqual(r2.feedback, r2.errors)

    def test_clip(self) -> None:
        self.assertEqual(pipeline.clip(["a", "b"]), ["a", "b"])
        many = pipeline.clip([f"line {i}" for i in range(500)])
        self.assertEqual(len(many), pipeline.MAX_ERROR_LINES + 1)
        self.assertEqual(many[-1], "... (cut)")
        long = pipeline.clip(["x" * 5000, "y" * 5000])
        self.assertEqual(long, ["x" * 5000, "... (cut)"])

    def test_lean_lines_drop_noise_and_scratch_paths(self) -> None:
        out = "\n".join([
            "✔ [3/6] Built FormalCore.Shield (12ms)",
            "✖ [5/6] Building FormalVariants.Gsai01.V001",
            "trace: .> LEAN_PATH=/x/y lean /x/y/V001.lean",
            f"error: {ROOT}/FormalVariants/Gsai01/V001.lean:12:4: unsolved goals",
            "",
            "/tmp/variants-harness-abc/V001Harness.lean:9:0: error: type mismatch",
        ])
        got = pipeline.lean_lines(out, {"/tmp/variants-harness-abc/V001Harness.lean": "harness"})
        self.assertEqual(got, ["✖ [5/6] Building FormalVariants.Gsai01.V001",
                               "error: FormalVariants/Gsai01/V001.lean:12:4: unsolved goals",
                               "harness:9:0: error: type mismatch"])

    def test_obligation_lines_are_namespace_free_and_pinned_per_tier(self) -> None:
        ns = CASE.module("V007")
        record = {"types": {f"{ns}.cert": "(@pi default Int (@pi default Int Bool))",
                            f"{ns}.cert_eq": CASE.obligations["E"][1].split(" ", 2)[2].replace("{V}", ns)},
                  "values": {}}
        self.assertEqual(pipeline.obligation_lines(record, CASE, "V007"), list(CASE.obligations["E"]))
        other = pipeline.obligation_lines(record, CASE, "V008")
        self.assertNotEqual(other, list(CASE.obligations["E"]))  # another variant's names do not fit
        for tier, names in (("E", ["cert", "cert_eq"]), ("P", ["cert", "fallback", "spec", "certified", "spec"])):
            self.assertEqual([line.split(" ")[1] for line in CASE.obligations[tier]], [f"{{V}}.{n}" for n in names])
        self.assertTrue(CASE.obligations["P"][-1].startswith("VALUE {V}.spec (FormalCore.Shield.Spec.mk Int Int Int "))
        self.assertTrue(CASE.obligations["P"][-1].endswith(" {V}.cert)"))
        self.assertEqual(CASE.obligations["P"][3], "TYPE {V}.certified (FormalCore.Shield.Certified Int Int Int {V}.spec {V}.fallback)")

    def test_evaluate_refuses_bad_calls_before_touching_anything(self) -> None:
        for kwargs, msg in (
            ({"accept": True}, "needs its provenance"),
            ({"accept": True, "provenance": PROVENANCE, "staged": ()}, "self-test's mode"),
        ):
            with self.subTest(msg=msg), self.assertRaisesRegex(pipeline.PipelineError, msg):
                pipeline.evaluate(CASE, "E", "", **kwargs)
        with self.assertRaisesRegex(pipeline.PipelineError, "not E or P"):
            pipeline.evaluate(CASE, "Q", "", accept=False)

    def test_selftest_table_covers_the_plans_fixtures(self) -> None:
        gen = load_tool("generate")
        self.assertEqual(set(gen.SELFTEST), {"control_e", "control_p", "neg_safe", "neg_classical", "neg_warning", "neg_renamed",
                                             "neg_rate", "neg_same_pass", "neg_timeout", "run_cmd", "floor_min_pass"})
        want = {"neg_safe": "harness", "neg_classical": "axioms", "neg_warning": "build", "neg_renamed": "duplicate_h2",
                "neg_rate": "duplicate_h2", "neg_same_pass": "h1_zero", "neg_timeout": "build", "run_cmd": "admission",
                "control_e": None, "control_p": None, "floor_min_pass": None}
        # the minimal-pass control passes on purpose: for gsai-01 no stage sets a floor on the pass set (its
        # rule was fixed and its attempts made before fusion-01's floor existed). It must pass one grid point
        # per state, the fallback
        self.assertEqual(gen.SELFTEST["floor_min_pass"][4], {"pass_set_size": 61})
        self.assertIsNone(CASE.pass_floor)
        self.assertNotIn("pass_set_size", pipeline.RECEIPT_KEYS)
        source = (VARIANTS / "pipeline.py").read_text(encoding="utf-8")
        self.assertEqual(source.count("pass_set_size"), 1)   # written once, for the self-test's report
        self.assertEqual({n: row[2] for n, row in gen.SELFTEST.items()}, want)
        self.assertEqual(gen.SELFTEST["neg_timeout"][3], "timeout")
        for name, (folder, _tier, _stage, _reason, _opts) in gen.SELFTEST.items():
            path = gen.FIXTURES / folder / f"{name}.lean.txt"
            self.assertTrue(path.is_file(), name)
            self.assertIn("never accepted as a variant and never shown to the model", path.read_text(encoding="utf-8"))
        padded = gen.fixture_text("controls", "neg_timeout", "V004", pad=True)
        self.assertEqual(sum(1 for line in padded.split("\n") if line.startswith("theorem pad")), gen.PAD_COUNT)
        self.assertNotIn(gen.PAD_MARKER, padded)
        self.assertNotIn(common.FIXTURE_ID, padded)
        self.assertIn("namespace FormalVariants.Gsai01.V004", padded)


class AcceptTests(unittest.TestCase):
    """Stage 7 on a temp case, with the Lean steps replaced by a stub."""

    def candidate(self, tmp: str, tier: str = "P"):
        c = temp_case(pathlib.Path(tmp))
        add_variant(c, "V001", "E")
        add_variant(c, "V002", tier, receipt=False)  # the candidate: built, no receipt yet
        emit.emit(c)
        result = dataclasses.replace(passed_result(tier), variant_id="V002")
        result.measured["theorems"] = [f"{c.module('V002')}.{'certified' if tier == 'P' else 'cert_eq'}"]
        return c, result

    def test_accept_writes_the_receipt_last_and_leaves_emit_check_clean(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            c, result = self.candidate(tmp)
            text = c.path("V002").read_text(encoding="utf-8")
            seen = {}

            def regen(case, vid):
                # when the reports are regenerated the candidate is in the registry and has no receipt
                seen["registry"] = case.registry.read_text(encoding="utf-8")
                seen["receipt"] = (case.receipts / f"{vid}.json").exists()
                return []

            self.assertTrue(pipeline.accept_candidate(c, result, text, {**PROVENANCE, "attempt_id": "gsai01-P-0001"}, regen))
            self.assertIn('("V002", FormalVariants.Gsai01.V002.cert, FormalVariants.Gsai01.V002.fallback)', seen["registry"])
            self.assertFalse(seen["receipt"])
            self.assertTrue(result.accepted)
            on_disk = json.loads((c.receipts / "V002.json").read_text(encoding="utf-8"))
            self.assertEqual(on_disk, result.receipt)
            self.assertEqual(pipeline.receipt_problems(on_disk), [])
            self.assertEqual(on_disk["source_sha256"], common.sha256_text(text))
            self.assertEqual(emit.problems(c), [])
            self.assertEqual(emit.accepted(c), [("V001", "E"), ("V002", "P")])
            self.assertEqual(common.next_variant_id(c), "V003")

    def test_a_failing_gate_refuses_and_writes_no_receipt(self) -> None:
        for said, reason in ((["tools/AxiomReport.lean's gate fails with the module in the package"], "axioms"),
                             (["lake build --wfail failed with the module in the package"], "build")):
            with self.subTest(reason=reason), tempfile.TemporaryDirectory() as tmp:
                c, result = self.candidate(tmp)
                ok = pipeline.accept_candidate(c, result, "text", PROVENANCE, lambda case, vid: said)
                self.assertFalse(ok)
                self.assertEqual((result.stage, result.reason, result.passed, result.accepted), ("accept", reason, False, False))
                self.assertIsNone(result.receipt)
                self.assertFalse((c.receipts / "V002.json").exists())
                # the caller's clean-up: remove the candidate, emit again
                c.path("V002").unlink()
                emit.emit(c)
                self.assertEqual(emit.problems(c), [])

    def test_bad_provenance_refuses_before_anything_is_written(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            c, result = self.candidate(tmp)
            before = c.registry.read_text(encoding="utf-8")
            with self.assertRaises(pipeline.PipelineError):
                pipeline.accept_candidate(c, result, "text", {"attempt_id": "x"}, lambda case, vid: [])
            self.assertEqual(c.registry.read_text(encoding="utf-8"), before)
            self.assertFalse((c.receipts / "V002.json").exists())


class ReceiptTests(unittest.TestCase):
    def test_receipt_has_exactly_the_schemas_keys(self) -> None:
        for tier in ("E", "P"):
            receipt = pipeline.make_receipt(CASE, passed_result(tier), "d" * 64, PROVENANCE)
            self.assertEqual(tuple(receipt), pipeline.RECEIPT_KEYS)
            self.assertEqual(pipeline.receipt_problems(receipt), [])
            self.assertEqual(receipt["schema"], "formal-variants-receipt/1")
            self.assertEqual((receipt["variant_id"], receipt["case"], receipt["tier"]), ("V003", "gsai-01", tier))
            self.assertEqual(receipt["module"], "FormalVariants.Gsai01.V003")
            self.assertEqual(receipt["calibration_sha256"], common.sha256_file(CASE.calibration))
            self.assertEqual((receipt["monitor"], receipt["rendering_provenance"]), (None, None))
            self.assertEqual(receipt["h1"] is None, tier == "E")
            json.dumps(receipt)
        self.assertEqual(set(pipeline.RECEIPT_KEYS) - {"schema"}, {
            "variant_id", "case", "tier", "module", "source_sha256", "theorems", "obligation_type_sha256", "axioms",
            "cert_tree_nodes", "cert_tree_sha256", "h2_lean", "h1", "attempt_id", "model", "prompt_id", "rounds", "assist",
            "human_assisted", "transcript_sha256", "calibration_sha256", "accepted_at", "monitor", "rendering_provenance"})

    def test_human_assisted_is_true_only_for_assist_human(self) -> None:
        for assist, flag in (("none", False), ("session", False), ("human", True)):
            receipt = pipeline.make_receipt(CASE, passed_result(), "d" * 64, {**PROVENANCE, "assist": assist})
            self.assertEqual((receipt["assist"], receipt["human_assisted"]), (assist, flag))
        with self.assertRaisesRegex(pipeline.PipelineError, "assist"):
            pipeline.make_receipt(CASE, passed_result(), "d" * 64, {**PROVENANCE, "assist": "model"})

    def test_unknown_or_missing_key_fails(self) -> None:
        receipt = pipeline.make_receipt(CASE, passed_result(), "d" * 64, PROVENANCE)
        for key in pipeline.RECEIPT_KEYS:
            short = {k: v for k, v in receipt.items() if k != key}
            with self.subTest(missing=key):
                self.assertTrue(pipeline.receipt_problems(short))
        self.assertTrue(pipeline.receipt_problems({**receipt, "note": "x"}))
        self.assertTrue(pipeline.receipt_problems([receipt]))
        for bad in ({k: v for k, v in PROVENANCE.items() if k != "model"}, {**PROVENANCE, "extra": 1}):
            with self.subTest(provenance=sorted(bad)), self.assertRaisesRegex(pipeline.PipelineError, "provenance keys"):
                pipeline.make_receipt(CASE, passed_result(), "d" * 64, bad)

    def test_bad_values_fail(self) -> None:
        receipt = pipeline.make_receipt(CASE, passed_result(), "d" * 64, PROVENANCE)
        probes = {
            "schema": "formal-variants-receipt/2", "variant_id": "V3", "tier": "R", "module": "FormalVariants.Gsai01.V004",
            "source_sha256": "d" * 63, "obligation_type_sha256": "xyz", "cert_tree_sha256": None, "calibration_sha256": 1,
            "transcript_sha256": "short", "theorems": [], "axioms": ["propext", "Classical.choice"], "cert_tree_nodes": 0,
            "h2_lean": {"vs_reference": 0.7, "threshold": 0.5}, "h1": None, "attempt_id": "", "model": 5, "rounds": -1,
            "assist": "robot", "human_assisted": True, "accepted_at": "yesterday", "monitor": {"module": "M"},
            "rendering_provenance": "typed",
        }
        for key, value in probes.items():
            with self.subTest(key=key):
                self.assertTrue(pipeline.receipt_problems({**receipt, key: value}), key)
        # a Tier E receipt has no H1; a record session (no API) has no model, prompt or transcript
        tier_e = pipeline.make_receipt(CASE, passed_result("E"), "d" * 64,
                                       {**PROVENANCE, "model": None, "prompt_id": None, "transcript_sha256": None, "assist": "session"})
        self.assertEqual(pipeline.receipt_problems(tier_e), [])
        self.assertTrue(pipeline.receipt_problems({**tier_e, "h1": {"vs_reference": 0.1, "min_vs_earlier": None}}))


# ---------------------------------------------------------------------------------------------
# The generation loop with canned replies and a stub pipeline. No network, no Lean.

SENTINEL_KEY = "sk-test-SENTINEL"
MODULE = "namespace FormalVariants.Gsai01.V001\ndef cert (x u : Int) : Bool := true\nend FormalVariants.Gsai01.V001\n"


def reply(text: str, stop: str = "end_turn", tokens: tuple[int, int] = (20000, 3000)) -> dict:
    return {"model": "claude-fable-5-1", "stop_reason": stop, "content": [{"type": "text", "text": text}],
            "usage": {"input_tokens": tokens[0], "output_tokens": tokens[1]}}


def good(text: str = MODULE) -> dict:
    return reply(f"Here is the module.\n{generate.LEAN_OPEN}\n{text}{generate.LEAN_CLOSE}\n")


def refused(stage: str, feedback: str = "error: something specific") -> "pipeline.Result":
    return pipeline.Result(case="gsai01", tier="E", variant_id="V001").fail(stage, stage, [feedback])


def accepted_result() -> "pipeline.Result":
    r = passed_result("E")
    r.variant_id, r.accepted = "V001", True
    return r


class Harness:
    """A temp HOME with a .env, a temp log and transcript folder, and scripted API replies and
    pipeline verdicts."""

    def __init__(self, test: unittest.TestCase, replies: list, verdicts: list) -> None:
        self.tmp = pathlib.Path(test.enterContext(tempfile.TemporaryDirectory()))
        (self.tmp / ".env").write_text(f"# local\nexport ANTHROPIC_API_KEY=\"{SENTINEL_KEY}\"\n", encoding="utf-8")
        self.log = self.tmp / "attempts.jsonl"
        self.transcripts = self.tmp / "transcripts"
        # an empty copy of the case: the loop's tests do not depend on what the real tree has accepted
        self.case = temp_case(self.tmp / "case")
        test.enterContext(mock.patch.dict(common.CASES, {"gsai01": self.case}))
        test.enterContext(mock.patch.dict(os.environ, {"HOME": str(self.tmp)}))
        test.enterContext(mock.patch.object(common, "ATTEMPTS", self.log))
        test.enterContext(mock.patch.object(common, "RENDER_ATTEMPTS", self.tmp / "render_attempts.jsonl"))
        test.enterContext(mock.patch.object(generate, "after_run", lambda c: None))
        self.replies, self.verdicts = list(replies), list(verdicts)
        self.calls: list[dict] = []
        self.evaluated: list[dict] = []
        self.out = io.StringIO()

    def call_api(self, key, model, system, messages, max_output_tokens):
        self.calls.append({"key": key, "model": model, "system": system, "messages": json.loads(json.dumps(messages)),
                           "max_output_tokens": max_output_tokens})
        item = self.replies.pop(0)
        if isinstance(item, Exception):
            raise item
        return item

    def evaluate(self, c, tier, text, *, accept, provenance):
        self.evaluated.append({"tier": tier, "text": text, "accept": accept, "provenance": dict(provenance)})
        item = self.verdicts.pop(0)
        if isinstance(item, Exception):
            raise item
        return item

    def run(self, **over) -> int:
        args = argparse.Namespace(case="gsai01", tier="E", attempts=1, model="claude-fable-5-1", rounds=3,
                                  max_output_tokens=16000, token_budget=400000, prompt=None, transcripts=self.transcripts,
                                  keep_going=False)
        vars(args).update(over)
        with contextlib.redirect_stdout(self.out), contextlib.redirect_stderr(self.out):
            return generate.cmd_run(args, call_api=self.call_api, evaluate=self.evaluate)

    def lines(self) -> list[dict]:
        return common.read_jsonl(self.log)

    def everything_written(self) -> str:
        texts = [self.out.getvalue(), self.log.read_text(encoding="utf-8") if self.log.is_file() else ""]
        texts += [p.read_text(encoding="utf-8") for p in sorted(self.transcripts.glob("*"))] if self.transcripts.is_dir() else []
        return "\n".join(texts)


class GenerateTests(unittest.TestCase):
    def test_reply_with_no_lean_block_is_unparseable_and_gets_repair_rounds(self) -> None:
        h = Harness(self, [reply("I cannot find a variant.")] * 4, [])
        self.assertEqual(h.run(), 0)
        (line,) = h.lines()
        self.assertEqual((line["outcome"], line["rejection_reason"], line["rounds_used"]), ("rejected", "unparseable_reply", 3))
        self.assertEqual([r["stage"] for r in line["rounds"]], ["reply"] * 4)
        self.assertEqual(len(h.calls), 4)
        self.assertEqual(h.evaluated, [])  # nothing reached the pipeline
        self.assertIn("exactly one block", h.calls[1]["messages"][-1]["content"])
        self.assertIn("`reply`", h.calls[1]["messages"][-1]["content"])

    def test_reply_with_two_lean_blocks_is_unparseable(self) -> None:
        two = f"{generate.LEAN_OPEN}\n{MODULE}{generate.LEAN_CLOSE}\nor\n{generate.LEAN_OPEN}\n{MODULE}{generate.LEAN_CLOSE}\n"
        h = Harness(self, [reply(two), good()], [accepted_result()])
        h.run()
        (line,) = h.lines()
        self.assertEqual(line["rounds"][0]["reason"], "unparseable_reply")
        self.assertIn("2 `<<<LEAN>>>`", line["rounds"][0]["errors"][0])
        self.assertEqual((line["outcome"], line["rounds_used"]), ("accepted", 1))

    def test_cut_off_or_refused_reply_is_logged_and_ends_the_attempt(self) -> None:
        for stop in ("max_tokens", "refusal"):
            with self.subTest(stop=stop):
                h = Harness(self, [reply(f"{generate.LEAN_OPEN}\nnamespace X\ntheorem t : True := by", stop=stop), good()], [])
                h.run()
                (line,) = h.lines()
                self.assertEqual(len(h.calls), 1)  # no repair round after a cut
                self.assertEqual((line["outcome"], line["rejection_reason"]), ("rejected", "unparseable_reply"))
                self.assertEqual(line["rounds"][0]["stop_reason"], stop)
                self.assertEqual((line["input_tokens"], line["output_tokens"]), (20000, 3000))
        # a complete module in a reply that was cut after it is judged, and a refusal ends the attempt
        h = Harness(self, [dict(good(), stop_reason="max_tokens"), good()], [refused("build")])
        h.run()
        (line,) = h.lines()
        self.assertEqual((len(h.calls), line["rejection_reason"], line["rounds"][0]["stop_reason"]), (1, "build", "max_tokens"))

    def test_failure_triggers_a_repair_message_that_carries_the_stage(self) -> None:
        h = Harness(self, [good(), good()], [refused("harness", "the stored statements are not the contract's"), accepted_result()])
        self.assertEqual(h.run(), 0)
        (line,) = h.lines()
        repair = h.calls[1]["messages"]
        self.assertEqual([m["role"] for m in repair], ["user", "assistant", "user"])
        self.assertIn("refused at the stage `harness`", repair[-1]["content"])
        self.assertIn("the stored statements are not the contract's", repair[-1]["content"])
        self.assertIn("FormalVariants.Gsai01.V001", repair[-1]["content"])
        self.assertEqual(repair[1]["content"], good()["content"])  # the assistant turn is sent back as it came
        self.assertEqual((line["outcome"], line["variant_id"], line["rounds_used"], line["rejection_reason"]), ("accepted", "V001", 1, None))
        self.assertEqual([r["stage"] for r in line["rounds"]], ["harness", None])
        self.assertEqual([e["provenance"]["rounds"] for e in h.evaluated], [0, 1])
        self.assertTrue(all(e["accept"] and e["text"] == MODULE for e in h.evaluated))
        self.assertEqual(h.evaluated[0]["provenance"]["assist"], "none")

    def test_feedback_not_errors_goes_back_to_the_model(self) -> None:
        verdict = pipeline.Result(case="gsai01", tier="E", variant_id="V001").fail(
            "duplicate_h2", "duplicate_h2", ["H2-Lean to the reference is 0.100000, not above the threshold 0.544304"],
            ["the certificate is too close in structure to the reference"])
        h = Harness(self, [good(), good()], [verdict, accepted_result()])
        h.run()
        sent = json.dumps(h.calls[1]["messages"])
        self.assertIn("too close in structure", sent)
        self.assertNotIn("0.544304", sent)
        self.assertNotIn("0.100000", sent)
        self.assertIn("0.544304", h.lines()[0]["rounds"][0]["errors"][0])  # the log keeps the measurement

    def test_the_fourth_failure_ends_the_attempt_as_rejected(self) -> None:
        h = Harness(self, [good()] * 5, [refused("build"), refused("build"), refused("axioms"), refused("harness"), accepted_result()])
        h.run()
        (line,) = h.lines()
        self.assertEqual(len(h.calls), 4)
        self.assertEqual((line["outcome"], line["rejection_reason"], line["rounds_used"], line["variant_id"]),
                         ("rejected", "harness", 3, None))
        self.assertEqual((line["input_tokens"], line["output_tokens"]), (80000, 12000))

    def test_the_cap_stops_the_run_before_the_next_call(self) -> None:
        # the run's budget: one attempt of 23,000 tokens passes a budget of 20,000, so no second attempt starts
        h = Harness(self, [good(), good(), good()], [accepted_result(), accepted_result()])
        self.assertEqual(h.run(attempts=3, token_budget=20000, keep_going=True), 3)
        self.assertEqual((len(h.calls), len(h.lines())), (1, 1))
        self.assertIn("raised only by the project's owner", h.out.getvalue())
        # inside an attempt: the first reply is refused, and the cap is reached before the repair call
        h = Harness(self, [good(), good()], [refused("build")])
        self.assertEqual(h.run(token_budget=20000), 3)
        (line,) = h.lines()
        self.assertEqual(len(h.calls), 1)
        self.assertEqual((line["outcome"], line["rejection_reason"], line["rounds_used"]), ("rejected", "token_cap", 0))
        self.assertEqual([r["reason"] for r in line["rounds"]], ["build", "token_cap"])
        # the ceiling counts the whole log of the case
        h = Harness(self, [good()], [accepted_result()])
        with mock.patch.object(generate, "TOKEN_CEILING", 50000):
            common.append_jsonl(h.log, {"case": "gsai-01", "tier": "P", "input_tokens": 49000, "output_tokens": 1000})
            self.assertEqual(h.run(), 3)
        self.assertEqual(len(h.calls), 0)
        # the case's own ceiling counts the case's lines only, and sits inside the whole log's
        h = Harness(self, [good(), good()], [accepted_result(), accepted_result()])
        h.case = dataclasses.replace(h.case, token_ceiling=30000)
        with mock.patch.dict(common.CASES, {"gsai01": h.case}):
            common.append_jsonl(h.log, {"case": "another-case", "tier": "P", "input_tokens": 900000, "output_tokens": 0})
            self.assertEqual(h.run(), 0)                     # another case's tokens do not count toward this case's ceiling
            self.assertEqual(len(h.calls), 1)
            self.assertEqual(h.run(), 0)                     # 23,000 of 30,000 used: one more attempt may start
            self.assertEqual(h.run(), 3)                     # 46,000: at or over the case's ceiling
            self.assertEqual(len(h.calls), 2)
            self.assertIn("the case's ceiling of 30000", h.out.getvalue())
        self.assertEqual(generate.cap_reached(10, 10, 5, 100, 50), None)
        self.assertIn("the attempt log holds", generate.cap_reached(4_000_000, 10, 5, 100, 50))
        self.assertIn("the case's ceiling of 100", generate.cap_reached(500, 100, 5, 100, 50))
        self.assertIn("budget", generate.cap_reached(10, 10, 50, 100, 50))
        self.assertEqual(CASE.token_ceiling, 4_000_000)      # gsai-01's own ceiling is the whole log's
        self.assertEqual((generate.TOKEN_CEILING, generate.RUN_TOKEN_BUDGET, generate.MAX_OUTPUT_TOKENS, generate.ROUNDS),
                         (4_000_000, 400_000, 16000, 3))
        self.assertEqual(generate.DEFAULT_MODEL, "claude-fable-5-1")

    def test_the_key_appears_nowhere(self) -> None:
        h = Harness(self, [good(), reply("nothing"), llm.LlmError("the API returned HTTP 529 (overloaded_error: Overloaded)")],
                    [refused("build")])
        self.assertEqual(h.run(attempts=2, keep_going=True), 3)
        self.assertTrue(all(c["key"] == SENTINEL_KEY for c in h.calls))  # the stub got the key; nothing else did
        self.assertEqual(len(h.lines()), 1)
        written = h.everything_written()
        self.assertNotIn("SENTINEL", written)
        self.assertIn("gsai01-E-0001", written)
        # a response that echoed the key would not be written, and the error does not show it
        h = Harness(self, [good(MODULE + f"-- {SENTINEL_KEY}\n")], [accepted_result()])
        with self.assertRaisesRegex(generate.GenerateError, "would hold the API key") as caught:
            h.run()
        self.assertNotIn("SENTINEL", str(caught.exception))
        self.assertNotIn("SENTINEL", h.everything_written())
        self.assertEqual(h.evaluated, [])

    def test_transcript_sha256_is_the_files_and_the_transcript_stays_outside_the_repository(self) -> None:
        h = Harness(self, [good(), good()], [refused("build"), accepted_result()])
        h.run()
        (line,) = h.lines()
        path = h.transcripts / "gsai01-E-0001.json"
        self.assertEqual(line["transcript_sha256"], common.sha256_file(path))
        self.assertEqual(h.evaluated[-1]["provenance"]["transcript_sha256"], line["transcript_sha256"])
        transcript = json.loads(path.read_text(encoding="utf-8"))
        self.assertEqual(transcript["schema"], "formal-variants-transcript/1")
        self.assertEqual([m["role"] for m in transcript["messages"]], ["user", "assistant", "user", "assistant"])
        self.assertEqual(len(transcript["responses"]), 2)
        self.assertIn("FormalCore/Shield.lean", transcript["messages"][0]["content"])
        with self.assertRaisesRegex(generate.GenerateError, "not kept in the repository"):
            generate.transcripts_dir(ROOT / "tools" / "variants" / "transcripts")
        with self.assertRaisesRegex(generate.GenerateError, "not kept in the repository"):
            generate.transcripts_dir(ROOT)
        with mock.patch.dict(os.environ, {"HOME": "/home/someone"}):
            # transcripts_dir resolves its answer, and on macOS /home is a symlink, so the expected path is resolved too
            self.assertEqual(generate.transcripts_dir(None), pathlib.Path("/home/someone/formal-variants-transcripts").resolve())

    def test_log_line_has_the_schemas_keys_and_no_prompt_or_reply_text(self) -> None:
        h = Harness(self, [good(), good()], [refused("build", "error: unsolved goals"), accepted_result()])
        h.run()
        raw = h.log.read_text(encoding="utf-8")
        (line,) = h.lines()
        # written with sorted keys: the schema's, and the reply cap an API attempt was made under
        self.assertEqual(tuple(line), tuple(sorted((*generate.ATTEMPT_KEYS, "max_output_tokens"))))
        self.assertEqual(common.OPTIONAL_ATTEMPT_KEYS, ("max_output_tokens",))
        self.assertEqual(line["max_output_tokens"], 16000)
        self.assertEqual(set(generate.ATTEMPT_KEYS) - {"schema", "note"}, {
            "attempt_id", "case", "tier", "source", "started", "ended", "seconds", "model", "prompt_id", "prompt_sha256", "shown",
            "calibration_sha256", "grid_sha256", "rounds", "rounds_used", "input_tokens", "output_tokens", "outcome",
            "rejection_reason", "variant_id", "assist", "human_assisted", "transcript_sha256"})
        for r in line["rounds"]:
            self.assertEqual(set(r), set(generate.ROUND_KEYS))
        self.assertEqual((line["schema"], line["attempt_id"], line["case"], line["tier"], line["source"]),
                         ("formal-variants-attempt/1", "gsai01-E-0001", "gsai-01", "E", "api"))
        self.assertEqual((line["model"], line["prompt_id"], line["assist"], line["human_assisted"], line["note"]),
                         ("claude-fable-5-1", "tier_e", "none", False, None))
        self.assertEqual({k: line[k] for k in ("calibration_sha256", "grid_sha256")}, metrics.fixed_hashes(CASE))
        self.assertEqual(line["rounds"][0]["reply_sha256"], common.sha256_text(generate.llm.reply_text(good())))
        self.assertEqual(line["prompt_sha256"], generate.build_prompt(h.case, "E", "tier_e", "V001")["sha256"])
        self.assertEqual([p["part"] for p in line["shown"]],
                         ["system_prompt", "template", "shield_core", "legacy_module", "reference_module", "harness_block"])
        for p in line["shown"][:5]:
            self.assertEqual(p["sha256"], common.sha256_file(ROOT / p["path"]), p["part"])
        self.assertNotIn("def cert (x u : Int)", raw)        # no reply text
        self.assertNotIn("What to write", raw)                # no prompt text
        self.assertNotIn("certificateValid", raw)

    def test_api_error_is_logged_and_stops_the_run(self) -> None:
        h = Harness(self, [llm.LlmError("the API returned HTTP 401 (authentication_error: invalid x-api-key)"), good()], [])
        self.assertEqual(h.run(attempts=3), 3)
        (line,) = h.lines()
        self.assertEqual((line["outcome"], line["rejection_reason"], line["rounds_used"]), ("rejected", "api_error", 0))
        self.assertEqual((line["input_tokens"], line["output_tokens"], line["transcript_sha256"]), (None, None, None))
        self.assertIn("HTTP 401", line["rounds"][0]["errors"][0])
        self.assertFalse(h.transcripts.exists())
        self.assertEqual(len(h.calls), 1)

    def test_pipeline_error_is_logged_and_stops_the_run(self) -> None:
        h = Harness(self, [good(), good()], [pipeline.PipelineError("emit.py --check fails")])
        self.assertEqual(h.run(attempts=2), 3)
        (line,) = h.lines()
        self.assertEqual((line["rejection_reason"], line["rounds"][0]["stage"]), ("pipeline_error", "pipeline"))
        self.assertEqual(len(h.calls), 1)

    def test_attempt_ids_count_per_tier_and_runs_end_at_the_first_acceptance(self) -> None:
        h = Harness(self, [good()] * 6, [refused("build")] * 4 + [accepted_result(), accepted_result()])
        self.assertEqual(h.run(attempts=3, rounds=0), 0)   # three attempts, no repair round: 3 lines
        self.assertEqual([l["attempt_id"] for l in h.lines()], ["gsai01-E-0001", "gsai01-E-0002", "gsai01-E-0003"])
        self.assertEqual(h.run(attempts=3, rounds=0, tier="P"), 0)
        ids = [l["attempt_id"] for l in h.lines()]
        self.assertEqual(ids[3:], ["gsai01-P-0001", "gsai01-P-0002"])  # the second was accepted: the run ended there
        self.assertEqual(h.lines()[-1]["prompt_id"], "tier_p")
        with self.assertRaisesRegex(generate.GenerateError, "not one of gsai-01 Tier E's"):
            h.run(prompt="tier_p_seeded")

    def test_record_logs_a_module_written_outside_the_api(self) -> None:
        h = Harness(self, [], [])
        src = h.tmp / "mine.lean"
        src.write_text(MODULE.replace("V001", "V000"), encoding="utf-8")
        seen = {}

        def evaluate(c, tier, text, *, accept, provenance):
            seen.update(text=text, provenance=provenance, accept=accept)
            return accepted_result()

        args = argparse.Namespace(case="gsai01", tier="E", file=src, assist="session", note="written by the build session after E-0003")
        with contextlib.redirect_stdout(h.out):
            self.assertEqual(generate.cmd_record(args, evaluate=evaluate), 0)
        (line,) = h.lines()
        self.assertEqual(seen["text"], MODULE)  # the reserved id was replaced by the next free one
        self.assertEqual(seen["provenance"], {"attempt_id": "gsai01-E-0001", "model": None, "prompt_id": None, "rounds": 0,
                                              "assist": "session", "transcript_sha256": None})
        self.assertEqual((line["source"], line["assist"], line["human_assisted"], line["outcome"], line["variant_id"]),
                         ("record", "session", False, "accepted", "V001"))
        self.assertEqual((line["model"], line["prompt_id"], line["prompt_sha256"], line["shown"], line["transcript_sha256"]),
                         (None, None, None, [], None))
        self.assertEqual((line["input_tokens"], line["output_tokens"], line["note"]), (None, None, "written by the build session after E-0003"))
        self.assertEqual(line["rounds"][0]["reply_sha256"], common.sha256_text(MODULE))
        args.assist, args.note = "human", " "
        with self.assertRaisesRegex(generate.GenerateError, "--note"):
            generate.cmd_record(args, evaluate=evaluate)


class PromptTests(unittest.TestCase):
    def setUp(self) -> None:
        # an empty copy of the case: with accepted variants the real prompt lists their definitions,
        # which takes LeanLint's parser; test_accepted_variants_are_listed_by_definition_only stubs that
        self.case = temp_case(pathlib.Path(self.enterContext(tempfile.TemporaryDirectory())))

    def test_extract_module(self) -> None:
        o, c = generate.LEAN_OPEN, generate.LEAN_CLOSE
        self.assertEqual(generate.extract_module(f"x\n{o}\nA\nB\n{c}\ny"), ("A\nB\n", None))
        self.assertEqual(generate.extract_module(f"{o}\n```lean\nA\n```\n{c}"), ("A\n", None))  # one fence inside is dropped
        for bad in ("no markers", f"{o}\nA", f"A\n{c}", f"{c}\nA\n{o}", f"{o}\n{c}", f"{o}\nA\n{c}\n{o}\nB\n{c}", f"{o}{o}\nA\n{c}"):
            with self.subTest(bad=bad):
                module, problem = generate.extract_module(bad)
                self.assertIsNone(module)
                self.assertTrue(problem)

    def test_prompt_shows_the_three_files_verbatim_in_order(self) -> None:
        for tier, prompt_id in (("E", "tier_e"), ("P", "tier_p"), ("P", "tier_p_seeded")):
            with self.subTest(prompt_id=prompt_id):
                prompt = generate.build_prompt(self.case, tier, prompt_id, "V004")
                user = prompt["user"]
                places = []
                for _placeholder, _name, rel in CASE.prompt_context:
                    text = (ROOT / rel).read_text(encoding="utf-8")
                    self.assertEqual(user.count(text), 1, rel)
                    places.append(user.index(text))
                self.assertEqual(places, sorted(places))
                self.assertEqual([rel for _p, _n, rel in CASE.prompt_context],
                                 ["FormalCore/Shield.lean", "legacy/formal-safeguarded-ai/FormalSafeguardedAI/SimplexShield.lean",
                                  "FormalInstances/Gsai01.lean"])
                self.assertGreater(user.index("What to write"), places[-1])
                self.assertGreater(user.index("-- V004, Tier " + tier), user.index("What to write"))
                self.assertGreater(user.index("What makes it a variant"), user.index("-- V004, Tier " + tier))
                self.assertGreater(user.index("(none yet)"), user.index("What makes it a variant"))
                self.assertNotIn("@@", user)
                self.assertIn("namespace FormalVariants.Gsai01.V004", user)
                self.assertIn(emit.block(CASE, emit.template_sections(CASE.template.read_text(encoding="utf-8")), "V004", tier).lstrip("\n"), user)
                self.assertEqual(prompt["sha256"], common.sha256_text(prompt["system"] + "\n" + user))
                self.assertIn(generate.LEAN_OPEN, prompt["system"])

    def test_no_prompt_holds_the_grid_the_calibration_the_threshold_or_a_fixture(self) -> None:
        cal = json.loads(CASE.calibration.read_text(encoding="utf-8"))
        secrets = [f"{cal['threshold']:.6f}", str(cal["threshold"]), "2745", "2,745", "1851", "Calibration", "H1Export",
                   "calibration", "threshold", "c02", "grid", "Jaccard", "tree edit", "0.68", "control_e", "control_p", "neg_",
                   "fixtures", "V000"]
        fixture_certs = ["decide (110 ≤ x + 2 * u)", "if x < 120 then decide (5 ≤ u ∧ u ≤ 20)", "slowWorld", "x = 100, ..., 160"]
        for tier, prompt_id in (("E", "tier_e"), ("P", "tier_p"), ("P", "tier_p_seeded")):
            prompt = generate.build_prompt(self.case, tier, prompt_id, "V001")
            authored = prompt["system"] + (generate.PROMPTS / f"{prompt_id}.txt").read_text(encoding="utf-8")
            for secret in secrets:
                with self.subTest(prompt_id=prompt_id, secret=secret):
                    self.assertNotIn(secret, authored)
            for text in fixture_certs:
                with self.subTest(prompt_id=prompt_id, text=text):
                    self.assertNotIn(text, prompt["system"] + prompt["user"])
        self.assertEqual(len(generate.NOT_SHOWN), 4)

    def test_seeded_prompt_is_the_unseeded_one_plus_the_designs_four_ideas(self) -> None:
        plain = (generate.PROMPTS / "tier_p.txt").read_text(encoding="utf-8")
        seeded = (generate.PROMPTS / "tier_p_seeded.txt").read_text(encoding="utf-8")
        extra = [line for line in seeded.split("\n") if line not in plain.split("\n")]
        self.assertEqual(len(extra), 1)
        for idea in ("a different decay rate", "a tighter upper bound on `u`", "two steps of worst-case disturbance",
                     "stricter near the boundary"):
            self.assertIn(idea, extra[0])
            self.assertNotIn(idea, plain)
        self.assertEqual(seeded.replace(extra[0] + "\n\n", ""), plain)
        self.assertEqual(generate.PROMPT_IDS, {"E": ("tier_e",), "P": ("tier_p", "tier_p_seeded")})

    def test_accepted_variants_are_listed_by_definition_only(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            c = temp_case(pathlib.Path(tmp))
            add_variant(c, "V001", "E")
            add_variant(c, "V002", "P")
            add_variant(c, "V003", "E")
            asked = []

            def definitions_of(case, vid):
                asked.append(vid)
                return f"def cert (x u : Int) : Bool := decide (x + u = {int(vid[1:])})\n"

            prompt = generate.build_prompt(c, "E", "tier_e", "V004", definitions_of)
            self.assertEqual(asked, ["V001", "V003"])  # the tier's own accepted variants, in order
            self.assertIn("-- V001\ndef cert (x u : Int) : Bool := decide (x + u = 1)\n\n-- V003\ndef cert", prompt["user"])
            self.assertNotIn("(none yet)", prompt["user"])
            self.assertEqual([p["part"] for p in prompt["shown"]][-2:], ["accepted:V001", "accepted:V003"])
            self.assertEqual(prompt["shown"][-1]["sha256"], common.sha256_text("def cert (x u : Int) : Bool := decide (x + u = 3)\n"))

    def test_template_placeholders_must_be_exactly_the_known_ones(self) -> None:
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(generate, "PROMPTS", pathlib.Path(tmp)):
            real = common.VARIANTS / "prompts"
            (pathlib.Path(tmp) / "system.txt").write_text((real / "system.txt").read_text(encoding="utf-8"), encoding="utf-8")
            text = (real / "tier_e.txt").read_text(encoding="utf-8")
            for bad in (text.replace("@@ACCEPTED@@", ""), text + "@@SHIELD@@\n", text + "@@UNKNOWN@@\n"):
                (pathlib.Path(tmp) / "tier_e.txt").write_text(bad, encoding="utf-8")
                with self.assertRaisesRegex(generate.GenerateError, "placeholders"):
                    generate.build_prompt(self.case, "E", "tier_e", "V001")

    def test_api_key_parsing_and_errors_never_show_the_value(self) -> None:
        with tempfile.TemporaryDirectory() as tmp, mock.patch.dict(os.environ, {"HOME": tmp}):
            env = pathlib.Path(tmp) / ".env"
            with self.assertRaisesRegex(llm.LlmError, "is missing"):
                llm.api_key()
            for text, want in (("ANTHROPIC_API_KEY=abc\n", "abc"), ("export ANTHROPIC_API_KEY = 'q r'\n", "q r"),
                               ("OTHER=1\n  ANTHROPIC_API_KEY=\"xyz\"  \n", "xyz")):
                env.write_text(text, encoding="utf-8")
                self.assertEqual(llm.api_key(), want)
            env.write_text("OTHER=1\nANTHROPIC_API_KEY=\n", encoding="utf-8")
            with self.assertRaisesRegex(llm.LlmError, "no ANTHROPIC_API_KEY line"):
                llm.api_key()
        self.assertEqual(llm.reply_text({"content": [{"type": "thinking", "thinking": "hm"}, {"type": "text", "text": "a"},
                                                      {"type": "text", "text": "b"}]}), "ab")
        self.assertEqual(llm.reply_text({}), "")
        self.assertEqual((llm.API_URL, llm.API_VERSION), ("https://api.anthropic.com/v1/messages", "2023-06-01"))


# ---------------------------------------------------------------------------------------------
# metrics.json on a hand-made log, receipts and exports. No Lean.

M_THRESHOLD = 0.3
M_TREES = {  # name -> tree as JSON; the reference has 4 nodes
    "reference": ["app", ["const:f"], ["lit:1"], ["lit:2"]],
    "V001": ["ite", ["const:a"], ["lit:1"], ["lit:2"], ["lit:3"], ["lit:4"]],            # Tier E
    "V002": ["and", ["const:b"], ["const:c"]],                                             # Tier P
    "V003": ["or", ["const:d"], ["const:e"], ["const:g"], ["const:h"], ["const:i"], ["const:j"]],  # Tier P
    "V004": ["match", ["const:k"], ["lam", ["const:Int"], ["bvar:0"]]],                    # Tier E
}
M_TIERS = {"V001": "E", "V002": "P", "V003": "P", "V004": "E"}
M_PASS = {"reference": "0011100111", "V001": "0011100111", "V004": "0011100111", "V002": "0001100111", "V003": "0000100011"}
M_GRID = {"case": "gsai-01", "world": "standardWorld", "x": [100, 101], "u": [-2, 2], "points": 10, "order": "states outer, proposals inner"}


def m_terms_text(case, axioms: dict | None = None) -> str:
    out = []

    def item(name: str, tier: str, tree: list, obligations: tuple = ()) -> None:
        out.append(f"VARIANT {name} {tier}")
        out.extend(line.replace("{V}", name) for line in obligations if line.startswith("TYPE"))
        out.extend(line.replace("{V}", name) for line in obligations if line.startswith("VALUE"))
        out.append("AXIOMS " + ",".join((axioms or {}).get(name, ["Quot.sound", "propext"] if tier != "R" else [])) or "AXIOMS -")
        if out[-1] == "AXIOMS ":
            out[-1] = "AXIOMS -"
        out.append(f"NODES {measures.tree_size(measures.tree_from_json(tree))}")
        out.append("TREE " + json.dumps(tree, separators=(",", ":")))
        out.append("END")

    item(case.reference_cert, "R", M_TREES["reference"])
    # the two hand-made calibration rewrites: the reference again, and one whose head is `&&` with
    # the operands the other way round
    item(f"{case.calibration_module}.c01", "R", M_TREES["reference"])
    item(f"{case.calibration_module}.c02", "R", ["app", ["const:Bool.and"], ["lit:2"], ["lit:1"]])
    for vid, tier in M_TIERS.items():
        item(case.module(vid), tier, M_TREES[vid], case.obligations[tier])
    return "\n".join(out) + "\n"


def m_log_line(case, attempt_id: str, tier: str, hashes: dict, *, outcome: str = "rejected", reason: str | None = "build",
               variant_id: str | None = None, source: str = "api", assist: str = "none", rounds_used: int = 0,
               seconds: float = 100.0, tokens: tuple | None = (20000, 3000), reply: bool = True) -> dict:
    rounds = [{"reply_sha256": "e" * 64 if reply else None, "stage": None if outcome == "accepted" else "build",
               "reason": None if outcome == "accepted" else reason, "errors": [], "input_tokens": tokens and tokens[0],
               "output_tokens": tokens and tokens[1], "stop_reason": "end_turn", "seconds": seconds}] * (rounds_used + 1)
    line = {
        "schema": common.ATTEMPT_SCHEMA, "attempt_id": attempt_id, "case": case.case_id, "tier": tier, "source": source,
        "started": "2026-11-10T00:00:00Z", "ended": "2026-11-10T00:01:40Z", "seconds": seconds,
        "model": "claude-fable-5-1" if source == "api" else None, "prompt_id": ("tier_e" if tier == "E" else "tier_p") if source == "api" else None,
        "prompt_sha256": "f" * 64 if source == "api" else None,
        "shown": [{"part": "template", "path": "tools/variants/prompts/tier_e.txt", "sha256": "9" * 64}] if source == "api" else [],
        **hashes, "rounds": rounds, "rounds_used": rounds_used,
        "input_tokens": tokens and tokens[0] * (rounds_used + 1), "output_tokens": tokens and tokens[1] * (rounds_used + 1),
        "outcome": outcome, "rejection_reason": None if outcome == "accepted" else reason, "variant_id": variant_id,
        "assist": assist, "human_assisted": assist == "human", "transcript_sha256": "7" * 64 if source == "api" else None,
        "note": None if source == "api" else "written by the session",
    }
    assert set(line) == set(common.ATTEMPT_KEYS)
    return line


def m_bundle():
    """A consistent hand-made case: two Tier E and two Tier P variants, seven attempts."""
    case = CASE
    calibration = {"case": case.case_id, "rule": "r", "algorithm": "a", "normalization": "n", "reference_nodes": 4,
                   "rewrites": [{"id": "c01", "description": "d", "nodes": 4, "distance": 0.0},
                                {"id": "c02", "description": "d", "nodes": 4, "distance": M_THRESHOLD}],
                   "threshold": M_THRESHOLD}
    hashes = {"calibration_sha256": common.sha256_text(metrics.dump_json(calibration)), "grid_sha256": "1" * 64}
    terms = metrics.parse_terms(m_terms_text(case))
    h1 = metrics.parse_h1(h1_text(*[(i, "R" if i == "reference" else M_TIERS[i], M_PASS[i])
                                    for i in ("reference", "V001", "V004", "V002", "V003")], grid=M_GRID), case)
    log = [
        m_log_line(case, "gsai01-E-0001", "E", hashes, outcome="accepted", variant_id="V001", seconds=100.0),
        m_log_line(case, "gsai01-E-0002", "E", hashes, reason="build", rounds_used=3, seconds=400.0),
        m_log_line(case, "gsai01-P-0001", "P", hashes, outcome="accepted", variant_id="V002", rounds_used=2, seconds=300.0),
        m_log_line(case, "gsai01-P-0002", "P", hashes, reason="duplicate_h2", seconds=50.0),
        m_log_line(case, "gsai01-P-0003", "P", hashes, outcome="accepted", variant_id="V003", source="record", assist="session",
                   seconds=7.0, tokens=None),
        m_log_line(case, "gsai01-E-0003", "E", hashes, outcome="accepted", variant_id="V004", rounds_used=1, seconds=200.0),
        m_log_line(case, "gsai01-P-0004", "P", hashes, reason="api_error", tokens=None, reply=False, seconds=1.0),
    ]
    inp = metrics.Inputs(terms=terms, h1=h1, log=log, receipts={v: {"tier": t} for v, t in M_TIERS.items()},
                         sources={v: common.sha256_text(v) for v in M_TIERS}, calibration=calibration, hashes=hashes)
    d = metrics.distances(case, inp)
    by_variant = {e["variant_id"]: e for e in log if e["variant_id"]}
    for vid, tier in M_TIERS.items():
        t, e, record = d[tier], by_variant[vid], terms[case.module(vid)]
        inp.receipts[vid] = {
            "schema": "formal-variants-receipt/1", "variant_id": vid, "case": case.case_id, "tier": tier, "module": case.module(vid),
            "source_sha256": inp.sources[vid],
            "theorems": [f"{case.module(vid)}.{'cert_eq' if tier == 'E' else 'certified'}"],
            "obligation_type_sha256": common.sha256_text("\n".join(pipeline.obligation_lines(record, case, vid))),
            "axioms": sorted(record["axioms"]), "cert_tree_nodes": record["nodes"],
            "cert_tree_sha256": common.sha256_text(record["tree_json"]),
            "h2_lean": {"vs_reference": t["h2_ref"][vid], "min_vs_earlier": metrics.min_vs_earlier(t["h2_pair"], t["ids"], vid),
                        "threshold": M_THRESHOLD},
            "h1": None if tier == "E" else {"vs_reference": t["h1_ref"][vid],
                                            "min_vs_earlier": metrics.min_vs_earlier(t["h1_pair"], t["ids"], vid)},
            "attempt_id": e["attempt_id"], "model": e["model"], "prompt_id": e["prompt_id"], "rounds": e["rounds_used"],
            "assist": e["assist"], "human_assisted": False, "transcript_sha256": e["transcript_sha256"],
            "calibration_sha256": hashes["calibration_sha256"], "accepted_at": "2026-11-10T00:01:40Z", "monitor": None,
            "rendering_provenance": None,
        }
    return case, inp


class MetricsTests(unittest.TestCase):
    def test_the_hand_made_case_is_consistent(self) -> None:
        case, inp = m_bundle()
        self.assertEqual(metrics.check_problems(case, inp), [])

    def test_counts(self) -> None:
        case, inp = m_bundle()
        m = metrics.case_metrics(case, inp)
        e, p = m["attempts"]["tier_e"], m["attempts"]["tier_p"]
        self.assertEqual((e["attempted"], e["accepted"], p["attempted"], p["accepted"]), (3, 2, 4, 2))
        self.assertEqual(e["accepted_by_assist"], {"none": 2, "session": 0, "human": 0})
        self.assertEqual(p["accepted_by_assist"], {"none": 1, "session": 1, "human": 0})
        self.assertEqual(e["accepted_by_round"], {"0": 1, "1": 1, "2": 0, "3": 0})
        self.assertEqual(p["accepted_by_round"], {"0": 0, "1": 0, "2": 1, "3": 0})  # the session's module is no reply
        self.assertEqual({r: n for r, n in e["rejection_reasons"].items() if n}, {"build": 1})
        self.assertEqual({r: n for r, n in p["rejection_reasons"].items() if n}, {"duplicate_h2": 1, "api_error": 1})
        self.assertEqual(set(e["rejection_reasons"]), set(common.reasons_of(case)))
        self.assertNotIn("pass_floor", e["rejection_reasons"])     # no such stage for gsai-01, so no such count
        self.assertEqual((e["api_attempts_with_a_reply"], p["api_attempts_with_a_reply"]), (3, 2))
        self.assertEqual((e["rejected_at_output_cap"], p["rejected_at_output_cap"]), (0, 0))
        g = m["generation"]
        self.assertEqual(g["models"], ["claude-fable-5-1"])
        self.assertEqual(g["tokens"], {"input": 20000 * (1 + 4 + 3 + 1 + 2), "output": 3000 * (1 + 4 + 3 + 1 + 2), "cap": 4_000_000})
        self.assertEqual(g["not_shown"], list(common.NOT_SHOWN))
        self.assertEqual([(s["prompt_id"], s["part"]) for s in g["shown"]], [("tier_e", "template"), ("tier_p", "template")])
        self.assertEqual(m["axioms"]["union"], ["Quot.sound", "propext"])
        self.assertEqual(m["reference"], {"name": case.reference_cert, "nodes": 4, "pass_set_size": 6})
        self.assertEqual(m["pass_set_size"], {"reference": 6, "V001": 6, "V004": 6, "V002": 5, "V003": 3})
        self.assertEqual([v["variant_id"] for v in m["variants"]], ["V001", "V002", "V003", "V004"])

    def test_replies_cut_off_at_the_output_cap_are_counted_from_stop_reason(self) -> None:
        """A rejected attempt whose last reply has stop_reason max_tokens is counted apart, whatever
        its rejection_reason: `unparseable_reply` when the module was not complete, or the stage's
        reason when a complete module was judged and refused. The log line is not relabelled."""
        case, inp = m_bundle()

        def cut(line: dict, reason: str) -> None:
            line["rejection_reason"] = reason
            line["rounds"] = [dict(r) for r in line["rounds"]]
            line["rounds"][-1].update(stop_reason="max_tokens", reason=reason, output_tokens=16000)

        cut(inp.log[1], "unparseable_reply")   # gsai01-E-0002: cut before its module was complete
        self.assertEqual(metrics.check_problems(case, inp), [])
        e = metrics.case_metrics(case, inp)["attempts"]["tier_e"]
        self.assertEqual((e["rejected_at_output_cap"], e["rejection_reasons"]["unparseable_reply"]), (1, 1))
        cut(inp.log[3], "build")               # gsai01-P-0002: a complete module in a cut reply, refused at build
        p = metrics.case_metrics(case, inp)["attempts"]["tier_p"]
        self.assertEqual((p["rejected_at_output_cap"], p["rejection_reasons"]["build"], p["rejection_reasons"]["unparseable_reply"]), (1, 1, 0))
        # an accepted attempt whose reply was cut after a complete module is not a rejection
        inp.log[0]["rounds"] = [dict(inp.log[0]["rounds"][0], stop_reason="max_tokens")]
        self.assertEqual(metrics.case_metrics(case, inp)["attempts"]["tier_e"]["rejected_at_output_cap"], 1)
        self.assertFalse(metrics.cut_off_at_output_cap({"rounds": [{"reply_sha256": None, "stop_reason": None}]}))   # no reply at all
        self.assertFalse(metrics.cut_off_at_output_cap({"rounds": [{"reply_sha256": "a", "stop_reason": "max_tokens"},
                                                                   {"reply_sha256": "b", "stop_reason": "end_turn"}]}))

    def test_distances_medians_and_minima(self) -> None:
        case, inp = m_bundle()
        m = metrics.case_metrics(case, inp)
        tree = {k: measures.tree_from_json(v) for k, v in M_TREES.items()}
        h2 = lambda a, b: measures.h2(tree[a], tree[b])  # noqa: E731
        e, p = m["h2_lean"]["tier_e"], m["h2_lean"]["tier_p"]
        self.assertEqual(e["median_pairwise"], h2("V001", "V004"))
        self.assertEqual(e["median_vs_reference"], round((h2("V001", "reference") + h2("V004", "reference")) / 2, 6))
        self.assertEqual(e["min_all"], min(h2("V001", "reference"), h2("V004", "reference"), h2("V001", "V004")))
        self.assertEqual(p["median_pairwise"], h2("V002", "V003"))
        self.assertEqual(p["min_all"], min(h2("V002", "reference"), h2("V003", "reference"), h2("V002", "V003")))
        self.assertEqual(m["h2_lean"]["calibration"], {"threshold": M_THRESHOLD, "count": 2, "sha256": inp.hashes["calibration_sha256"],
                                                      "rewrites": inp.calibration["rewrites"]})
        ref, v2, v3 = ({i for i, ch in enumerate(M_PASS[k]) if ch == "1"} for k in ("reference", "V002", "V003"))
        j = measures.jaccard_distance
        h1 = m["h1"]
        self.assertEqual(h1["tier_p"], {"median_pairwise": j(v2, v3), "median_vs_reference": round((j(v2, ref) + j(v3, ref)) / 2, 6),
                                        "min_all": min(j(v2, ref), j(v3, ref), j(v2, v3))})
        self.assertEqual(h1["tier_e"], {"max_vs_reference": 0.0})
        self.assertEqual((h1["grid"]["points"], h1["grid"]["sha256"]), (10, inp.hashes["grid_sha256"]))
        # H2-Lean with operand order ignored: its own keys, for the rewrites and the variants; it gates nothing
        hc = m["h2_lean_commutative"]
        self.assertIs(hc["gates_acceptance"], False)
        self.assertEqual(hc["calibration"], {"max": 0.25, "rewrites": [{"id": "c01", "distance": 0.0}, {"id": "c02", "distance": 0.25}]})
        self.assertEqual(measures.h2(measures.tree_from_json(["app", ["const:Bool.and"], ["lit:2"], ["lit:1"]]), tree["reference"]), 0.75)
        hcm = lambda a, b: measures.h2_commutative(tree[a], tree[b])  # noqa: E731
        self.assertEqual(hc["tier_p"], {"median_pairwise": hcm("V002", "V003"),
                                        "median_vs_reference": round((hcm("V002", "reference") + hcm("V003", "reference")) / 2, 6),
                                        "min_all": min(hcm("V002", "reference"), hcm("V003", "reference"), hcm("V002", "V003"))})
        self.assertEqual(m["variants"][2]["h2_lean_commutative"], {"vs_reference": hcm("V003", "reference"), "min_vs_earlier": hcm("V002", "V003")})
        self.assertIn("decides nothing", hc["definition"])
        v3_entry = m["variants"][2]
        self.assertEqual(v3_entry["h2_lean"], {"vs_reference": h2("V003", "reference"), "min_vs_earlier": h2("V002", "V003")})
        self.assertEqual(v3_entry["h1"], {"vs_reference": j(v3, ref), "min_vs_earlier": j(v2, v3)})
        self.assertEqual(m["variants"][0]["h2_lean"]["min_vs_earlier"], None)
        # timing: API attempts only; the median of the accepted, and all the tier's API seconds per accepted
        self.assertEqual(m["timing"]["median_accepted_attempt_seconds"], {"tier_e": 150.0, "tier_p": 300.0})
        self.assertEqual(m["timing"]["loop_seconds_per_accepted"], {"tier_e": 350.0, "tier_p": 351.0})

    def test_empty_case_has_nulls_not_zeros(self) -> None:
        case, inp = m_bundle()
        inp.receipts, inp.sources, inp.log = {}, {}, []
        inp.h1 = metrics.parse_h1(h1_text(("reference", "R", M_PASS["reference"]), grid=M_GRID), case)
        self.assertEqual(metrics.check_problems(case, inp), [])
        m = metrics.case_metrics(case, inp)
        self.assertEqual(m["h2_lean"]["tier_p"], {"median_pairwise": None, "median_vs_reference": None, "min_all": None})
        self.assertEqual(m["h1"]["tier_e"], {"max_vs_reference": None})
        self.assertEqual(m["timing"]["median_accepted_attempt_seconds"], {"tier_e": None, "tier_p": None})
        self.assertEqual((m["attempts"]["tier_e"]["attempted"], m["variants"], m["generation"]["models"]), (0, [], []))

    def test_provenance_covers_every_cited_key_and_claims_no_theorem(self) -> None:
        case, inp = m_bundle()
        obj = metrics.all_metrics({"gsai01": inp})
        self.assertEqual((obj["schema"], list(obj["cases"])), ("formal-variants-metrics/1", ["gsai-01"]))
        cited = [
            "attempts.tier_e.attempted", "attempts.tier_e.accepted", "attempts.tier_p.attempted", "attempts.tier_p.accepted",
            "attempts.tier_e.accepted_by_assist", "attempts.tier_p.accepted_by_round", "attempts.tier_e.rejection_reasons",
            "attempts.tier_e.rejected_at_output_cap", "attempts.tier_p.rejected_at_output_cap",
            "generation.models", "generation.tokens", "generation.shown", "generation.not_shown", "h2_lean.calibration",
            "h2_lean.tier_e", "h2_lean.tier_p", "h2_lean_commutative", "h1.grid", "h1.tier_p", "timing.median_accepted_attempt_seconds",
            "timing.loop_seconds_per_accepted", "axioms.union",
        ]
        for key in cited:
            entry = obj["provenance"][f"cases.gsai-01.{key}"]
            self.assertEqual(set(entry), {"kind", "produced_by", "command", "source"})
            self.assertIn(entry["kind"], ("lean_evaluation", "python_on_lean_dump", "log_count", "wall_clock"))
            self.assertNotEqual(entry["kind"], "kernel_theorem", key)  # no distance, count over the log or time
            node = obj["cases"]["gsai-01"]
            for part in key.split("."):
                node = node[part]  # every provenance key names something that is in the file
        # one key is a count of theorems in the built library: the monitor log certificates
        self.assertEqual([k for k, e in obj["provenance"].items() if e["kind"] == "kernel_theorem"], ["cases.gsai-01.monitors"])
        self.assertEqual(obj["cases"]["gsai-01"]["monitors"], {"tier_p_variants": 2, "with_log_certificate": 0, "theorem": "log_checks",
                                                               "runs_equal_to_the_reference": None})
        self.assertNotIn("kernel-checked", json.dumps(obj))
        self.assertEqual({e["kind"] for k, e in obj["provenance"].items() if ".h2_lean.tier" in k or ".h1.tier_p" in k},
                         {"python_on_lean_dump"})

    def problems(self, mutate) -> list[str]:
        case, inp = m_bundle()
        mutate(case, inp)
        return metrics.check_problems(case, inp)

    def assertProblem(self, mutate, fragment: str) -> None:
        found = self.problems(mutate)
        self.assertTrue(any(fragment in p for p in found), f"no problem holds {fragment!r}: {found}")

    def test_check_fails_on_a_variant_without_a_receipt_and_the_reverse(self) -> None:
        self.assertProblem(lambda c, i: i.receipts.pop("V003"), "do not match")
        self.assertProblem(lambda c, i: i.sources.pop("V003"), "do not match")
        self.assertProblem(lambda c, i: i.emit_problems.append("Registry.lean is stale"), "emit.py --check")

    def test_check_fails_on_a_receipt_that_differs_from_the_module_the_dump_or_the_log(self) -> None:
        def receipt(key, value):
            return lambda c, i: i.receipts["V002"].__setitem__(key, value)

        self.assertProblem(lambda c, i: i.sources.__setitem__("V002", "0" * 64), "source_sha256")
        self.assertProblem(receipt("cert_tree_sha256", "0" * 64), "cert_tree_sha256")
        self.assertProblem(receipt("cert_tree_nodes", 99), "cert_tree_nodes")
        self.assertProblem(receipt("obligation_type_sha256", "0" * 64), "obligation_type_sha256")
        self.assertProblem(receipt("axioms", ["propext"]), "are not the term dump's")
        self.assertProblem(receipt("calibration_sha256", "0" * 64), "calibration_sha256")
        self.assertProblem(receipt("h2_lean", {"vs_reference": 0.9, "min_vs_earlier": None, "threshold": M_THRESHOLD}), "is not the recomputed")
        self.assertProblem(receipt("h1", {"vs_reference": 0.9, "min_vs_earlier": None}), "is not the recomputed")
        self.assertProblem(receipt("model", "another-model"), "is not the log's")
        self.assertProblem(receipt("rounds", 0), "is not the log's")
        self.assertProblem(receipt("transcript_sha256", "0" * 64), "is not the log's")
        self.assertProblem(receipt("attempt_id", "gsai01-P-0009"), "no accepted attempt")
        self.assertProblem(receipt("note", "x"), "not a receipt")
        self.assertProblem(lambda c, i: i.receipts["V002"].pop("monitor"), "not a receipt")
        # a variant that states its obligation in another form
        def restate(c, i):
            i.terms[c.module("V001")]["types"][f"{c.module('V001')}.cert_eq"] = "(Eq.{1} Bool x y)"
        self.assertProblem(restate, "are not the contract's")

    def with_monitor(self, c, inp, vid: str = "V002", types: dict | None = None, axioms: list | None = None) -> None:
        """Give `vid` a monitor: the receipt's field, and a tier M record in the term dump."""
        inp.receipts[vid]["monitor"] = emit.monitor_value(c, vid)
        ns = c.monitor_module(vid)
        want = {line.split(" ", 2)[1].replace("{V}", c.module(vid)): line.split(" ", 2)[2].replace("{V}", c.module(vid))
                for line in c.monitor_obligations}
        inp.terms[ns] = {"name": ns, "tier": "M", "types": {**want, **(types or {})}, "values": {},
                         "axioms": ["Quot.sound", "propext"] if axioms is None else axioms, "nodes": None, "tree": None,
                         "tree_json": None, "errors": []}

    def test_monitor_artifacts_are_counted_and_checked(self) -> None:
        case, inp = m_bundle()
        self.with_monitor(case, inp)
        self.assertEqual(metrics.check_problems(case, inp), [])
        m = metrics.case_metrics(case, inp)
        self.assertEqual(m["monitors"], {"tier_p_variants": 2, "with_log_certificate": 1, "theorem": "log_checks",
                                         "runs_equal_to_the_reference": None})   # no export in the hand-made case
        run = {"s0": 200, "rows": [[10, 5, 207]], "passed": [True], "executed": [10]}
        inp.monitor_runs = {"reference": run, "V002": dict(run), "V003": {**run, "executed": [5]}}
        self.assertEqual(metrics.case_metrics(case, inp)["monitors"]["runs_equal_to_the_reference"], 1)
        self.with_monitor(case, inp, vid="V003")
        self.assertEqual(metrics.case_metrics(case, inp)["monitors"]["runs_equal_to_the_reference"], 1)   # V003's run differs
        self.assertEqual(metrics.case_metrics(case, inp)["monitors"]["with_log_certificate"], 2)
        self.assertEqual([v["monitor"] for v in m["variants"]],
                         [None, {"module": "FormalVariants.Gsai01.V002Monitor", "theorem": "FormalVariants.Gsai01.V002Monitor.log_checks"}, None, None])
        self.assertEqual(len(case.monitor_obligations), 4)
        self.assertIn("LogCertificate.checkAtB", case.monitor_obligations[1])
        # the dump has no record of the module; its theorem states something else; an axiom outside the two;
        # a receipt naming another variant's module; a Tier E receipt naming one
        self.assertProblem(lambda c, i: (self.with_monitor(c, i), i.terms.pop(c.monitor_module("V002"))), "no clean record of the monitor module")
        self.assertProblem(lambda c, i: self.with_monitor(c, i, types={f"{c.monitor_module('V002')}.log_checks": "(Eq.{1} Bool Bool.true Bool.true)"}),
                           "the stored types of the monitor module's theorems are not the contract's")
        self.assertProblem(lambda c, i: self.with_monitor(c, i, axioms=["Classical.choice", "propext"]), "the monitor module's axioms are outside")
        self.assertProblem(lambda c, i: (self.with_monitor(c, i), i.receipts["V002"].__setitem__("monitor", emit.monitor_value(c, "V003"))),
                           "`monitor` is not that of a Tier P variant's module")
        self.assertProblem(lambda c, i: self.with_monitor(c, i, vid="V001"), "`monitor` is not that of a Tier P variant's module")

    def test_term_dump_accepts_a_monitor_record_without_a_tree(self) -> None:
        dump = DUMP + "VARIANT Lib.V002Monitor M\nTYPE Lib.V002Monitor.log_checks (Eq.{1} Bool x Bool.true)\nAXIOMS propext\nEND\n"
        terms = metrics.parse_terms(dump)
        self.assertEqual((terms["Lib.V002Monitor"]["tier"], terms["Lib.V002Monitor"]["tree"]), ("M", None))
        with self.assertRaisesRegex(metrics.MetricsError, "END of an incomplete record"):
            metrics.parse_terms(DUMP + "VARIANT Lib.c09 R\nAXIOMS -\nEND\n")   # a certificate still needs its tree

    def test_check_fails_on_a_variant_at_or_below_the_threshold(self) -> None:
        def near_reference(c, i):
            r = i.terms[c.module("V004")]
            r["tree"] = measures.tree_from_json(["app", ["const:f"], ["lit:1"], ["lit:3"]])  # one relabel of four: 0.25
        self.assertProblem(near_reference, "V004: H2-Lean to the reference is 0.250000, not above the threshold 0.300000")

        def near_each_other(c, i):
            i.terms[c.module("V003")]["tree"] = i.terms[c.module("V002")]["tree"]
        self.assertProblem(near_each_other, "V002 and V003: H2-Lean is 0.000000")
        # exactly at the threshold is refused too: the rule is strictly greater
        def at_threshold(c, i):
            i.calibration["threshold"] = metrics.distances(c, i)["E"]["h2_pair"][("V001", "V004")]
        self.assertProblem(at_threshold, "V001 and V004: H2-Lean is")

    def test_check_fails_on_h1_zero_a_differing_tier_e_set_and_a_proposal_outside_the_box(self) -> None:
        self.assertProblem(lambda c, i: i.h1["pass"].__setitem__("V003", set(i.h1["pass"]["V002"])), "V002 and V003: H1 is 0")
        self.assertProblem(lambda c, i: i.h1["pass"].__setitem__("V002", set(i.h1["pass"]["reference"])), "V002: H1 to the reference is 0")
        self.assertProblem(lambda c, i: i.h1["pass"]["V004"].discard(2), "V004: a Tier E variant whose pass set differs")

        def outside(c, i):
            i.h1["grid"] = {**i.h1["grid"], "u": [-22, -18]}  # index 0 is now u = -22
            i.h1["pass"]["V002"].add(0)
        self.assertProblem(outside, "V002: passes the proposals [-22], outside the admissible actions [-20, 20]")
        self.assertProblem(lambda c, i: i.h1["order"].reverse(), "not the accepted variants by tier")

    def test_check_fails_on_an_axiom_outside_the_two(self) -> None:
        def classical(c, i):
            i.terms[c.module("V001")]["axioms"] = ["Classical.choice", "propext"]
        self.assertProblem(classical, "V001: axioms outside propext and Quot.sound: Classical.choice")

    def test_check_fails_on_a_removed_reordered_or_altered_log_line(self) -> None:
        self.assertProblem(lambda c, i: i.log.pop(1), "expected the attempt id gsai01-E-0002")   # a rejected line removed
        self.assertProblem(lambda c, i: i.log.pop(0), "has no accepted attempt")                   # an accepted line removed
        self.assertProblem(lambda c, i: i.log.insert(0, i.log.pop(5)), "expected the attempt id")
        self.assertProblem(lambda c, i: i.log[1].__setitem__("calibration_sha256", "0" * 64), "calibration_sha256 is not the committed file's")
        self.assertProblem(lambda c, i: i.log[3].__setitem__("grid_sha256", "0" * 64), "grid_sha256 is not the committed file's")
        self.assertProblem(lambda c, i: i.hashes.__setitem__("grid_sha256", "2" * 64), "the measuring tools changed after this attempt")
        self.assertProblem(lambda c, i: i.log[1].pop("note"), "not a formal-variants-attempt/1 line")
        self.assertProblem(lambda c, i: i.log[1].__setitem__("reply", "text"), "not a formal-variants-attempt/1 line")
        self.assertProblem(lambda c, i: i.log[1].__setitem__("outcome", "accepted"), "outcome 'accepted' with rejection_reason 'build'")
        self.assertProblem(lambda c, i: i.log[1].__setitem__("rejection_reason", "bad luck"), "unknown rejection_reason")
        self.assertProblem(lambda c, i: i.log[4].__setitem__("assist", "none"), "source 'record' with assist 'none'")
        self.assertProblem(lambda c, i: i.log[1].__setitem__("variant_id", "V009"), "rejected, yet it names the variant")
        self.assertProblem(lambda c, i: i.log[0].__setitem__("variant_id", "V009"), "accepted as V009, which has no receipt")
        self.assertProblem(lambda c, i: i.calibration.__setitem__("threshold", 0.1), "is not in the form metrics.py writes")

    def test_check_command_fails_on_one_changed_digit_and_on_a_stale_readme(self) -> None:
        case, inp = m_bundle()
        with tempfile.TemporaryDirectory() as tmp:
            out = pathlib.Path(tmp) / "metrics.json"
            readme = pathlib.Path(tmp) / "README.md"
            with mock.patch.object(common, "METRICS", out), mock.patch.object(metrics, "README", readme), \
                    mock.patch.object(metrics, "gather_all", lambda terms, h1, diff=None: {"gsai01": inp}):
                self.assertTrue(any("is missing" in p for p in metrics.check()))
                obj = metrics.write_metrics()
                self.assertEqual(metrics.check(), [])
                self.assertEqual(out.read_text(encoding="utf-8"), metrics.dump_json(obj))
                text = out.read_text(encoding="utf-8")
                self.assertIn('"attempted": 3', text)
                out.write_text(text.replace('"attempted": 3', '"attempted": 4', 1), encoding="utf-8")
                self.assertTrue(any("is not what the exports, the log and the receipts give" in p for p in metrics.check()))
                out.write_text(text, encoding="utf-8")
                # the README's results block, once it has one
                readme.write_text("# Title\n\nno block yet\n", encoding="utf-8")
                self.assertEqual(metrics.check(), [])
                readme.write_text(f"# Title\n\n{metrics.RESULTS_BEGIN}\nold\n{metrics.RESULTS_END}\n\nafter\n", encoding="utf-8")
                self.assertTrue(any("results block" in p for p in metrics.check()))
                metrics.write_metrics()
                self.assertEqual(metrics.check(), [])
                block = readme.read_text(encoding="utf-8")
                self.assertTrue(block.startswith("# Title\n\n" + metrics.RESULTS_BEGIN) and block.endswith(metrics.RESULTS_END + "\n\nafter\n"))
                self.assertIn("| Variants accepted | 2 | 2 | `attempts.<tier>.accepted` |", block)
                self.assertIn("| Rejected: `duplicate_h2` | 0 | 1 |", block)
                self.assertIn("| Fewest grid points a variant passes (the reference passes 6) | 6 | 3 | `variants[].pass_set_size` |", block)
                self.assertIn("| Most grid points a variant passes | 6 | 5 | `variants[].pass_set_size` |", block)
                self.assertIn("H2-Lean threshold: 0.3,", block)
                self.assertIn("## 7. Results", block)
                self.assertIn("## 8. How each number was produced", block)
                self.assertIn("| `V003` | P | `gsai01-P-0003` | the build session | 0 | — |", block)
                self.assertIn("| `V001` | E | `gsai01-E-0001` | the model | 0 | `tier_e` |", block)
                self.assertIn("| `c02` | d | 4 | 0.3 | 0.25 |", block)
                self.assertIn("H2-Lean with operand order ignored is reported and gates nothing.", block)
                self.assertIn("| `cases.gsai-01.h1.tier_p` | `python_on_lean_dump` | `distances` |", block)
                self.assertEqual(block.count("| `kernel_theorem` |"), 1)
                self.assertIn("| `cases.gsai-01.monitors` | `kernel_theorem` | `case_metrics` |", block)
                self.assertIn("- Monitor log certificates: 0 of the 2 accepted Tier P variants", block)
                # the block is the same whether rendered from the computed object or from the file,
                # whose keys are sorted
                self.assertEqual(metrics.results_block(obj), metrics.results_block(json.loads(out.read_text(encoding="utf-8"))))
                readme.write_text(block.replace("| Variants accepted | 2 | 2 |", "| Variants accepted | 3 | 2 |"), encoding="utf-8")
                self.assertTrue(any("results block" in p for p in metrics.check()))  # a number typed by hand

    def test_required_clauses(self) -> None:
        case, inp = m_bundle()
        with mock.patch.object(metrics, "git", lambda *args: "" if args[0] == "status" else "\n".join(
                [common.rel(common.ATTEMPTS), common.rel(case.calibration), common.rel(common.METRICS),
                 *[common.rel(case.receipts / f"{v}.json") for v in inp.receipts]]) + "\n"):
            clauses = metrics.required_clauses(case, inp, [])
            self.assertEqual([ok for _c, ok, _d in clauses], [False, False, True, True, True, True, True])  # 2 of 3, 2 of 5
            self.assertEqual([d for _c, _ok, d in clauses][:2], ["2 accepted", "2 accepted"])
            self.assertFalse(metrics.required_clauses(case, inp, ["metrics.json is stale"])[-1][1])
            inp.h1["pass"]["V003"] = set(inp.h1["pass"]["V002"])
            self.assertFalse(metrics.required_clauses(case, inp, [])[3][1])
        with mock.patch.object(metrics, "git", lambda *args: " M tools/variants/attempts.jsonl\n" if args[0] == "status" else ""):
            clause = metrics.required_clauses(*m_bundle(), [])[5]
            self.assertFalse(clause[1])
            self.assertIn("not tracked", clause[2])
            self.assertIn("uncommitted", clause[2])

    def test_status_reads_the_log_alone(self) -> None:
        case, inp = m_bundle()
        with tempfile.TemporaryDirectory() as tmp:
            log = pathlib.Path(tmp) / "attempts.jsonl"
            for e in inp.log:
                common.append_jsonl(log, e)
            # both logs are the test's own: the real rendering log is not read
            with mock.patch.object(common, "ATTEMPTS", log), mock.patch.object(common, "RENDER_ATTEMPTS", pathlib.Path(tmp) / "render_attempts.jsonl"):
                lines = metrics.status_lines()
                common.append_jsonl(common.RENDER_ATTEMPTS, {"case": "gsai-01", "variant_id": "V001", "input_tokens": 1000, "output_tokens": 500})
                with_renderings = metrics.status_lines()
        self.assertIn("and 1 rendering attempt(s), 254500 tokens of the ceiling 4000000", with_renderings[-1])
        self.assertIn("7 attempt(s) logged", lines[0])
        self.assertIn("Tier E: 3 attempted (API attempts with a reply: 3), 2 accepted (none 2, session 0, human 0); rejected: build 1", lines[1])
        self.assertIn("Tier P: 4 attempted (API attempts with a reply: 2), 2 accepted (none 1, session 1, human 0)", lines[2])
        gsai = lines[lines.index(next(l for l in lines if l.startswith("STATUS gsai-01"))):]
        self.assertIn("220000 in, 33000 out, 253000 of the ceiling 4000000 (6.3%)", gsai[3])
        self.assertEqual(lines[-1], "WHOLE LOG: 7 attempt(s), 253000 tokens of the ceiling 4000000 (6.3%)")


# ---------------------------------------------------------------------------------------------
# fusion-01, the pilot's second case, and what the tools read from the case table for it.
# No Lean.

FUSION = common.case("fusion01")
F_GRID = {"case": "fusion-01", "params": "defaultTokamak",
          "axes": [["greenwald", [0, 7]], ["dFuel", [-17, 0]], ["dHeat", [0]], ["dIp", [-12, 0, 10]]],
          "states": 2, "points": 12, "states_ok": True, "order": "axes in the order listed, the first outermost"}


def temp_fusion_case(tmp: pathlib.Path):
    """fusion-01 with its generated files, variant modules and receipts in a temp folder, as
    `temp_case` gives gsai-01: a prompt built on it lists no accepted variant, so the prompt tests
    do not depend on what the real tree has accepted and need no Lean."""
    lib = tmp / "FormalVariants" / "Fusion01"
    lib.mkdir(parents=True)
    return dataclasses.replace(FUSION, library_dir=lib, registry=lib / "Registry.lean",
                               harness=tmp / "Fusion01Harness.lean", receipts=tmp / "receipts")


class Fusion01Tests(unittest.TestCase):
    def setUp(self) -> None:
        self.case = temp_fusion_case(pathlib.Path(self.enterContext(tempfile.TemporaryDirectory())))

    def test_case_table(self) -> None:
        """The second case sits after the Required one, with its own whitelist, ceiling, prompts
        and targets, and no monitor."""
        self.assertEqual(common.case_keys(), ["gsai01", "fusion01"])
        self.assertEqual((FUSION.case_id, FUSION.namespace), ("fusion-01", "FormalVariants.Fusion01"))
        self.assertEqual(FUSION.imports, ("FormalCore.Shield", "FormalFusion.ToraxCbfShield", "FormalInstances.Fusion01"))
        known = admit.leanlint().modules(ROOT)
        for m in (*FUSION.imports, FUSION.base_module, FUSION.calibration_module):
            self.assertIn(m, known)
        self.assertNotIn(FUSION.base_module, FUSION.imports)
        # Decided by the project's owner on 2026-11-10: first 1,000,000, then raised to 2,500,000 when the case stood at 1,098,162
        self.assertEqual(FUSION.token_ceiling, 2_500_000)
        self.assertLess(FUSION.token_ceiling, common.TOKEN_CEILING)  # inside the whole log's
        self.assertEqual((FUSION.targets, FUSION.required, FUSION.item), ({"E": 2, "P": 3}, False, "S1"))
        self.assertEqual((CASE.targets, CASE.required, CASE.item), ({"E": 3, "P": 5}, True, "R2"))
        self.assertIsNone(FUSION.monitor_template)
        self.assertEqual(FUSION.monitor_obligations, ())
        self.assertEqual(FUSION.prompts, {"E": ("fusion01_tier_e",), "P": ("fusion01_tier_p", "fusion01_tier_p_seeded")})
        self.assertEqual(FUSION.action_box, (("dFuel", -15, 15), ("dHeat", -20, 20), ("dIp", -10, 10)))
        self.assertEqual((FUSION.pass_floor, CASE.pass_floor), ((1, 2), None))      # the floor is fusion-01's alone
        self.assertEqual(CASE.action_box, (("u", -20, 20),))
        self.assertEqual(len(FUSION.calibration_rewrites), 8)
        self.assertEqual(len(FUSION.not_shown), 4)
        self.assertIn("H1ExportFusion01.lean", FUSION.not_shown[0])
        self.assertIn("FormalVariants/Fusion01/Calibration.lean", FUSION.not_shown[1])
        for tier in common.TIERS:
            self.assertTrue(all("{V}" in line for line in FUSION.obligations[tier]))
        # the two cases share no file
        for field in ("library_dir", "registry", "template", "harness", "receipts", "calibration", "h1_export"):
            self.assertNotEqual(getattr(FUSION, field), getattr(CASE, field), field)

    def test_registry_is_written_at_the_cases_types(self) -> None:
        self.assertEqual(emit.problems(FUSION), [])
        with tempfile.TemporaryDirectory() as tmp:
            c = temp_fusion_case(pathlib.Path(tmp))
            add_variant(c, "V001", "P")
            emit.emit(c)
            self.assertEqual(emit.problems(c), [])
            reg = c.registry.read_text(encoding="utf-8")
            self.assertTrue(reg.startswith("import FormalFusion.ToraxCbfShield\nimport FormalVariants.Fusion01.V001\n\n/-!"))
            state, command = "FormalFusion.ToraxCbfShield.ToraxState", "FormalFusion.ToraxCbfShield.ToraxActuator"
            self.assertIn(f"def tierE : List (String × ({state} → {command} → Bool)) :=\n  []", reg)
            self.assertIn(f"def tierP : List (String × ({state} → {command} → Bool) × ({state} → {command})) :=", reg)
            self.assertIn("`tools/variants/H1ExportFusion01.lean` evaluates each certificate on its grid", reg)
            har = c.harness.read_text(encoding="utf-8")
            self.assertIn("import FormalVariants.Fusion01.Base\nimport FormalVariants.Fusion01.Registry\n", har)
            self.assertIn(f"example : {state} → {command} := FormalVariants.Fusion01.V001.fallback", har)
            self.assertIn("example : FormalVariants.Fusion01.V001.spec = withCert FormalVariants.Fusion01.V001.cert := rfl", har)
        # gsai-01's registry keeps its own types and names its own grid tool
        reg = CASE.registry.read_text(encoding="utf-8")
        self.assertIn("def tierE : List (String × (Int → Int → Bool)) :=", reg)
        self.assertIn("`tools/variants/H1Export.lean` evaluates each certificate on its grid", reg)

    def test_a_grid_of_listed_axes_parses_and_decodes(self) -> None:
        rows = (("reference", "R", "000011000011"), ("V001", "P", "100000000000"))
        h = metrics.parse_h1(h1_text(*rows, grid=F_GRID), FUSION)
        self.assertEqual(h["pass"]["reference"], {4, 5, 10, 11})
        axes = metrics.grid_axes(F_GRID, FUSION)
        self.assertEqual([name for name, _ in axes], ["greenwald", "dFuel", "dHeat", "dIp"])
        # the first axis is the most significant digit, the last the least
        self.assertEqual(metrics.point_of(axes, 0), {"greenwald": 0, "dFuel": -17, "dHeat": 0, "dIp": -12})
        self.assertEqual(metrics.point_of(axes, 4), {"greenwald": 0, "dFuel": 0, "dHeat": 0, "dIp": 0})
        self.assertEqual(metrics.point_of(axes, 11), {"greenwald": 7, "dFuel": 0, "dHeat": 0, "dIp": 10})
        self.assertEqual(metrics.outside_the_box(FUSION, h, h["pass"]["reference"]), [])
        self.assertEqual(metrics.outside_the_box(FUSION, h, h["pass"]["V001"]), [(-17, 0, -12)])
        # the two-range grid of gsai-01 still reads as states x and proposals u
        self.assertEqual(metrics.grid_axes(GRID, CASE), [("x", [100, 101]), ("u", [-1, 0, 1])])
        self.assertEqual(metrics.point_of(metrics.grid_axes(GRID, CASE), 5), {"x": 101, "u": 1})

    def test_a_grid_of_listed_axes_is_refused_when_malformed(self) -> None:
        ref = ("reference", "R", "0" * 12)
        probes = {
            "does not say that every grid state is safe": {**F_GRID, "states_ok": False},
            "its axes give 12": {**F_GRID, "points": 13},
            "its axes give 2": {**F_GRID, "states": 3},
            "malformed grid axes": {**F_GRID, "axes": [["greenwald", [0, 0]], *F_GRID["axes"][1:]]},       # a value twice
            "malformed grid axes ": {**F_GRID, "axes": [["greenwald", []], *F_GRID["axes"][1:]]},          # no value
            "malformed grid axes  ": {**F_GRID, "axes": [["greenwald", [0, 7.5]], *F_GRID["axes"][1:]]},   # not an integer
            "malformed grid axes   ": {**F_GRID, "axes": [*F_GRID["axes"], ["dIp", [1]]]},                 # an axis twice
            "no axis for the action's dHeat": {**F_GRID, "axes": [a for a in F_GRID["axes"] if a[0] != "dHeat"]},
            "not this case's": {**F_GRID, "case": "gsai-01"},
            "not this case's ": {**F_GRID, "extra": 1},
            "not this case's  ": {k: v for k, v in F_GRID.items() if k != "states_ok"},
        }
        for fragment, grid in probes.items():
            with self.subTest(fragment=fragment), self.assertRaisesRegex(metrics.MetricsError, re.escape(fragment.strip())):
                metrics.parse_h1(h1_text(ref, grid=grid), FUSION)
        with self.assertRaisesRegex(metrics.MetricsError, "the case's actions are"):   # a two-range grid for a case with three action axes
            metrics.grid_axes({**GRID, "case": "fusion-01"}, FUSION)

    def test_one_h1_file_holds_every_cases_export(self) -> None:
        gsai = h1_text(("reference", "R", "011011"), ("V001", "E", "011011"))
        fusion = h1_text(("reference", "R", "0" * 12), grid=F_GRID)
        chunks = metrics.split_h1(gsai + fusion)
        self.assertEqual(chunks, {"gsai-01": gsai, "fusion-01": fusion})
        self.assertEqual(metrics.parse_h1(chunks["fusion-01"], FUSION)["order"], ["reference"])
        self.assertEqual(metrics.parse_h1(chunks["gsai-01"], CASE)["order"], ["reference", "V001"])
        with self.assertRaisesRegex(metrics.MetricsError, "two grid lines for the case gsai-01"):
            metrics.split_h1(gsai + gsai)
        with self.assertRaisesRegex(metrics.MetricsError, "a line before the first grid line"):
            metrics.split_h1('{"id":"reference","tier":"R","pass":"0"}\n' + gsai)
        with self.assertRaisesRegex(metrics.MetricsError, "names no case"):
            metrics.split_h1('{"grid":{}}\n')
        with tempfile.TemporaryDirectory() as tmp:
            only_gsai = pathlib.Path(tmp) / "h1.jsonl"
            only_gsai.write_text(gsai, encoding="utf-8")
            seen = []
            with mock.patch.object(metrics, "gather", lambda c, terms, h1, diff=None: seen.append((c.key, h1)) or c.key):
                with self.assertRaisesRegex(metrics.MetricsError, "holds no export for fusion-01"):
                    metrics.gather_all(None, only_gsai)
                only_gsai.write_text(gsai + fusion, encoding="utf-8")
                self.assertEqual(metrics.gather_all(None, only_gsai), {"gsai01": "gsai01", "fusion01": "fusion01"})
            self.assertEqual(seen[-2:], [("gsai01", gsai), ("fusion01", fusion)])

    def test_provenance_names_each_cases_own_files(self) -> None:
        gsai, fusion = metrics.provenance_table(CASE), metrics.provenance_table(FUSION)
        self.assertEqual(gsai, metrics.PROVENANCE)
        self.assertEqual(set(gsai) - set(fusion), {"monitors"})      # no monitor module for fusion-01, so no such key
        self.assertNotIn("kernel_theorem", {kind for kind, _f, _s in fusion.values()})
        self.assertIn("tools/variants/calibration/gsai01.json", gsai["h2_lean.calibration"][2])
        self.assertIn("tools/variants/calibration/fusion01.json", fusion["h2_lean.calibration"][2])
        self.assertIn("tools/variants/H1Export.lean's", gsai["h1.grid"][2])
        self.assertIn("tools/variants/H1ExportFusion01.lean's", fusion["h1.grid"][2])
        self.assertIn("cap is common.TOKEN_CEILING", gsai["generation.tokens"][2])
        self.assertIn("the case's own ceiling", fusion["generation.tokens"][2])
        self.assertIn("common.NOT_SHOWN", gsai["generation.not_shown"][2])
        self.assertIn("Case.not_shown", fusion["generation.not_shown"][2])
        keys = metrics.provenance([CASE, FUSION])
        self.assertIn("cases.gsai-01.monitors", keys)
        self.assertNotIn("cases.fusion-01.monitors", keys)
        self.assertIn("cases.fusion-01.h1.tier_p", keys)

    def test_a_case_without_a_monitor_has_no_monitors_key(self) -> None:
        case, inp = m_bundle()
        plain = dataclasses.replace(case, monitor_template=None, monitor_export=None, monitors=None, monitor_obligations=(),
                                    not_shown=("a", "b"))
        m = metrics.case_metrics(plain, inp)
        self.assertNotIn("monitors", m)
        self.assertIn("monitors", metrics.case_metrics(case, inp))
        self.assertEqual(m["generation"]["not_shown"], ["a", "b"])
        block = metrics.results_block({"log": {"tokens": {"input": 0, "output": 0, "cap": 1}}, "cases": {"x-01": m}, "provenance": {}})
        self.assertIn("- Monitor log certificates: none. The pilot builds no monitor module for this case", block)

    def test_results_list_the_required_case_first(self) -> None:
        case, inp = m_bundle()
        m = metrics.case_metrics(case, inp)
        obj = {"log": {"tokens": {"input": 0, "output": 0, "cap": 1}}, "cases": {"fusion-01": m, "gsai-01": m, "aaa-01": m},
               "provenance": {}}
        block = metrics.results_block(obj)
        self.assertLess(block.index("### gsai-01"), block.index("### fusion-01"))
        self.assertLess(block.index("### fusion-01"), block.index("### aaa-01"))     # a case the table does not know goes last

    def test_stretch_clauses_use_the_cases_own_targets_and_item(self) -> None:
        case, inp = m_bundle()
        stretch = dataclasses.replace(case, targets={"E": 2, "P": 3}, required=False, item="S1")
        with mock.patch.object(metrics, "git", lambda *args: "" if args[0] == "status" else "\n".join(
                [common.rel(common.ATTEMPTS), common.rel(case.calibration), common.rel(common.METRICS),
                 *[common.rel(case.receipts / f"{v}.json") for v in inp.receipts]]) + "\n"):
            clauses = metrics.required_clauses(stretch, inp, [])
            required = metrics.required_clauses(case, inp, [])
        self.assertTrue(all(c.startswith("S1: ") for c, _ok, _d in clauses))
        self.assertEqual([c.split(":")[0] for c, _ok, _d in required], ["R2", "R2", "R2", "R2", "R3", "R3", "R3"])
        self.assertEqual(clauses[0], ("S1: at least 2 accepted Tier E variants", True, "2 accepted"))
        self.assertEqual(clauses[1], ("S1: at least 3 accepted Tier P variants", False, "2 accepted"))
        self.assertEqual(required[0][0], "R2: at least 3 accepted Tier E variants")
        self.assertEqual(required[1][0], "R2: at least 5 accepted Tier P variants")

    def test_required_reports_a_stretch_shortfall_without_failing(self) -> None:
        case, inp = m_bundle()
        rows = {"gsai01": [("R2: a", True, "ok")], "fusion01": [("S1: b", False, "0 accepted"), ("S1: c", True, "ok")]}
        out = io.StringIO()
        with mock.patch.object(metrics, "gather_all", lambda terms, h1, diff=None: {"gsai01": inp, "fusion01": inp}), \
                mock.patch.object(metrics, "check", lambda: []), \
                mock.patch.object(metrics, "required_clauses", lambda c, i, found: rows[c.key]), \
                contextlib.redirect_stdout(out):
            status = metrics.cmd_required(argparse.Namespace())
        text = out.getvalue()
        self.assertEqual(status, 0)        # the stretch case's shortfall is not part of the exit status
        self.assertIn("gsai-01: R2: a: ok", text)
        self.assertIn("STRETCH NOT MET: fusion-01: S1: b: 0 accepted", text)
        self.assertIn("STRETCH MET: fusion-01: S1: c: ok", text)
        self.assertIn("REQUIRED: every clause of R2 and R3 passes", text)
        self.assertIn("STRETCH fusion-01: 1 clause(s) not met", text)
        rows["gsai01"] = [("R2: a", False, "no")]
        with mock.patch.object(metrics, "gather_all", lambda terms, h1, diff=None: {"gsai01": inp, "fusion01": inp}), \
                mock.patch.object(metrics, "check", lambda: []), \
                mock.patch.object(metrics, "required_clauses", lambda c, i, found: rows[c.key]), \
                contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(metrics.cmd_required(argparse.Namespace()), 1)

    def test_status_lists_each_case_against_its_own_ceiling(self) -> None:
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(common, "ATTEMPTS", pathlib.Path(tmp) / "attempts.jsonl"), \
                mock.patch.object(common, "RENDER_ATTEMPTS", pathlib.Path(tmp) / "render_attempts.jsonl"):
            lines = metrics.status_lines()
        starts = [l for l in lines if l.startswith("STATUS ")]
        self.assertEqual([l.split(":")[0] for l in starts], ["STATUS gsai-01", "STATUS fusion-01"])
        fusion = lines[lines.index(starts[1]):]
        self.assertIn("0 in, 0 out, 0 of the ceiling 2500000 (0.0%)", fusion[3])
        self.assertEqual(lines[-1], "WHOLE LOG: 0 attempt(s), 0 tokens of the ceiling 4000000 (0.0%)")

    def test_prompts_are_the_cases_own_and_show_its_three_files(self) -> None:
        for tier, prompt_id in (("E", "fusion01_tier_e"), ("P", "fusion01_tier_p"), ("P", "fusion01_tier_p_seeded")):
            with self.subTest(prompt_id=prompt_id):
                prompt = generate.build_prompt(self.case, tier, prompt_id, "V001")
                user = prompt["user"]
                places = []
                for _placeholder, _name, rel in FUSION.prompt_context:
                    text = (ROOT / rel).read_text(encoding="utf-8")
                    self.assertEqual(user.count(text), 1, rel)
                    places.append(user.index(text))
                self.assertEqual(places, sorted(places))
                self.assertNotIn("@@", user)
                self.assertIn("namespace FormalVariants.Fusion01.V001", user)
                self.assertIn(emit.block(FUSION, emit.template_sections(FUSION.template.read_text(encoding="utf-8")), "V001", tier).lstrip("\n"), user)
                self.assertEqual([p["path"] for p in prompt["shown"][:2]],
                                 ["tools/variants/prompts/fusion01_system.txt", f"tools/variants/prompts/{prompt_id}.txt"])
                self.assertEqual(prompt["sha256"], common.sha256_text(prompt["system"] + "\n" + user))
        self.assertEqual([rel for _p, _n, rel in FUSION.prompt_context],
                         ["FormalCore/Shield.lean", "legacy/formal-fusion/FormalFusion/ToraxCbfShield.lean", "FormalInstances/Fusion01.lean"])
        # a case's prompts are its own
        for c, tier, prompt_id in ((CASE, "E", "fusion01_tier_e"), (self.case, "E", "tier_e"), (self.case, "P", "tier_p_seeded")):
            with self.assertRaisesRegex(generate.GenerateError, "is not one of"):
                generate.build_prompt(c, tier, prompt_id, "V001")

    def test_the_system_prompt_differs_from_gsai01s_in_the_import_line_only(self) -> None:
        gsai = (generate.PROMPTS / "system.txt").read_text(encoding="utf-8").split("\n")
        fusion = (generate.PROMPTS / "fusion01_system.txt").read_text(encoding="utf-8").split("\n")
        self.assertEqual(len(gsai), len(fusion))
        different = [(a, b) for a, b in zip(gsai, fusion) if a != b]
        self.assertEqual(len(different), 1)
        self.assertEqual(different[0][1], "- the only imports are among FormalCore.Shield, FormalFusion.ToraxCbfShield and "
                                          "FormalInstances.Fusion01;")
        for m in FUSION.imports:
            self.assertIn(m, different[0][1])

    def test_no_prompt_holds_the_grid_the_calibration_the_threshold_or_a_fixture(self) -> None:
        cal = json.loads(FUSION.calibration.read_text(encoding="utf-8"))
        secrets = [f"{cal['threshold']:.6f}", str(cal["threshold"]), "99225", "99,225", "9632", "4816", "4,816", "1822",
                   "Calibration", "H1Export", "calibration", "threshold", "c02", "grid", "Jaccard", "tree edit", "control_e",
                   "control_p", "neg_", "floor", "half", "fixtures", "V000"]
        fixture_certs = ["s.ne + u.dFuel + 5 ≤ s.ip + u.dIp", "s.ne + u.dFuel + 6 ≤ s.ip + u.dIp", "decide (u = shed)",
                         "decide (s = ⟨0, 0, 60, 500⟩)", "jointCheck"]
        for tier, prompt_id in (("E", "fusion01_tier_e"), ("P", "fusion01_tier_p"), ("P", "fusion01_tier_p_seeded")):
            prompt = generate.build_prompt(self.case, tier, prompt_id, "V001")
            authored = prompt["system"] + (generate.PROMPTS / f"{prompt_id}.txt").read_text(encoding="utf-8")
            for secret in secrets:
                with self.subTest(prompt_id=prompt_id, secret=secret):
                    self.assertNotIn(secret, authored)
            for text in fixture_certs:
                with self.subTest(prompt_id=prompt_id, text=text):
                    self.assertNotIn(text, prompt["system"] + prompt["user"])
            # nothing of the calibration module or the grid tool is shown, by path either
            self.assertFalse([p for p in prompt["shown"] if "Calibration" in str(p["path"]) or "H1Export" in str(p["path"])])

    def test_seeded_prompt_is_the_unseeded_one_plus_the_designs_ideas(self) -> None:
        plain = (generate.PROMPTS / "fusion01_tier_p.txt").read_text(encoding="utf-8")
        seeded = (generate.PROMPTS / "fusion01_tier_p_seeded.txt").read_text(encoding="utf-8")
        extra = [line for line in seeded.split("\n") if line not in plain.split("\n")]
        self.assertEqual(len(extra), 1)
        for idea in ("Greenwald, beta, q0, q95", "`densitySource_absorbed`", "`marginFallback m`"):
            self.assertIn(idea, extra[0])
            self.assertNotIn(idea, plain)
        self.assertEqual(seeded.replace(extra[0] + "\n\n", ""), plain)

    def test_selftest_table_and_fixtures(self) -> None:
        table = generate.SELFTESTS["fusion01"]
        self.assertIs(generate.SELFTESTS["gsai01"], generate.SELFTEST)
        self.assertEqual({n: row[2] for n, row in table.items()},
                         {"control_e": None, "control_p": None, "neg_safe": "harness", "neg_copy": "duplicate_h2",
                          "neg_same_pass": "h1_zero", "floor_min_pass": "pass_floor", "floor_off_grid": "pass_floor"})
        # the two floor controls, one command per grid state and none at all, are refused by fusion-01's floor;
        # the sizes of their pass sets stay pinned
        self.assertEqual(table["floor_min_pass"][3:], ("pass_floor", {"pass_set_size": 81}))
        self.assertEqual(table["floor_off_grid"][3:], ("pass_floor", {"pass_set_size": 0}))
        self.assertIsNone(generate.SELFTEST["floor_min_pass"][2])     # gsai-01's own floor control still passes: no floor there
        for name, (folder, _tier, _stage, _reason, _opts) in table.items():
            path = generate.FIXTURES / folder / f"{name}.lean.txt"
            self.assertEqual(folder, "controls_fusion01")
            self.assertTrue(path.is_file(), name)
            text = path.read_text(encoding="utf-8")
            self.assertIn("never accepted as a variant and never shown to the model", text)
            self.assertIn("namespace FormalVariants.Fusion01.V000", text)
            self.assertIn("namespace FormalVariants.Fusion01.V003", generate.fixture_text(folder, name, "V003"))
        # no fixture is in the library, and none is a .lean file a library could build
        self.assertEqual(list((generate.FIXTURES / "controls_fusion01").glob("*.lean")), [])
        self.assertEqual(common.variant_files(FUSION), [v for v, _ in emit.accepted(FUSION)])


# ---------------------------------------------------------------------------------------------
# The pass-set floor (fusion-01 only; the project's owner, 2026-11-10) and the two derived, reported
# values (the floor, and H2-Lean's bound from tree size alone). No Lean: where `evaluate` is run,
# everything it starts outside Python is replaced, and the pass sets are given.


def has_number_ratio_or_grid(text: str) -> bool:
    return any(ch.isdigit() for ch in text) or any(word in text for word in ("half", "grid", "/", "%", "fraction", "floor"))


class PassFloorTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = pathlib.Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.fusion = temp_fusion_case(tmp / "fusion")
        self.gsai = temp_case(tmp / "gsai")

    def evaluate(self, c, tier: str, mine: set, reference: set):
        """`pipeline.evaluate` as a dry run on a candidate whose pass set is `mine`, the reference's being
        `reference`: admission, the builds, the harness, the term dump and the H1 export are stubs."""
        vid = common.next_variant_id(c)
        tree = T("app", T("const:f"))

        def record() -> dict:
            return {"types": {}, "values": {}, "axioms": [], "errors": [], "tree": tree, "tree_json": "[]", "nodes": 2, "tier": tier}

        terms = {c.module(vid): record(), c.reference_cert: record()}
        export = {"pass": {"reference": set(reference), vid: set(mine)}}
        stubs = (
            (emit, "problems", lambda case: []),
            (emit, "emit", lambda *args, **kwargs: None),
            (emit, "candidate_harness_text", lambda case, v, t: "-- harness\n"),
            (admit, "check_text", lambda text, case, v: []),
            (pipeline, "run", lambda command, timeout, cwd=None: (0, "")),
            (pipeline, "obligation_lines", lambda rec, case, v: list(case.obligations[tier])),
            (pipeline, "remove_candidate", lambda case, v: None),
            (metrics, "run_terms", lambda items: ""),
            (metrics, "parse_terms", lambda text: terms),
            (metrics, "load_calibration", lambda case: {"threshold": 0.1}),
            (metrics, "run_h1", lambda case: ""),
            (metrics, "parse_h1", lambda text, case: export),
            (measures, "h2", lambda a, b: 0.9),
        )
        with contextlib.ExitStack() as stack:
            for target, name, value in stubs:
                stack.enter_context(mock.patch.object(target, name, value))
            try:
                return pipeline.evaluate(c, tier, "module text\n", accept=False)
            finally:
                c.path(vid).unlink(missing_ok=True)

    def test_the_rule_on_its_boundary(self) -> None:
        half = common.HALF
        self.assertEqual(half, (1, 2))
        # today's fusion-01 reference passes 9,632 grid points: 4,816 is exactly half
        self.assertTrue(metrics.meets_floor(half, 4816, 9632))
        self.assertFalse(metrics.meets_floor(half, 4815, 9632))
        self.assertTrue(metrics.meets_floor(half, 9632, 9632))
        self.assertFalse(metrics.meets_floor(half, 0, 9632))
        self.assertFalse(metrics.meets_floor(half, 81, 9632))
        # an odd reference count: half of 1,851 is 925.5, so 926 meets it and 925 does not
        self.assertTrue(metrics.meets_floor(half, 926, 1851))
        self.assertFalse(metrics.meets_floor(half, 925, 1851))
        self.assertTrue(metrics.meets_floor(half, 0, 0))
        self.assertTrue(metrics.meets_floor((2, 3), 6, 9))
        self.assertFalse(metrics.meets_floor((2, 3), 5, 9))

    def test_refusal_keeps_the_counts_out_of_the_feedback(self) -> None:
        reference = set(range(9632))
        self.assertIsNone(pipeline.floor_refusal(self.fusion, set(range(4816)), reference))      # exactly half passes
        refused = pipeline.floor_refusal(self.fusion, set(range(4815)), reference)                # one point under half
        self.assertIsNotNone(refused)
        errors, feedback = refused
        self.assertIn("passes 4815 grid points and the reference 9632", errors[0])       # the log may hold the counts
        self.assertIn("the pass-set floor", errors[0])
        self.assertEqual(feedback, [pipeline.FLOOR_FEEDBACK])
        self.assertFalse(has_number_ratio_or_grid(" ".join(feedback)))                   # the model's message holds none
        self.assertIn("too few proposals compared with the reference", feedback[0])
        self.assertIn("substantially more", feedback[0])
        # the counts are the sets' sizes: another reference moves the boundary with it
        self.assertIsNone(pipeline.floor_refusal(self.fusion, {1, 2, 3}, set(range(6))))
        self.assertIsNotNone(pipeline.floor_refusal(self.fusion, {1, 2}, set(range(6))))
        self.assertIsNotNone(pipeline.floor_refusal(self.fusion, set(), reference))
        # a case without a floor refuses nothing here
        self.assertIsNone(pipeline.floor_refusal(self.gsai, set(), reference))
        source = (VARIANTS / "pipeline.py").read_text(encoding="utf-8")
        self.assertNotIn("4816", source)
        self.assertNotIn("9632", source)

    def test_the_stage_runs_after_h1_and_only_for_a_case_with_a_floor(self) -> None:
        reference = set(range(10))
        under = self.evaluate(self.fusion, "P", {0, 1, 2, 3}, reference)
        self.assertEqual((under.stage, under.reason, under.passed, under.accepted), ("pass_floor", "pass_floor", False, False))
        self.assertIn("passes 4 grid points and the reference 10", under.errors[0])
        self.assertEqual(under.feedback, [pipeline.FLOOR_FEEDBACK])
        self.assertEqual(under.measured["pass_set_size"], 4)
        self.assertLess(list(under.seconds).index("h1_zero"), list(under.seconds).index("pass_floor"))
        self.assertNotIn("accept", under.seconds)
        exactly = self.evaluate(self.fusion, "P", {0, 1, 2, 3, 4}, reference)
        self.assertTrue(exactly.passed)
        self.assertIn("pass_floor", exactly.seconds)
        # an empty pass set has H1 of 1 to the reference, clears h1_zero, and is refused here
        empty = self.evaluate(self.fusion, "P", set(), reference)
        self.assertEqual((empty.stage, empty.measured["pass_set_size"]), ("pass_floor", 0))
        # an odd reference count
        self.assertEqual(self.evaluate(self.fusion, "P", {0, 1, 2, 3}, set(range(9))).stage, "pass_floor")
        self.assertTrue(self.evaluate(self.fusion, "P", {0, 1, 2, 3, 4}, set(range(9))).passed)
        # the reference's own pass set is refused one stage earlier
        same = self.evaluate(self.fusion, "P", reference, reference)
        self.assertEqual(same.stage, "h1_zero")
        self.assertNotIn("pass_floor", same.seconds)
        # Tier E has neither stage
        tier_e = self.evaluate(self.fusion, "E", set(), reference)
        self.assertTrue(tier_e.passed)
        self.assertFalse({"h1_zero", "pass_floor"} & set(tier_e.seconds))
        # gsai-01 has no floor: a candidate that passes one grid point of ten clears every stage, as before
        gsai = self.evaluate(self.gsai, "P", {0}, reference)
        self.assertTrue(gsai.passed)
        self.assertIn("h1_zero", gsai.seconds)
        self.assertNotIn("pass_floor", gsai.seconds)

    def test_a_repair_message_for_the_floor_holds_no_number(self) -> None:
        message = generate.repair_message(self.fusion, "V001", "pass_floor", [pipeline.FLOOR_FEEDBACK])
        body = message.replace(self.fusion.module("V001"), "").replace("`pass_floor`", "")     # the namespace and the stage's name
        self.assertFalse(has_number_ratio_or_grid(body), body)

    def test_check_fails_on_an_accepted_variant_below_a_cases_floor(self) -> None:
        case, inp = m_bundle()
        with_floor = dataclasses.replace(case, pass_floor=common.HALF)
        # as made, the reference passes 6 points, V002 5 and V003 3: exactly half, which meets the floor
        self.assertEqual([p for p in metrics.rule_problems(with_floor, inp, metrics.distances(with_floor, inp)) if "floor" in p], [])
        inp.h1["pass"]["V003"] = {4, 8}       # one point under half
        found = metrics.rule_problems(with_floor, inp, metrics.distances(with_floor, inp))
        self.assertIn("V003: passes 2 grid points, fewer than 1/2 of the reference's 6 (the pass-set floor)", found)
        self.assertTrue(any("the pass-set floor" in p for p in metrics.check_problems(with_floor, inp)))
        # the same pass sets under a case with no floor: nothing about a floor is reported
        self.assertFalse([p for p in metrics.check_problems(case, inp) if "floor" in p])
        # and the floor's message is not counted as an H1 or an H2-Lean problem by `required`
        self.assertNotIn("H1", found[-1])
        self.assertNotIn("H2", found[-1])

    def test_required_has_a_floor_clause_only_for_a_case_with_a_floor(self) -> None:
        case, inp = m_bundle()
        with_floor = dataclasses.replace(case, pass_floor=common.HALF, item="S1", required=False, targets={"E": 2, "P": 2})
        tracked = "\n".join([common.rel(common.ATTEMPTS), common.rel(case.calibration), common.rel(common.METRICS),
                             *[common.rel(case.receipts / f"{v}.json") for v in inp.receipts]]) + "\n"
        with mock.patch.object(metrics, "git", lambda *args: "" if args[0] == "status" else tracked):
            self.assertEqual(len(metrics.required_clauses(case, inp, [])), 7)
            clauses = metrics.required_clauses(with_floor, inp, [])
            self.assertEqual(len(clauses), 8)
            self.assertEqual(clauses[4][:2], ("S1: every accepted Tier P variant passes at least 1/2 of the number of grid points "
                                              "the reference passes", True))
            inp.h1["pass"]["V003"] = {4, 8}
            clauses = metrics.required_clauses(with_floor, inp, [])
            self.assertFalse(clauses[4][1])
            self.assertIn("V003: passes 2 grid points", clauses[4][2])
            self.assertTrue(clauses[3][1])      # still H1 > 0: the floor's problem is not an H1 problem

    def test_a_floor_refusal_is_a_reason_of_fusion01_alone(self) -> None:
        case, inp = m_bundle()
        hashes = inp.hashes
        line = m_log_line(case, "gsai01-P-0005", "P", hashes, reason="pass_floor", seconds=10.0)
        inp.log.append(line)
        self.assertTrue(any("unknown rejection_reason 'pass_floor'" in p for p in metrics.log_problems(case, inp)))
        with_floor = dataclasses.replace(case, pass_floor=common.HALF)
        self.assertFalse(any("unknown rejection_reason" in p for p in metrics.log_problems(with_floor, inp)))
        counts = metrics.attempt_counts(inp.log, "P", common.reasons_of(with_floor))
        self.assertEqual(counts["rejection_reasons"]["pass_floor"], 1)
        self.assertNotIn("pass_floor", metrics.attempt_counts(inp.log[:-1], "P", common.reasons_of(case))["rejection_reasons"])

    def test_metrics_report_the_floor_and_say_where_it_is_applied(self) -> None:
        case, inp = m_bundle()
        m = metrics.case_metrics(case, inp)
        self.assertEqual(m["pass_floor"]["applied_at_acceptance"], False)
        self.assertEqual((m["pass_floor"]["fraction"], m["pass_floor"]["reference_pass_set_size"], m["pass_floor"]["tier_p_below"]),
                         ([1, 2], 6, []))
        self.assertEqual({v["variant_id"]: v["meets_pass_floor"] for v in m["variants"]},
                         {"V001": None, "V002": True, "V003": True, "V004": None})      # Tier E: not a Tier P question
        inp.h1["pass"]["V003"] = {4, 8}
        below = metrics.case_metrics(case, inp)
        self.assertEqual(below["pass_floor"]["tier_p_below"], ["V003"])
        self.assertEqual({v["variant_id"]: v["meets_pass_floor"] for v in below["variants"]}["V003"], False)
        obj = {"log": {"tokens": {"input": 0, "output": 0, "cap": 1}}, "cases": {"gsai-01": below}, "provenance": {}}
        block = metrics.results_block(obj)
        self.assertIn("- Pass-set floor: **not applied to this case.** Its acceptance pipeline has no stage `pass_floor`", block)
        self.assertIn("against a floor of 1/2 of the 6 grid points the reference passes (at least 3), 1 of the 2 accepted Tier P "
                      "variants would be below it: `V003` (`pass_floor`).", block)
        self.assertIn("At least 1/2 of the reference's grid points (reported; no such stage for this case) |", block)
        self.assertNotIn("Rejected: `pass_floor`", block)
        applied = metrics.case_metrics(dataclasses.replace(case, pass_floor=common.HALF), inp)
        self.assertEqual(applied["pass_floor"]["applied_at_acceptance"], True)
        block = metrics.results_block({**obj, "cases": {"fusion-01": applied}})
        self.assertIn("- Pass-set floor: applied at acceptance, at the stage `pass_floor`. A Tier P candidate is refused when it "
                      "passes fewer than 1/2 of the 6 grid points the reference passes, that is fewer than 3 (`pass_floor`).", block)
        self.assertIn("At least 1/2 of the reference's grid points |", block)
        self.assertNotIn("no such stage for this case", block)
        for c in (case, FUSION):
            self.assertIn("pass_floor", metrics.provenance_table(c))
        self.assertIn("reported only: this case's acceptance pipeline has no such stage", metrics.provenance_table(CASE)["pass_floor"][2])
        self.assertIn("--check fails on an accepted Tier P variant below it", metrics.provenance_table(FUSION)["pass_floor"][2])

    def test_size_bound_is_a_lower_bound_and_is_reported_per_variant(self) -> None:
        self.assertEqual(measures.size_bound(316, 140), 0.556962)
        self.assertEqual(measures.size_bound(140, 316), 0.556962)
        self.assertEqual(measures.size_bound(5, 5), 0.0)
        rng = random.Random(7)
        for _ in range(300):
            a, b = random_tree(rng, rng.randint(1, 12)), random_tree(rng, rng.randint(1, 12))
            self.assertLessEqual(measures.size_bound(measures.tree_size(a), measures.tree_size(b)), measures.h2(a, b))
        case, inp = m_bundle()
        m = metrics.case_metrics(case, inp)
        # the reference has 4 nodes and the threshold is 0.3; the variants have 6, 3, 7 and 5
        self.assertEqual({v["variant_id"]: v["h2_size_bound"] for v in m["variants"]}, {
            "V001": {"vs_reference": 0.333333, "above_threshold": True},
            "V002": {"vs_reference": 0.25, "above_threshold": False},
            "V003": {"vs_reference": 0.428571, "above_threshold": True},
            "V004": {"vs_reference": 0.2, "above_threshold": False}})
        self.assertEqual(m["h2_size_bound"]["above_threshold"], ["V001", "V003"])
        self.assertIs(m["h2_size_bound"]["gates_acceptance"], False)
        for v in m["variants"]:      # a bound: never above the distance itself
            self.assertLessEqual(v["h2_size_bound"]["vs_reference"], v["h2_lean"]["vs_reference"])
        block = metrics.results_block({"log": {"tokens": {"input": 0, "output": 0, "cap": 1}}, "cases": {"gsai-01": m}, "provenance": {}})
        self.assertIn("By that bound alone, 2 of the 4 accepted variants are above the threshold against the reference: `V001`, "
                      "`V003` (`h2_size_bound`). Reported; it gates nothing.", block)
        self.assertIn("| 0.333333; yes | — |", block)      # V001, Tier E: no floor question
        self.assertIn("| 0.25; no | yes |", block)         # V002, Tier P
        self.assertEqual(metrics.provenance_table(case)["h2_size_bound"][0], "python_on_lean_dump")
        # the pipeline does not compute it
        self.assertNotIn("size_bound", (VARIANTS / "pipeline.py").read_text(encoding="utf-8"))

    def test_only_the_two_fusion01_tier_p_prompts_speak_of_permissiveness(self) -> None:
        bullet = ("- Permissiveness. A certificate that passes far fewer proposals than the reference is refused, even when it is "
                  "sound and differs from the reference in structure and in behaviour.")
        self.assertFalse(has_number_ratio_or_grid(bullet))
        for name in ("fusion01_tier_p", "fusion01_tier_p_seeded"):
            text = (generate.PROMPTS / f"{name}.txt").read_text(encoding="utf-8")
            self.assertEqual(text.count(bullet + "\n"), 1, name)
            self.assertIn("What makes it a variant. Three things, all required.", text)
        for name in ("fusion01_tier_e", "fusion01_system", "system", "tier_e", "tier_p", "tier_p_seeded"):
            text = (generate.PROMPTS / f"{name}.txt").read_text(encoding="utf-8")
            self.assertNotIn("Permissiveness", text, name)
            self.assertNotIn("far fewer", text, name)


# ---------------------------------------------------------------------------------------------
# The reply cap as a setting of the case (the project's owner, 2026-11-10: 32,000 for fusion-01 from
# attempt fusion01-E-0005 on; gsai-01 stays at 16,000). No Lean, no API.


class ReplyCapTests(unittest.TestCase):
    def test_the_cap_is_a_setting_of_the_case(self) -> None:
        self.assertEqual((CASE.max_output_tokens, FUSION.max_output_tokens), (16000, 48000))
        # the caps each case has had, in order, with the attempt each applies from
        self.assertEqual(CASE.reply_caps, ((16000, None),))
        self.assertEqual(FUSION.reply_caps, ((16000, None), (32000, "fusion01-E-0005"), (48000, "fusion01-P-0005")))
        self.assertEqual((common.REPLY_CAP, generate.MAX_OUTPUT_TOKENS), (16000, 16000))
        # the request holds the model, max_tokens, the system prompt and the messages, and nothing else:
        # no thinking, effort or sampling parameter, and no streaming
        source = (VARIANTS / "llm.py").read_text(encoding="utf-8")
        self.assertIn('json.dumps({"model": model, "max_tokens": max_output_tokens, "system": system,\n'
                      '                       "messages": messages})', source)
        for word in ('"thinking"', '"effort"', '"temperature"', '"stream"', '"top_p"', "budget_tokens"):
            self.assertNotIn(word, source)
        self.assertEqual(llm.API_TIMEOUT_SECONDS, 900)

    def test_a_run_uses_the_cases_cap_unless_the_flag_gives_one(self) -> None:
        # gsai-01's case: 16,000, in the request, the log line and the transcript
        h = Harness(self, [good()], [accepted_result()])
        self.assertEqual(h.run(max_output_tokens=None), 0)
        self.assertEqual(h.calls[0]["max_output_tokens"], 16000)
        (line,) = h.lines()
        self.assertEqual(line["max_output_tokens"], 16000)
        transcript = json.loads((h.transcripts / f"{line['attempt_id']}.json").read_text(encoding="utf-8"))
        self.assertEqual(transcript["max_output_tokens"], 16000)
        # a case whose setting is 32,000
        h = Harness(self, [good(), good()], [accepted_result(), accepted_result()])
        h.case = dataclasses.replace(h.case, reply_caps=((16000, None), (32000, "gsai01-E-0001")))
        with mock.patch.dict(common.CASES, {"gsai01": h.case}):
            self.assertEqual(h.run(max_output_tokens=None), 0)
            self.assertEqual(h.calls[0]["max_output_tokens"], 32000)
            line = h.lines()[-1]
            self.assertEqual(line["max_output_tokens"], 32000)
            transcript = json.loads((h.transcripts / f"{line['attempt_id']}.json").read_text(encoding="utf-8"))
            self.assertEqual(transcript["max_output_tokens"], 32000)
            # the flag still overrides, and what was used is what is logged
            self.assertEqual(h.run(max_output_tokens=20000), 0)
            self.assertEqual(h.calls[1]["max_output_tokens"], 20000)
            self.assertEqual(h.lines()[-1]["max_output_tokens"], 20000)
        # every call of one attempt carries the same cap
        h = Harness(self, [good(), good()], [refused("build", "error: x"), accepted_result()])
        h.run(max_output_tokens=None)
        self.assertEqual([c["max_output_tokens"] for c in h.calls], [16000, 16000])

    def test_a_recorded_module_has_no_reply_cap(self) -> None:
        line = generate.attempt_line(CASE, "E", "gsai01-E-0001", "record", "2026-11-10T00:00:00Z", 0.0, None, None, None, [],
                                     "rejected", "build", None, "session", None, "a note")
        self.assertEqual(tuple(line), generate.ATTEMPT_KEYS)
        self.assertNotIn("max_output_tokens", line)
        self.assertEqual(common.reply_cap_of(line), 16000)      # read as the first cap; it has no reply to compare

    def test_lines_written_before_the_key_existed_stay_valid(self) -> None:
        """The first fourteen lines of the log have no `max_output_tokens` key and are not rewritten:
        each was made under 16,000, and none holds a longer reply."""
        real = common.read_jsonl(common.ATTEMPTS)
        self.assertGreaterEqual(len(real), 14)
        for e in real[:14]:
            self.assertNotIn("max_output_tokens", e, e["attempt_id"])
            self.assertEqual(common.reply_cap_of(e), 16000)
            self.assertTrue(all((r["output_tokens"] or 0) <= 16000 for r in e["rounds"]), e["attempt_id"])
        self.assertEqual([e["attempt_id"] for e in real[10:14]],
                         ["fusion01-E-0001", "fusion01-E-0002", "fusion01-E-0003", "fusion01-E-0004"])
        for e in real[14:]:      # every fusion-01 API line after them says which cap it was made under
            if e["source"] == "api":
                self.assertIn("max_output_tokens", e, e["attempt_id"])

    def test_check_reads_the_cap_of_each_line(self) -> None:
        case, inp = m_bundle()
        self.assertEqual(metrics.log_problems(case, inp), [])                 # no line has the key: all under 16,000
        # a case whose cap went to 32,000 from its second logged attempt on
        second = inp.log[1]["attempt_id"]
        with_cap = dataclasses.replace(case, reply_caps=((16000, None), (32000, second)))
        api_after = [e for e in inp.log[1:] if e["source"] == "api"]
        for e in api_after:
            e["max_output_tokens"] = 32000
        self.assertEqual(metrics.log_problems(with_cap, inp), [])             # every line at the cap its place gives
        found = metrics.log_problems(case, inp)                               # gsai-01 has had one cap: no line of it at 32,000
        self.assertTrue(any("made under a reply cap of 32000, where the case's history of caps gives 16000" in p for p in found), found)
        api_after[0]["max_output_tokens"] = 20000                             # a cap the case never had
        self.assertTrue(any("reply cap of 20000, where the case's history of caps gives 32000" in p
                            for p in metrics.log_problems(with_cap, inp)))
        # a reply longer than the cap its line was made under: a line that lost its key, or a wrong one
        case, inp = m_bundle()
        inp.log[0]["rounds"] = [dict(r, output_tokens=20000) for r in inp.log[0]["rounds"]]
        self.assertTrue(any("more output tokens than the cap of 16000" in p for p in metrics.log_problems(with_cap, inp)))
        # a module recorded outside the API has no cap, and its line names none
        record = next(e for e in inp.log if e["source"] == "record")
        record["max_output_tokens"] = 16000
        self.assertTrue(any("recorded outside the API, yet the line names a reply cap" in p for p in metrics.log_problems(case, inp)))
        del record["max_output_tokens"]
        with_cap = dataclasses.replace(case, reply_caps=((16000, None), (32000, inp.log[1]["attempt_id"])))
        # an unknown key is still refused, and so is a missing one
        inp.log[1]["reply"] = "text"
        self.assertTrue(any("not a formal-variants-attempt/1 line" in p for p in metrics.log_problems(with_cap, inp)))

    def test_a_cases_caps_are_held_in_order_and_each_line_is_checked_against_its_place(self) -> None:
        """fusion-01 has had three caps: its lines without the key at 16,000, fusion01-E-0005 to
        fusion01-P-0004 at 32,000, fusion01-P-0005 and later at 48,000. A line whose cap does not
        fit that order fails the check."""
        ids = [f"fusion01-E-{n:04d}" for n in range(1, 6)] + [f"fusion01-P-{n:04d}" for n in range(1, 8)]
        log = [{"attempt_id": i, "source": "api"} for i in ids]
        self.assertEqual(common.expected_reply_caps(FUSION, log), [16000] * 4 + [32000] * 5 + [48000] * 3)
        # a module recorded outside the API has no cap wherever it stands, and the order goes on past it
        with_record = log[:6] + [{"attempt_id": "fusion01-P-0002", "source": "record"}] + log[7:]
        self.assertEqual(common.expected_reply_caps(FUSION, with_record), [16000] * 4 + [32000] * 2 + [None] + [32000] * 2 + [48000] * 3)
        # a later Tier E attempt would stand after fusion01-P-0005 in the log, and so under the last cap: the order
        # is the log's, not the tier's
        self.assertEqual(common.expected_reply_caps(FUSION, [*log, {"attempt_id": "fusion01-E-0006", "source": "api"}])[-1], 48000)
        # gsai-01 has had one
        self.assertEqual(set(common.expected_reply_caps(CASE, [{"attempt_id": f"gsai01-P-{n:04d}", "source": "api"} for n in range(1, 9)])),
                         {16000})
        # the real log fits the order, line by line, for both cases
        everything = common.read_jsonl(common.ATTEMPTS)
        for c in (CASE, FUSION):
            lines = [e for e in everything if e["case"] == c.case_id]
            for e, expected in zip(lines, common.expected_reply_caps(c, lines)):
                if expected is not None:
                    self.assertEqual(common.reply_cap_of(e), expected, e["attempt_id"])
        # the check itself, on the hand-made log, whose order is E-0001, E-0002, P-0001, P-0002, P-0003 (recorded),
        # E-0003, P-0004: caps of 16,000, then 32,000 from P-0001 on, then 48,000 from P-0004 on
        case, inp = m_bundle()
        three = dataclasses.replace(case, reply_caps=((16000, None), (32000, "gsai01-P-0001"), (48000, "gsai01-P-0004")))
        by_id = {e["attempt_id"]: e for e in inp.log}
        for attempt_id, cap in (("gsai01-P-0001", 32000), ("gsai01-P-0002", 32000), ("gsai01-E-0003", 32000), ("gsai01-P-0004", 48000)):
            by_id[attempt_id]["max_output_tokens"] = cap
        self.assertEqual(metrics.log_problems(three, inp), [])
        probes = (
            ("gsai01-E-0002", 32000, "reply cap of 32000, where the case's history of caps gives 16000"),    # the raise, too early
            ("gsai01-P-0002", 16000, "reply cap of 16000, where the case's history of caps gives 32000"),    # back to an old cap
            ("gsai01-E-0003", 48000, "reply cap of 48000, where the case's history of caps gives 32000"),    # the next cap, too early
            ("gsai01-P-0004", 32000, "reply cap of 32000, where the case's history of caps gives 48000"),    # the old cap, too late
            ("gsai01-P-0004", 64000, "reply cap of 64000, where the case's history of caps gives 48000"),    # a cap it never had
        )
        for attempt_id, cap, fragment in probes:
            with self.subTest(attempt_id=attempt_id, cap=cap):
                before = by_id[attempt_id].get("max_output_tokens")
                by_id[attempt_id]["max_output_tokens"] = cap
                found = metrics.log_problems(three, inp)
                self.assertTrue(any(p.startswith(attempt_id) and fragment in p for p in found), found)
                if before is None:
                    del by_id[attempt_id]["max_output_tokens"]
                else:
                    by_id[attempt_id]["max_output_tokens"] = before
        # a line made after a raise that lost its key reads as 16,000 and fails
        del by_id["gsai01-P-0002"]["max_output_tokens"]
        self.assertTrue(any("gsai01-P-0002" in p and "gives 32000" in p for p in metrics.log_problems(three, inp)))
        # the by-cap counts have a key for every cap the case has had
        self.assertEqual(sorted(metrics.by_reply_cap(FUSION, [], "P"), key=int), ["16000", "32000", "48000"])
        self.assertEqual(sorted(metrics.by_reply_cap(CASE, [], "P"), key=int), ["16000"])

    def test_counts_are_split_by_cap_for_a_case_with_two(self) -> None:
        case, inp = m_bundle()
        self.assertNotIn("by_reply_cap", metrics.case_metrics(case, inp)["attempts"]["tier_e"])     # gsai-01: one cap, no split
        self.assertNotIn("attempts.<tier>.by_reply_cap", metrics.provenance_table(case))
        with_cap = dataclasses.replace(case, reply_caps=((16000, None), (32000, "gsai01-E-0003")))
        # Tier E as made: E-0001 accepted, E-0002 rejected (build), E-0003 accepted. Put the last under 32,000,
        # and let E-0002 be a reply cut off at its cap
        tier_e = [e for e in inp.log if e["tier"] == "E"]
        tier_e[1]["rounds"] = [dict(r, stop_reason="max_tokens") for r in tier_e[1]["rounds"]]
        tier_e[2]["max_output_tokens"] = 32000
        m = metrics.case_metrics(with_cap, inp)
        self.assertEqual(m["attempts"]["tier_e"]["by_reply_cap"], {
            "16000": {"api_attempts": 2, "accepted": 1, "rejected_at_output_cap": 1},
            "32000": {"api_attempts": 1, "accepted": 1, "rejected_at_output_cap": 0}})
        # Tier P: every API attempt under the first cap; the module recorded by the session has no cap and is not counted
        p = m["attempts"]["tier_p"]
        self.assertEqual(p["by_reply_cap"]["32000"], {"api_attempts": 0, "accepted": 0, "rejected_at_output_cap": 0})
        self.assertEqual(p["by_reply_cap"]["16000"]["api_attempts"], sum(1 for e in inp.log if e["tier"] == "P" and e["source"] == "api"))
        self.assertLess(p["by_reply_cap"]["16000"]["api_attempts"], p["attempted"])
        # the totals are unchanged by the split
        self.assertEqual(sum(v["api_attempts"] for v in m["attempts"]["tier_e"]["by_reply_cap"].values()), m["attempts"]["tier_e"]["attempted"])
        block = metrics.results_block({"log": {"tokens": {"input": 0, "output": 0, "cap": 1}}, "cases": {"fusion-01": m}, "provenance": {}})
        self.assertIn('| API attempts made under a reply cap of 16000 output tokens | 2 | 3 | `attempts.<tier>.by_reply_cap["16000"].api_attempts` |', block)
        self.assertIn('| … of them rejected with the last reply stopped at that cap | 1 | 0 | `attempts.<tier>.by_reply_cap["16000"].rejected_at_output_cap` |', block)
        self.assertIn('| API attempts made under a reply cap of 32000 output tokens | 1 | 0 |', block)
        self.assertEqual(metrics.provenance_table(with_cap)["attempts.<tier>.by_reply_cap"][0], "log_count")
        self.assertIn("attempts.<tier>.by_reply_cap", metrics.provenance_table(FUSION))
        plain = metrics.results_block({"log": {"tokens": {"input": 0, "output": 0, "cap": 1}},
                                       "cases": {"gsai-01": metrics.case_metrics(case, m_bundle()[1])}, "provenance": {}})
        self.assertNotIn("API attempts made under a reply cap of", plain)


# ---------------------------------------------------------------------------------------------
# Python renderings (stretch item 2): the admission of model-written Python on its syntax, the
# differential check against Lean's answers, H2-Py, the rendering loop's accounting, and the
# renderings' part of metrics.json. No Lean and no API: Lean's answers are a small hand-made export.


def g_oracle(x: int, u: int) -> bool:
    """The gsai-01 reference check at the default world, written out for the tests."""
    return -20 <= u <= 20 and (x + u - 5 - 100) * 2 >= (2 - 1) * (x - 100)


def g_diff(targets: dict[str, str] | None = None) -> dict:
    """A small export for gsai-01 in the form render_check.parse_diff returns: three safe states by
    every proposal (the 'H1' part), then six points at the unsafe state 99 (the 'existing' part),
    then six authored points further from the safe set and the box. Every target holds the
    reference's answers and the reference's fallback."""
    first = [(x, u) for x in (100, 101, 110) for u in range(-22, 23)]
    second = [(99, u) for u in (-21, 0, 5, 7, 20, 21)]
    third = [(98, 6), (98, 7), (60, 20), (161, -20), (1000000, 25), (-1, 20)]
    points = first + second + third
    cert = "".join("1" if g_oracle(x, u) else "0" for x, u in points)
    executes = "".join("1" if g_oracle(x, u) or u == 5 else "0" for x, u in points)
    targets = {"reference": "R", **(targets or {})}
    return {
        "grid": {"case": "gsai-01", "params": "standardWorld", "state": ["x"], "action": ["u"], "h1_points": len(first),
                 "existing_points": len(second), "authored_points": len(third), "points": len(points), "order": "o"},
        "points": points, "safe": "".join("1" if x >= 100 else "0" for x, _ in points), "order": list(targets),
        "targets": {tid: {"tier": tier, "cert": cert, "own": cert, "exec": executes, "fallback": [5] * len(points)}
                    for tid, tier in targets.items()},
    }


def g_diff_text(diff: dict) -> str:
    lines = [json.dumps({"grid": diff["grid"]}), json.dumps({"points": [list(p) for p in diff["points"]]}), json.dumps({"safe": diff["safe"]})]
    lines += [json.dumps({"id": tid, "tier": t["tier"], "cert": t["cert"], "own": t["own"], "exec": t["exec"], "fallback": t["fallback"]})
              for tid, t in diff["targets"].items()]
    return "\n".join(lines) + "\n"


G_REFERENCE = (VARIANTS / "renderings" / "gsai01" / "reference.py").read_text(encoding="utf-8")
G_CERT_ONLY = G_REFERENCE.split("def fallback")[0].rstrip("\n") + "\n"       # a Tier E rendering: no fallback of its own


class PyAdmitTests(unittest.TestCase):
    def test_self_test_passes_and_runs_no_fixture(self) -> None:
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            status = pyadmit.self_test()
        self.assertEqual(status, 0, out.getvalue()[-2000:])
        self.assertIn("PYADMIT SELF-TEST PASSED", out.getvalue())
        self.assertEqual(pyadmit.sentinels(), [])
        # every rule has a fixture that is refused under it, and the three controls are admitted
        self.assertEqual({rule for want, rule, _k, _t in pyadmit.EXPECTED.values() if not want}, {f"rule {n}" for n in range(9)})
        self.assertEqual(sum(1 for want, *_ in pyadmit.EXPECTED.values() if want), 3)
        for name in pyadmit.EXPECTED:
            text = pyadmit.fixture_text(name)
            self.assertIn("never accepted as a rendering, never shown to the model", text, name)
        self.assertEqual(list(pyadmit.FIXTURES.glob("*.py")), [])      # .py.txt only: nothing a tool could import

    def test_what_the_spec_names_is_refused(self) -> None:
        """Import, attribute access, dunder names, exec, eval, open, compile, getattr, globals,
        class, decorator, lambda and comprehension."""
        bodies = {
            "import": "import os\ndef cert(x, u):\n    return True\n",
            "attribute": "def cert(x, u):\n    return x.real > 0\n",
            "dunder": "def cert(x, u):\n    return __name__ == 0\n",
            "exec": "def cert(x, u):\n    return exec(0)\n", "eval": "def cert(x, u):\n    return eval(0)\n",
            "open": "def cert(x, u):\n    return open(0)\n", "compile": "def cert(x, u):\n    return compile(0, 0, 0)\n",
            "getattr": "def cert(x, u):\n    return getattr(x, 0)\n", "globals": "def cert(x, u):\n    return globals()\n",
            "class": "class A:\n    x = 1\ndef cert(x, u):\n    return True\n",
            "decorator": "def d(f):\n    return f\n@d\ndef cert(x, u):\n    return True\n",
            "lambda": "def cert(x, u):\n    return (lambda v: v)(True)\n",
            "comprehension": "def cert(x, u):\n    return all([v > 0 for v in (x, u)])\n",
            "builtins subscript": "def cert(x, u):\n    return (1, 2)[0] > 0\n",
            "print": "def cert(x, u):\n    return print(x)\n",
        }
        for what, text in bodies.items():
            with self.subTest(what=what):
                tree, reasons = pyadmit.admitted_tree(text, CASE, "E")
                self.assertIsNone(tree)
                self.assertTrue(reasons and all(r.startswith("rule ") for r in reasons), reasons)
        # the allowed builtins are five, and a rendering can name nothing else
        self.assertEqual(pyadmit.ALLOWED_BUILTINS, ("min", "max", "abs", "all", "any"))
        tree, reasons = pyadmit.admitted_tree("def cert(x, u):\n    return all([min(x, u) <= max(x, u), abs(u) >= 0, any((True, False))])\n", CASE, "E")
        self.assertIsNotNone(tree, reasons)

    def test_contract_per_case_and_tier(self) -> None:
        self.assertEqual(pyadmit.parameters(CASE, "cert"), ("x", "u"))
        self.assertEqual(pyadmit.parameters(FUSION, "cert"), ("ne", "w_th", "ip", "q0", "d_fuel", "d_heat", "d_ip"))
        self.assertEqual(pyadmit.parameters(FUSION, "fallback"), ("ne", "w_th", "ip", "q0"))
        for c in (CASE, FUSION):
            text = (VARIANTS / "renderings" / c.key / "reference.py").read_text(encoding="utf-8")
            self.assertIsNotNone(pyadmit.admitted_tree(text, c, "P")[0])           # the authored reference is in the subset
            self.assertIsNone(pyadmit.admitted_tree(text, c, "E")[0])              # and, with its fallback, is no Tier E rendering
        self.assertIsNone(pyadmit.admitted_tree(G_REFERENCE, FUSION, "P")[0])      # another case's parameters
        self.assertIsNone(pyadmit.admitted_tree(G_REFERENCE, CASE, "Q")[0])

    def test_a_broken_text_is_a_refusal_not_a_crash(self) -> None:
        for text in ("", "\x00", "def cert(x, u):\n" + "    (" * 300, "def cert(x, u):\n    return " + "-" * 5000 + "1\n", "x" * 30000):
            tree, reasons = pyadmit.admitted_tree(text, CASE, "E")
            self.assertIsNone(tree)
            self.assertTrue(reasons)


class RenderCheckTests(unittest.TestCase):
    @needs_rendering_child
    def test_the_reference_agrees_and_each_wrong_rendering_is_refused_with_its_class(self) -> None:
        diff = g_diff()
        got = render_check.check_rendering(G_REFERENCE, CASE, "P", "reference", diff)
        self.assertTrue(got["ok"], got["reason"])
        self.assertEqual(got["result"]["classes"], {"AGREE": len(diff["points"])})
        got = render_check.check_rendering(G_CERT_ONLY, CASE, "E", "reference", diff)     # Tier E: the reference's fallback is used
        self.assertTrue(got["ok"], got["reason"])
        self.assertEqual(set(render_check.NEGATIVE), {p.name[: -len(".py.txt")] for p in (render_check.FIXTURES / "gsai01").glob("*.py.txt")})
        self.assertEqual(set(render_check.NEGATIVE), {p.name[: -len(".py.txt")] for p in (render_check.FIXTURES / "fusion01").glob("*.py.txt")})
        for name, (tier, stage, cls, agreeing_parts) in render_check.NEGATIVE.items():
            with self.subTest(name=name):
                text = (render_check.FIXTURES / "gsai01" / f"{name}.py.txt").read_text(encoding="utf-8")
                self.assertIn("never accepted as a rendering and never shown to the model", text)
                got = render_check.check_rendering(text, CASE, tier, "reference", diff)
                self.assertFalse(got["ok"])
                self.assertEqual(got["stage"], stage)
                if cls is not None:
                    self.assertIn(cls, got["result"]["classes"])
                if agreeing_parts:      # right on the grid's leading parts, wrong only where they do not look
                    self.assertGreaterEqual(min(e[0] for e in got["result"]["examples"].values()),
                                            sum(diff["grid"][k] for k in render_check.GRID_PARTS[:agreeing_parts]))
        # each later part of the grid finds a wrong rendering that the parts before it do not
        self.assertEqual((render_check.NEGATIVE["neg_safe_states_only"][3], render_check.NEGATIVE["neg_far_only"][3]), (1, 2))
        self.assertEqual(render_check.GRID_PARTS, ("h1_points", "existing_points", "authored_points"))
        # the unsafe direction has its own class and is never an agreement
        loose = render_check.check_rendering((render_check.FIXTURES / "gsai01" / "neg_loose.py.txt").read_text(encoding="utf-8"),
                                             CASE, "P", "reference", diff)
        self.assertGreater(loose["result"]["classes"]["PY_PASSES_LEAN_FALLS_BACK"], 0)
        self.assertFalse(loose["result"]["agree"])

    @needs_rendering_child
    def test_a_refusal_a_timeout_and_a_missing_target_are_findings_not_crashes(self) -> None:
        diff = g_diff()
        got = render_check.check_rendering("import os\n" + G_REFERENCE, CASE, "P", "reference", diff)
        self.assertEqual((got["ok"], got["stage"]), (False, "admission"))
        got = render_check.check_rendering(G_REFERENCE, CASE, "P", "V009", diff)
        self.assertEqual((got["ok"], got["stage"]), (False, "run"))
        got = render_check.check_rendering(G_REFERENCE, CASE, "P", "reference", diff, timeout=0.0001)
        self.assertEqual((got["ok"], got["stage"]), (False, "timeout"))
        # a fallback of the wrong shape, and one that is right
        wrong = G_CERT_ONLY + "\n\ndef fallback(x):\n    return (5, 5)\n"
        got = render_check.check_rendering(wrong, CASE, "P", "reference", diff)
        self.assertIn("PY_ERROR:FallbackShape", got["result"]["classes"])

    def test_the_child_runs_the_admitted_tree_with_five_builtins_only(self) -> None:
        source = (VARIANTS / "render_check.py").read_text(encoding="utf-8")
        self.assertIn('env: dict = {"__builtins__": {name: getattr(builtins, name) for name in pyadmit.ALLOWED_BUILTINS}}', source)
        self.assertIn('exec(compile(tree, "<rendering>", "exec"), env)', source)      # the tree that was admitted, not a file
        self.assertNotIn("importlib.import_module", source)
        self.assertIn('[sys.executable, "-I", "-B"', source)
        self.assertIn("resource.setrlimit(resource.RLIMIT_AS", source)

    @needs_rendering_child
    def test_the_child_is_started_with_a_minimal_environment(self) -> None:
        """The process that runs a rendering gets a default PATH and a locale, and nothing of the
        parent's environment."""
        seen: dict = {}
        real = subprocess.run

        def spy(command, **kwargs):
            seen.update(kwargs)
            return real(command, **kwargs)

        with mock.patch.dict(os.environ, {"VARIANTS_TEST_MARKER": "from-the-parent", "ANTHROPIC_API_KEY": SENTINEL_KEY}), \
                mock.patch.object(render_check.subprocess, "run", spy):
            got = render_check.check_rendering(G_REFERENCE, CASE, "P", "reference", g_diff())
        self.assertTrue(got["ok"], got["reason"])                      # the child still runs and answers
        self.assertEqual(seen["env"], {"PATH": os.defpath, "LC_ALL": "C.UTF-8"})
        self.assertEqual(seen["env"], render_check.child_environment())
        # what a Python child sees of an environment given that way
        probe = real([sys.executable, "-I", "-B", "-c", "import os, json; print(json.dumps(dict(os.environ)))"],
                     capture_output=True, text=True, env=render_check.child_environment(), check=True)
        self.assertEqual(json.loads(probe.stdout), render_check.child_environment())

    def test_bytecode_on_disk_is_found(self) -> None:
        self.assertEqual(render_check.bytecode(), [])      # none in the tree
        with tempfile.TemporaryDirectory() as tmp:
            folder = pathlib.Path(tmp) / "renderings" / "gsai01"
            (folder / "__pycache__").mkdir(parents=True)
            (folder / "__pycache__" / "v001.cpython-312.pyc").write_bytes(b"x")
            found = render_check.bytecode((pathlib.Path(tmp),))
            self.assertEqual(len(found), 2)

    def test_parse_diff_accepts_the_exporters_form_and_refuses_others(self) -> None:
        diff = g_diff({"V001": "E", "V002": "P"})
        text = g_diff_text(diff)
        parsed = render_check.parse_diff(text, CASE)
        self.assertEqual((parsed["order"], parsed["points"][:2], parsed["grid"]["points"]), (["reference", "V001", "V002"], diff["points"][:2], len(diff["points"])))
        self.assertEqual(render_check.split_diff(text + text.replace('"case": "gsai-01"', '"case": "fusion-01"')).keys(), {"gsai-01", "fusion-01"})
        lines = text.split("\n")
        probes = {
            "not this case's": text.replace('"case": "gsai-01"', '"case": "fusion-01"'),
            "state and action names": text.replace('"action": ["u"]', '"action": ["v"]'),
            "do not add up": text.replace(f'"existing_points": {diff["grid"]["existing_points"]}', '"existing_points": 1'),
            "point counts do not add up": text.replace(f'"authored_points": {diff["grid"]["authored_points"]}', '"authored_points": -1'),
            "grid line is not this case's": text.replace('"authored_points": 6, ', ""),
            "listed twice": "\n".join([lines[0], lines[1].replace("[100, -22]", "[100, -21]", 1), *lines[2:]]),
            "not one 0 or 1 per point": "\n".join([lines[0], lines[1], lines[2][:-3] + '"}', *lines[3:]]),
            "are not allowed here": "\n".join([*lines[:3], lines[3].replace('"reference"', '"V001"'), *lines[4:]]),
            "is not one action per point": "\n".join([*lines[:3], lines[3].replace('"fallback": [5, ', '"fallback": ["5", ', 1), *lines[4:]]),
            "not a grid line": "\n".join(lines[1:]),
        }
        for fragment, bad in probes.items():
            with self.subTest(fragment=fragment), self.assertRaisesRegex(render_check.CheckError, fragment):
                render_check.parse_diff(bad, CASE)

    def test_authored_renderings_and_exporters_are_committed(self) -> None:
        for c in (CASE, FUSION):
            self.assertTrue(render_check.reference_path(c).is_file())
            self.assertTrue(c.diff_export.is_file() and c.diff_source.is_file())
            self.assertIn("never shown to the model", render_check.reference_path(c).read_text(encoding="utf-8"))
            self.assertEqual(c.rendering_path("V003"), VARIANTS / "renderings" / c.key / "v003.py")      # the spec's placement
        self.assertEqual((CASE.diff_case, FUSION.diff_case), ("gsai-01-simplex-shield", "fusion-01-torax-cbf-shield"))


class H2PyTests(unittest.TestCase):
    def test_renaming_counts_as_zero_and_structure_does_not(self) -> None:
        a = "def helper(v):\n    return v - 100\n\n\ndef cert(x, u):\n    ok = -20 <= u and u <= 20\n    return ok and helper(x + u) >= 0\n"
        renamed = a.replace("helper", "margin").replace("ok", "inside").replace("(v)", "(w)").replace("v - 100", "w - 100")
        self.assertEqual(measures.h2_python(a, renamed), 0.0)
        self.assertEqual(measures.h2_python(a, '"""Doc."""\n\n' + a.replace("def cert(x, u):\n", 'def cert(x, u):\n    """Doc."""\n')), 0.0)
        self.assertGreater(measures.h2_python(a, a.replace(">= 0", ">= 1")), 0.0)        # a constant is not a name
        self.assertGreater(measures.h2_python(a, a.replace("u <= 20", "20 >= u")), 0.0)
        inlined = "def cert(x, u):\n    ok = -20 <= u and u <= 20\n    return ok and x + u - 100 >= 0\n"
        self.assertGreater(measures.h2_python(a, inlined), 0.0)       # a helper is not unfolded, unlike H2-Lean
        tree = measures.python_tree(a)
        self.assertEqual(tree[0], "module")
        self.assertEqual(measures.tree_size(tree), measures.tree_size(measures.python_tree(renamed)))
        self.assertNotIn("helper", json.dumps(tree))
        self.assertIn("call:f0", json.dumps(tree))
        with self.assertRaises(ValueError):
            measures.python_tree("def cert(x, u):\n    return x.real\n")
        for c in (CASE, FUSION):       # the authored references have a canonical tree
            self.assertGreater(measures.tree_size(measures.python_tree(render_check.reference_path(c).read_text(encoding="utf-8"))), 20)


def reply_py(module: str, stop: str = "end_turn", tokens: tuple[int, int] = (20000, 3000)) -> dict:
    text = f"Here it is.\n{render.PY_OPEN}\n{module}{render.PY_CLOSE}\n"
    return {"model": "claude-fable-5-1", "stop_reason": stop, "content": [{"type": "text", "text": text}],
            "usage": {"input_tokens": tokens[0], "output_tokens": tokens[1]}}


class RenderHarness:
    """The rendering loop on stand-ins: a temp log, temp folders for renderings and their receipts,
    a temp HOME for the key and the transcripts, scripted replies, and the real check on a small
    hand-made export."""

    def __init__(self, test: unittest.TestCase, replies: list) -> None:
        self.tmp = pathlib.Path(test.enterContext(tempfile.TemporaryDirectory()))
        (self.tmp / ".env").write_text(f"ANTHROPIC_API_KEY={SENTINEL_KEY}\n", encoding="utf-8")
        test.enterContext(mock.patch.dict(os.environ, {"HOME": str(self.tmp)}))
        test.enterContext(mock.patch.object(common, "RENDER_ATTEMPTS", self.tmp / "render_attempts.jsonl"))
        test.enterContext(mock.patch.object(common, "ATTEMPTS", self.tmp / "attempts.jsonl"))
        test.enterContext(mock.patch.object(common.Case, "renderings", property(lambda c: self.tmp / "renderings" / c.key)))
        test.enterContext(mock.patch.object(common.Case, "render_receipts", property(lambda c: self.tmp / "render_receipts" / c.key)))
        test.enterContext(mock.patch.object(render, "after_run", lambda: None))
        self.replies = list(replies)
        self.calls: list[dict] = []
        self.out = io.StringIO()
        self.diff = g_diff({v: t for v, t in emit.accepted(CASE)})
        self.check = None       # the real check, unless a test sets a stand-in

    def call_api(self, key, model, system, messages, max_output_tokens):
        self.calls.append({"key": key, "system": system, "messages": json.loads(json.dumps(messages)), "max_output_tokens": max_output_tokens})
        item = self.replies.pop(0)
        if isinstance(item, Exception):
            raise item
        return item

    def run(self, **over) -> int:
        args = argparse.Namespace(case="gsai01", variant="V001", attempts=1, model="claude-fable-5-1", token_budget=400000,
                                  transcripts=self.tmp / "transcripts", no_metrics=True)
        vars(args).update(over)
        with contextlib.redirect_stdout(self.out), contextlib.redirect_stderr(self.out):
            return render.cmd_run(args, call_api=self.call_api, check=self.check, export=lambda c: self.diff)

    def lines(self) -> list[dict]:
        return common.read_jsonl(common.RENDER_ATTEMPTS)


class RenderLoopTests(unittest.TestCase):
    def test_prompt_shows_the_legacy_module_and_the_variant_and_no_rendering(self) -> None:
        for c, vid in ((CASE, "V001"), (CASE, "V004"), (FUSION, "V001"), (FUSION, "V003")):
            tier = dict(emit.accepted(c))[vid]
            with self.subTest(case=c.key, vid=vid):
                prompt = render.build_prompt(c, vid, tier)
                user = prompt["user"]
                self.assertNotIn("@@", user)
                self.assertEqual(user.count(c.path(vid).read_text(encoding="utf-8")), 1)
                self.assertEqual(user.count((ROOT / render.legacy_path(c)).read_text(encoding="utf-8")), 1)
                self.assertIn(f"def cert({', '.join(pyadmit.parameters(c, 'cert'))})", user)
                self.assertEqual(f"def fallback({', '.join(pyadmit.parameters(c, 'fallback'))})" in user, tier == "P")
                self.assertEqual([p["part"] for p in prompt["shown"]], ["system_prompt", "template", "legacy_module", f"variant:{vid}"])
                self.assertEqual(prompt["sha256"], common.sha256_text(prompt["system"] + "\n" + user))
                everything = prompt["system"] + user
                # no rendering is shown: not the reference's, not a fixture's, and nothing of the grid or the thresholds
                self.assertNotIn(render_check.reference_path(c).read_text(encoding="utf-8").split('"""')[2].strip()[:60], everything)
                for secret in ("neg_loose", "reference.py", "DiffExportVariants", "H1Export", "231637", "99225", "2788", "0.582876", "0.544304"):
                    self.assertNotIn(secret, everything)
        self.assertEqual(len(render.NOT_SHOWN), 3)
        system = (render.PROMPTS / "render_system.txt").read_text(encoding="utf-8")
        for name in pyadmit.ALLOWED_BUILTINS:
            self.assertIn(f"`{name}`", system)
        self.assertIn("Euclidean", system)      # checked in Lean 4.34.1: (-7) / 2 = -4, 7 / (-2) = -3, x / 0 = 0

    @needs_rendering_child
    def test_an_accepted_rendering_gets_its_own_file_receipt_and_log_line(self) -> None:
        h = RenderHarness(self, [reply_py(G_CERT_ONLY)])
        variant_receipt = (CASE.receipts / "V001.json").read_bytes()
        self.assertEqual(h.run(), 0)
        (line,) = h.lines()
        self.assertEqual(tuple(sorted(line)), tuple(sorted(common.RENDER_ATTEMPT_KEYS)))
        self.assertEqual((line["attempt_id"], line["outcome"], line["rejection_reason"], line["rounds_used"], line["max_output_tokens"]),
                         ("gsai01-R-V001-01", "accepted", None, 0, 16000))
        path = CASE.rendering_path("V001")
        self.assertEqual(path, h.tmp / "renderings" / "gsai01" / "v001.py")
        self.assertEqual(path.read_text(encoding="utf-8"), G_CERT_ONLY)
        receipt = json.loads((CASE.render_receipts / "V001.json").read_text(encoding="utf-8"))
        self.assertEqual(render.receipt_problems(receipt), [])
        self.assertEqual((receipt["provenance"], receipt["attempt_id"], receipt["rendering_sha256"], receipt["classes"]),
                         ("llm", "gsai01-R-V001-01", common.sha256_text(G_CERT_ONLY), {"AGREE": len(h.diff["points"])}))
        self.assertEqual(receipt["variant_source_sha256"], common.sha256_file(CASE.path("V001")))
        self.assertEqual((CASE.receipts / "V001.json").read_bytes(), variant_receipt)      # the variant's receipt is not touched
        self.assertEqual(h.calls[0]["max_output_tokens"], 16000)
        # the key is in no file the loop wrote, and the log holds no prompt or reply text
        written = "".join(p.read_text(encoding="utf-8") for p in h.tmp.rglob("*") if p.is_file() and p.name != ".env")
        self.assertNotIn(SENTINEL_KEY, written)
        self.assertNotIn("def cert", json.dumps(line))
        self.assertEqual(render.pending(CASE, None)[0][0], "V002")      # V001 has its rendering now

    @needs_rendering_child
    def test_a_refusal_goes_back_with_the_class_a_count_and_one_point(self) -> None:
        loose = (render_check.FIXTURES / "gsai01" / "neg_loose.py.txt").read_text(encoding="utf-8").split("def fallback")[0]
        h = RenderHarness(self, [reply_py("import os\n" + G_CERT_ONLY), reply_py(loose), reply_py(G_CERT_ONLY)])
        self.assertEqual(h.run(), 0)
        (line,) = h.lines()
        self.assertEqual([r["stage"] for r in line["rounds"]], ["py_admission", "diff", None])
        self.assertEqual((line["outcome"], line["rounds_used"]), ("accepted", 2))
        first, second = h.calls[1]["messages"][-1]["content"], h.calls[2]["messages"][-1]["content"]
        self.assertIn("refused at the stage `py_admission`", first)
        self.assertIn("rule 1", first)
        self.assertIn("your `cert` returns True where Lean's returns False", second)
        self.assertIn("for example at x = ", second)
        # two repair rounds and no more: a third refusal ends the attempt
        h = RenderHarness(self, [reply_py(loose), reply_py(loose), reply_py(loose)])
        self.assertEqual(h.run(), 0)
        (line,) = h.lines()
        self.assertEqual((line["outcome"], line["rejection_reason"], len(h.calls)), ("rejected", "diff", 3))
        self.assertFalse(CASE.rendering_path("V001").exists())
        self.assertEqual(render.ROUNDS, 2)

    @needs_rendering_child
    def test_no_call_is_made_that_could_pass_a_budget_or_a_ceiling(self) -> None:
        """Before each call the loop reserves the estimated input plus the reply cap, and makes no
        call whose reserve the budget cannot hold. The input is estimated, not bounded, so this is
        not a guarantee that a budget is never passed: a call whose real input exceeds the estimate
        can pass it. The variants' loop, which reserved nothing, could pass one by a single call."""
        prompt = render.build_prompt(CASE, "V001", "E")
        first = render.first_call_estimate(prompt["system"], prompt["user"]) + render.REPLY_CAP
        h = RenderHarness(self, [reply_py(G_CERT_ONLY)])
        self.assertEqual(h.run(token_budget=first - 1), 3)          # one token short of the reserve: no call at all
        self.assertEqual(len(h.calls), 0)
        (line,) = h.lines()
        self.assertEqual((line["rejection_reason"], line["input_tokens"]), ("token_cap", None))
        h = RenderHarness(self, [reply_py(G_CERT_ONLY)])
        self.assertEqual(h.run(token_budget=first), 0)              # exactly the reserve: the call is made
        self.assertEqual(len(h.calls), 1)
        # a second call is reserved from what the first really used, plus the new message, plus the cap
        loose = (render_check.FIXTURES / "gsai01" / "neg_loose.py.txt").read_text(encoding="utf-8").split("def fallback")[0]
        h = RenderHarness(self, [reply_py(loose, tokens=(20000, 3000)), reply_py(G_CERT_ONLY)])
        self.assertEqual(h.run(token_budget=23000 + 23000 + render.REPLY_CAP), 3)       # not enough for the repair call
        self.assertEqual(len(h.calls), 1)
        (line,) = h.lines()
        self.assertEqual(([r["reason"] for r in line["rounds"]], line["input_tokens"] + line["output_tokens"]), (["diff", "token_cap"], 23000))
        self.assertLessEqual(line["input_tokens"] + line["output_tokens"], 23000 + 23000 + render.REPLY_CAP)
        # the ceilings count both logs: the variants' calls and the renderings'
        common.append_jsonl(common.ATTEMPTS, {"case": "gsai-01", "input_tokens": 3_990_000, "output_tokens": 0})
        self.assertEqual(common.tokens_logged("gsai-01"), 3_990_000 + 23000)
        h2 = RenderHarness(self, [reply_py(G_CERT_ONLY)])
        common.append_jsonl(common.ATTEMPTS, {"case": "fusion-01", "input_tokens": 3_990_000, "output_tokens": 0})
        self.assertEqual(h2.run(), 3)
        self.assertEqual(len(h2.calls), 0)
        self.assertIn("the whole log's ceiling", h2.lines()[0]["rounds"][0]["errors"][0])
        self.assertIsNone(render.cap_reached(10, 10, 10, 100, 100, 90))
        self.assertIn("the case's ceiling", render.cap_reached(10, 11, 10, 100, 100, 90))
        self.assertIn("this run's budget", render.cap_reached(10, 10, 11, 100, 100, 90))
        self.assertEqual((render.REPLY_CAP, render.RUN_TOKEN_BUDGET, render.ATTEMPTS_PER_VARIANT), (16000, 400000, 2))

    @needs_rendering_child
    def test_a_run_stops_on_an_api_error_and_on_two_cut_offs_in_a_row(self) -> None:
        h = RenderHarness(self, [llm.LlmError("the API could not be reached, or its reply was not JSON")])
        self.assertEqual(h.run(attempts=3, variant=None), 3)
        self.assertEqual((len(h.calls), h.lines()[0]["rejection_reason"]), (1, "api_error"))      # not retried
        cut = {"model": "claude-fable-5-1", "stop_reason": "max_tokens", "content": [{"type": "thinking", "thinking": ""}],
               "usage": {"input_tokens": 20000, "output_tokens": 16000}}
        h = RenderHarness(self, [cut, cut, reply_py(G_CERT_ONLY)])
        self.assertEqual(h.run(attempts=3, variant=None), 3)
        self.assertEqual(len(h.calls), 2)
        self.assertIn("last two rendering attempts ended with the reply cut off at the reply cap of 16000", h.out.getvalue())
        self.assertEqual([e["rejection_reason"] for e in h.lines()], ["unparseable_reply", "unparseable_reply"])
        # The rule holds across starts: the log decides, so a new run makes no call and logs nothing.
        self.assertTrue(render.two_cut_offs(CASE))
        self.assertEqual(h.run(attempts=3, variant=None), 3)
        self.assertEqual(h.run(variant="V003"), 3)
        self.assertEqual((len(h.calls), len(h.lines())), (2, 2))
        self.assertIn("no call is made", h.out.getvalue())
        # It is the cap now in force that counts: under another cap the two lines stop nothing.
        with mock.patch.object(render, "REPLY_CAP", 32000):
            self.assertFalse(render.two_cut_offs(CASE))
            self.assertEqual(h.run(attempts=1, variant=None), 0)
        self.assertEqual((len(h.calls), h.calls[-1]["max_output_tokens"], h.lines()[-1]["outcome"]), (3, 32000, "accepted"))
        self.assertFalse(render.two_cut_offs(CASE))      # the last line is not a cut-off
        # one cut-off, or two with another attempt between them, stops nothing
        h = RenderHarness(self, [cut, reply_py(G_CERT_ONLY), cut, reply_py(G_CERT_ONLY)])
        self.assertEqual(h.run(attempts=1, variant="V001"), 0)
        self.assertEqual(h.run(attempts=1, variant="V001"), 0)
        self.assertEqual(h.run(attempts=1, variant="V002"), 0)
        self.assertFalse(render.two_cut_offs(CASE))
        self.assertEqual([cut_off for cut_off in map(render.cut_off, h.lines())], [True, False, True])

    @needs_rendering_child
    def test_a_failure_of_the_judging_after_a_call_is_logged_with_the_calls_tokens(self) -> None:
        """Once a call has been made it is in the log, whatever fails afterwards: the attempt ends
        with `pipeline_error`, which stops the run, and nothing is accepted."""
        def broken(*args, **kwargs):
            raise RuntimeError("the check fell over")

        h = RenderHarness(self, [reply_py(G_CERT_ONLY, tokens=(20000, 3000)), reply_py(G_CERT_ONLY)])
        h.check = broken
        self.assertEqual(h.run(attempts=2, variant=None), 3)
        (line,) = h.lines()
        self.assertEqual((line["outcome"], line["rejection_reason"], line["rounds"][0]["stage"], line["input_tokens"], line["output_tokens"]),
                         ("rejected", "pipeline_error", "pipeline", 20000, 3000))
        self.assertIn("RuntimeError: the check fell over", line["rounds"][0]["errors"][0])
        self.assertEqual((len(h.calls), len(line["rounds"])), (1, 1))                 # one call, one round, and the run stopped
        self.assertIsNotNone(line["rounds"][0]["reply_sha256"])
        self.assertFalse(CASE.rendering_path("V001").exists())
        self.assertIn("STOPPED: pipeline_error", h.out.getvalue())
        # the same when writing the accepted rendering fails: no second entry for the one call
        h = RenderHarness(self, [reply_py(G_CERT_ONLY, tokens=(20000, 3000))])
        with mock.patch.object(render, "accept", side_effect=OSError("disk full")):
            self.assertEqual(h.run(), 3)
        (line,) = h.lines()
        self.assertEqual((line["outcome"], line["rejection_reason"], len(line["rounds"]), line["input_tokens"] + line["output_tokens"],
                          line["rendering_sha256"]), ("rejected", "pipeline_error", 1, 23000, None))
        # a reply that is not an object, and an error message that would hold the key
        h = RenderHarness(self, [["not", "an", "object"]])
        self.assertEqual(h.run(), 3)
        self.assertEqual((h.lines()[0]["rejection_reason"], h.lines()[0]["input_tokens"]), ("pipeline_error", None))

        def leaky(*args, **kwargs):
            raise RuntimeError(f"header x-api-key: {SENTINEL_KEY}")

        h = RenderHarness(self, [reply_py(G_CERT_ONLY)])
        h.check = leaky
        self.assertEqual(h.run(), 3)
        text = (h.tmp / "render_attempts.jsonl").read_text(encoding="utf-8")
        self.assertNotIn(SENTINEL_KEY, text + h.out.getvalue())
        self.assertIn("the message is withheld", text)

    @needs_rendering_child
    def test_a_run_budget_may_be_lowered_and_not_raised(self) -> None:
        """RUN_TOKEN_BUDGET is the most a run may use. `--token-budget` lowers it; a larger number is
        refused before the key is read or a call is made."""
        for bad in (render.RUN_TOKEN_BUDGET + 1, 4_000_000, 0, -1):
            h = RenderHarness(self, [reply_py(G_CERT_ONLY)])
            with self.subTest(budget=bad), self.assertRaisesRegex(render.RenderError, "--token-budget"):
                h.run(token_budget=bad)
            self.assertEqual((len(h.calls), h.lines()), (0, []))
        h = RenderHarness(self, [reply_py(G_CERT_ONLY)])
        self.assertEqual(h.run(token_budget=render.RUN_TOKEN_BUDGET), 0)
        self.assertEqual(len(h.calls), 1)
        # from the command line: exit 1 and a line that says why, nothing else done
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(render.main(["run", "--case", "gsai01", "--token-budget", str(render.RUN_TOKEN_BUDGET + 1)]), 1)
        self.assertIn("is not between 1 and 400000", out.getvalue())
        # a variant gets two attempts and no third
        h = RenderHarness(self, [])
        for n in (1, 2):
            common.append_jsonl(common.RENDER_ATTEMPTS, {"case": "gsai-01", "variant_id": "V001", "attempt_id": f"gsai01-R-V001-0{n}"})
        self.assertNotIn("V001", [v for v, _ in render.pending(CASE, None)])
        with self.assertRaisesRegex(render.RenderError, "attempt left"):
            render.pending(CASE, "V001")

    def test_extract_module_and_transcripts_folder(self) -> None:
        o, c = render.PY_OPEN, render.PY_CLOSE
        self.assertEqual(render.extract_module(f"x\n{o}\nA\n{c}\ny"), ("A\n", None))
        self.assertEqual(render.extract_module(f"{o}\n```python\nA\n```\n{c}"), ("A\n", None))
        for bad in ("none", f"{o}\nA", f"{o}\n{c}", f"{o}\nA\n{c}{o}\nB\n{c}"):
            self.assertIsNone(render.extract_module(bad)[0])
        with self.assertRaisesRegex(render.RenderError, "not kept in the repository"):
            render.transcripts_dir(ROOT / "tools")


class RenderingMetricsTests(unittest.TestCase):
    def bundle(self, test_tmp: pathlib.Path):
        """The hand-made case with one accepted rendering, of its Tier E variant V001, written by
        the loop's own `accept` into temp folders."""
        case, inp = m_bundle()
        diff = g_diff({v: r["tier"] for v, r in inp.receipts.items()})
        result = render_check.check_rendering(G_CERT_ONLY, case, "E", "V001", diff)
        prompt = {"prompt_id": "render_gsai01", "sha256": "a" * 64}
        source = inp.sources["V001"]
        render.accept(case, "V001", "E", G_CERT_ONLY, diff, result, "gsai01-R-V001-01", "claude-fable-5-1", prompt, 0, "c" * 64,
                      common.sha256_file(case.diff_export), source)
        line = {k: None for k in common.RENDER_ATTEMPT_KEYS}
        line.update({"schema": common.RENDER_ATTEMPT_SCHEMA, "attempt_id": "gsai01-R-V001-01", "case": case.case_id, "variant_id": "V001",
                     "tier": "E", "source": "api", "model": "claude-fable-5-1", "prompt_id": "render_gsai01", "prompt_sha256": "a" * 64,
                     "shown": [], "export_sha256": common.sha256_file(case.diff_export), "variant_source_sha256": source,
                     "max_output_tokens": 16000, "rounds_used": 0, "input_tokens": 20000, "output_tokens": 3000, "outcome": "accepted",
                     "rendering_sha256": common.sha256_text(G_CERT_ONLY), "transcript_sha256": "c" * 64, "seconds": 9.0,
                     "rounds": [{"reply_sha256": "e" * 64, "stage": None, "reason": None, "errors": [], "input_tokens": 20000,
                                 "output_tokens": 3000, "stop_reason": "end_turn", "seconds": 9.0}]})
        inp.render_log = [line]
        inp.render_receipts = {"V001": json.loads((case.render_receipts / "V001.json").read_text(encoding="utf-8"))}
        inp.renderings = {"V001": case.rendering_path("V001").read_text(encoding="utf-8")}
        inp.reference_rendering = G_REFERENCE
        inp.diff = diff
        return case, inp

    def setUp(self) -> None:
        self.tmp = pathlib.Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.enterContext(mock.patch.object(common.Case, "renderings", property(lambda c: self.tmp / "renderings" / c.key)))
        self.enterContext(mock.patch.object(common.Case, "render_receipts", property(lambda c: self.tmp / "render_receipts" / c.key)))
        (self.tmp / "renderings" / "gsai01").mkdir(parents=True)
        (self.tmp / "renderings" / "gsai01" / "reference.py").write_text(G_REFERENCE, encoding="utf-8")

    def test_no_rendering_yet(self) -> None:
        case, inp = m_bundle()
        r = metrics.case_metrics(case, inp)["renderings"]
        self.assertEqual((r["accepted_variants"], r["rendered"], r["variants"], r["grid"], r["reply_cap"]), (4, 0, [], None, 16000))
        self.assertEqual(r["attempts"]["attempted"], 0)
        self.assertEqual(set(r["attempts"]["rejection_reasons"]), set(common.RENDER_REASONS))
        self.assertIs(r["h2_py"]["gates_acceptance"], False)
        self.assertEqual(metrics.rendering_problems(case, inp), [])
        # the variants' numbers do not depend on the renderings: the object is the same without the key
        with_key = metrics.case_metrics(case, inp)
        no_export = metrics.case_metrics(dataclasses.replace(case, diff_export=None), inp)
        self.assertNotIn("renderings", no_export)
        self.assertEqual({k: v for k, v in with_key.items() if k != "renderings"}, no_export)

    @needs_rendering_child
    def test_an_accepted_rendering_is_reported_and_rechecked(self) -> None:
        case, inp = self.bundle(self.tmp)
        self.assertEqual(metrics.rendering_problems(case, inp), [])
        r = metrics.case_metrics(case, inp)["renderings"]
        self.assertEqual((r["rendered"], r["provenance"], r["attempts"]["accepted"], r["attempts"]["tokens"]),
                         (1, {"llm": 1, "extracted": 0}, 1, {"input": 20000, "output": 3000}))
        (row,) = r["variants"]
        self.assertEqual((row["variant_id"], row["tier"], row["attempt_id"], row["points"]), ("V001", "E", "gsai01-R-V001-01", len(inp.diff["points"])))
        self.assertGreater(row["h2_py"]["vs_reference"], 0.0)       # the reference rendering also has a fallback
        self.assertEqual(r["grid"]["points"], len(inp.diff["points"]))
        block = metrics.results_block({"log": {"tokens": {"input": 0, "output": 0, "cap": 1}}, "cases": {"gsai-01": metrics.case_metrics(case, inp)},
                                       "provenance": {}})
        self.assertIn("#### Python renderings (`renderings`)", block)
        self.assertIn("- 1 of the 4 accepted variants have a Python rendering", block)
        self.assertIn("| `V001` | E | `gsai01-R-V001-01` | the model | 0 |", block)
        self.assertIn("That is evidence from a comparison, not a proof.", block)

    @needs_rendering_child
    def test_check_fails_on_a_changed_rendering_a_stray_file_and_a_wrong_one(self) -> None:
        def problems(mutate) -> list[str]:
            case, inp = self.bundle(self.tmp)
            mutate(case, inp)
            return metrics.rendering_problems(case, inp)

        def has(mutate, fragment: str) -> None:
            found = problems(mutate)
            self.assertTrue(any(fragment in p for p in found), f"no problem holds {fragment!r}: {found}")

        loose = (render_check.FIXTURES / "gsai01" / "neg_loose.py.txt").read_text(encoding="utf-8").split("def fallback")[0]
        has(lambda c, i: i.renderings.__setitem__("V001", loose), "rendering_sha256 is not the file's")
        has(lambda c, i: i.renderings.__setitem__("V001", loose), "diff: not every point agrees with Lean")      # and it is run again
        has(lambda c, i: i.renderings.__setitem__("V004", G_CERT_ONLY), "do not match")
        has(lambda c, i: i.render_receipts.pop("V001"), "do not match")
        has(lambda c, i: i.sources.__setitem__("V001", "f" * 64), "variant_source_sha256 is not the variant module's")
        has(lambda c, i: i.render_receipts["V001"].__setitem__("export_sha256", "0" * 64), "the exporter changed")
        has(lambda c, i: i.render_receipts["V001"].__setitem__("provenance", "hand"), "not a rendering receipt of V001")
        has(lambda c, i: i.render_log.clear(), "has no accepted attempt")
        has(lambda c, i: i.render_log[0].__setitem__("attempt_id", "gsai01-R-V001-02"), "expected the attempt id gsai01-R-V001-01")
        has(lambda c, i: i.render_log[0].__setitem__("max_output_tokens", 32000), "rendering reply cap of 16000")
        has(lambda c, i: i.render_log[0].pop("note"), "not a formal-variants-render-attempt/1 line")
        has(lambda c, i: setattr(i, "diff", None), "no diff export to check the rendering against")
        has(lambda c, i: i.render_receipts["V001"].__setitem__("tier", "P"), "is not an accepted Tier P variant")
        self.assertTrue(any("problem" in p or "renderings" in p or "render" in p for p in problems(lambda c, i: i.renderings.__setitem__("V004", loose))))
        # through check_problems, so `metrics.py --check` reports it
        case, inp = self.bundle(self.tmp)
        inp.renderings["V001"] = loose
        self.assertTrue(any("not every point agrees with Lean" in p for p in metrics.check_problems(case, inp)))

    @needs_rendering_child
    def test_the_logs_totals_count_every_call(self) -> None:
        case, inp = self.bundle(self.tmp)
        obj = metrics.all_metrics({"gsai01": inp})
        self.assertEqual(obj["log"]["rendering_tokens"], {"input": 20000, "output": 3000})
        self.assertEqual(obj["log"]["all_calls"]["input"], obj["log"]["tokens"]["input"] + 20000)
        self.assertEqual(obj["log"]["all_calls"]["cap"], 4_000_000)
        for key in ("renderings.attempts", "renderings.variants", "renderings.h2_py", "renderings.grid", "renderings.reference"):
            self.assertIn(f"cases.gsai-01.{key}", obj["provenance"])
        block = metrics.results_block(obj)
        self.assertIn("Every API call, the variants' and the renderings' together", block)


# ---------------------------------------------------------------------------------------------
# The mutation operators and H3 (stretch item 3). No Lean and no API: Lean's answers are the small
# hand-made export of the rendering tests, and a mutant is run only by render_check's child.

G_NOT = """def cert(x, u):
    return not (u < -20 or 20 < u or (x + u - 5 - 100) * 2 < x - 100)


def fallback(x):
    return 5
"""                                     # the reference's certificate, written with a `not`
G_RAISE = """def cert(x, u):
    if u < -20 or 20 < u:
        raise ValueError("outside the box")
    return (x + u - 5 - 100) * 2 >= x - 100
"""                                     # hand-written, and outside the renderings' subset: it has a `raise`
G_PLAIN = """def cert(x, u):
    return -20 <= u and u <= 20 and x + 2 * u >= 110
"""                                     # the reference's certificate again, with the barrier worked out


class MutateTests(unittest.TestCase):
    def run_all(self, text: str, operator, tier: str = "P") -> list[tuple]:
        """Every mutant one operator makes of a rendering, with its row: admitted, run by the
        check's child on the small export, and compared with Lean's answers there."""
        diff = g_diff()
        return [(m, mutate.run_mutant(m.text, CASE, tier, "reference", diff)) for m in mutate.mutants(text, (operator,))]

    def test_the_five_operators_are_node_transformers_in_the_designs_order(self) -> None:
        self.assertEqual(mutate.OPERATOR_NAMES, ("RAISE_DEL", "CMP_ROR", "BINOP", "BOOLOP", "NOT_DEL"))
        for cls in mutate.OPERATORS:
            self.assertTrue(issubclass(cls, ast.NodeTransformer), cls.name)
        self.assertEqual(set(mutate.OPERATOR_TEXT), set(mutate.OPERATOR_NAMES))

    @needs_rendering_child
    def test_cmp_ror_makes_all_five_other_comparisons_and_each_mutant_is_detected(self) -> None:
        rows = self.run_all(G_REFERENCE, mutate.CmpRor)
        self.assertEqual(len(rows), 15)                                    # three comparison operators, five targets each
        self.assertEqual([m.change for m, _ in rows[:5]], ["<= to <", "<= to >", "<= to >=", "<= to ==", "<= to !="])
        self.assertEqual({m.change for m, _ in rows[10:]}, {">= to <", ">= to <=", ">= to >", ">= to ==", ">= to !="})
        for m, row in rows:
            with self.subTest(change=m.change, site=m.site):
                self.assertEqual(row["status"], "ran")                     # every target is inside the admitted subset
                self.assertGreater(row["errors"], 0)                       # detected: Lean disagrees somewhere on the grid
        # a chained comparison's operators are changed one at a time
        chained = mutate.mutants("def cert(x, u):\n    return -20 <= u <= 20\n", (mutate.CmpRor,))
        self.assertEqual(len(chained), 10)
        self.assertIn("return -20 < u <= 20", chained[0].text)
        self.assertIn("return -20 <= u < 20", chained[5].text)

    @needs_rendering_child
    def test_binop_swaps_each_arithmetic_operator_for_its_counterpart_and_each_mutant_is_detected(self) -> None:
        rows = self.run_all(G_REFERENCE, mutate.BinOp)
        self.assertEqual(sorted(m.change for m, _ in rows), ["* to //", "* to //", "+ to -", "- to +", "- to +", "- to +"])
        for m, row in rows:
            with self.subTest(change=m.change, site=m.site):
                self.assertEqual(row["status"], "ran")
                self.assertGreater(row["errors"], 0)
        table = {m.change for m in mutate.mutants("def f(a, b):\n    return (a + b, a - b, a * b, a // b, a % b)\n", (mutate.BinOp,))}
        self.assertEqual(table, {"+ to -", "- to +", "* to //", "// to *", "% to //"})

    @needs_rendering_child
    def test_boolop_swaps_and_with_or_and_each_mutant_is_detected(self) -> None:
        rows = self.run_all(G_REFERENCE, mutate.BoolOp)
        self.assertEqual([m.change for m, _ in rows], ["and to or", "and to or"])
        self.assertTrue(all(row["status"] == "ran" and row["errors"] > 0 for _, row in rows))
        (back,) = self.run_all(G_NOT, mutate.BoolOp)
        self.assertEqual((back[0].change, back[1]["status"]), ("or to and", "ran"))
        self.assertGreater(back[1]["errors"], 0)

    @needs_rendering_child
    def test_not_del_removes_a_not_and_its_mutant_is_detected(self) -> None:
        self.assertEqual(mutate.mutants(G_REFERENCE, (mutate.NotDel,)), [])        # the reference has no `not`
        ((m, row),) = self.run_all(G_NOT, mutate.NotDel)
        self.assertEqual(m.change, "not deleted")
        self.assertNotIn("not ", m.text)
        self.assertEqual((row["status"], row["errors"]), ("ran", len(g_diff()["points"])))      # the certificate is negated everywhere

    def test_raise_del_fires_on_a_raise_and_has_nothing_to_work_on_in_a_rendering(self) -> None:
        """The renderings' subset has no `raise` (pyadmit rule 4), so RAISE_DEL makes no mutant of any
        rendering. On hand-written Python with a `raise` it fires; that mutant is outside the subset,
        is refused by admission and is counted apart, never run by the check."""
        (m,) = mutate.mutants(G_RAISE, (mutate.RaiseDel,))
        self.assertEqual((m.operator, m.change, m.line), ("RAISE_DEL", "raise to pass", 3))
        self.assertNotIn("raise", m.text)
        self.assertIn("pass", m.text)
        # detected: the hand-written original refuses a proposal outside the box and the mutant answers it.
        # Both texts are this test's own, so the test may run them; a rendering's mutant never is run here.
        before, after = {}, {}
        exec(compile(G_RAISE, "<test>", "exec"), before)
        exec(compile(m.text, "<test>", "exec"), after)
        with self.assertRaises(ValueError):
            before["cert"](150, 21)
        self.assertIs(after["cert"](150, 21), True)
        row = mutate.run_mutant(m.text, CASE, "E", "reference", g_diff())
        self.assertEqual((row["status"], row["errors"]), ("not_admitted", None))
        for c in (CASE, FUSION):                                                   # nothing to delete in any committed rendering
            for path in sorted(c.renderings.glob("*.py")):
                self.assertEqual(mutate.mutants(path.read_text(encoding="utf-8"), (mutate.RaiseDel,)), [], path.name)

    def test_a_mutant_changes_one_site_and_the_walk_alone_changes_nothing(self) -> None:
        plain = ast.unparse(ast.parse(G_REFERENCE)) + "\n"
        for cls in mutate.OPERATORS:
            counter = cls()
            self.assertEqual(ast.unparse(counter.visit(ast.parse(G_REFERENCE))) + "\n", plain)      # counting changes nothing
        all_mutants = mutate.mutants(G_REFERENCE)
        self.assertEqual(len(all_mutants), 15 + 6 + 2)
        self.assertEqual(len({m.text for m in all_mutants}), len(all_mutants))
        for m in all_mutants:
            changed = [(a, b) for a, b in zip(plain.split("\n"), m.text.split("\n")) if a != b]
            self.assertEqual(len(changed), 1, m)                                       # one line differs
            self.assertEqual(len(plain.split("\n")), len(m.text.split("\n")))
        self.assertEqual([m.site for m in all_mutants if m.operator == "BINOP"], list(range(6)))

    @needs_rendering_child
    def test_error_set_is_the_points_the_check_does_not_call_agree(self) -> None:
        diff = g_diff()
        lean = diff["targets"]["reference"]
        texts = [G_REFERENCE, G_NOT] + [m.text for m in mutate.mutants(G_REFERENCE)]
        texts += [(render_check.FIXTURES / "gsai01" / f"{name}.py.txt").read_text(encoding="utf-8")
                  for name in ("neg_fallback", "neg_nonbool", "neg_raises", "neg_loose", "neg_strict", "neg_far_only")]
        texts.append(G_CERT_ONLY + "\n\ndef fallback(x):\n    return (5, 5)\n")       # a fallback of the wrong shape
        texts.append(G_CERT_ONLY + "\n\ndef fallback(x):\n    return 5 // (x - 99)\n")     # a fallback that raises at one state
        seen = set()
        for text in texts:
            answer, error = render_check.run_rendering(text, CASE, "P", diff["points"])
            self.assertIsNone(error)
            result = render_check.classify(CASE, "P", lean, diff["points"], answer)
            e = mutate.error_set(CASE, "P", lean, diff["points"], answer)
            self.assertEqual(len(e), result["records"] - result["classes"].get("AGREE", 0))
            self.assertEqual(e, sorted(set(e)))
            if e:
                self.assertEqual(e[0], min(example[0] for example in result["examples"].values()))
            seen |= {cls.split(":")[0] for cls in result["classes"]}
        self.assertEqual(seen, {"AGREE", "PY_PASSES_LEAN_FALLS_BACK", "PY_FALLS_BACK_LEAN_PASSES", "OUTPUT_MISMATCH", "PY_ERROR"})
        self.assertEqual(mutate.error_set(CASE, "P", lean, diff["points"], render_check.run_rendering(G_REFERENCE, CASE, "P", diff["points"])[0]), [])
        self.assertEqual(mutate.digest([1, 2]), mutate.digest([1, 2]))
        self.assertNotEqual(mutate.digest([1, 2]), mutate.digest([12]))

    @needs_rendering_child
    def test_h3_on_a_hand_made_population(self) -> None:
        diff = g_diff({"V001": "E", "V002": "E", "V003": "E", "V004": "P", "V005": "P", "V006": "P"})
        n = len(diff["points"])
        # Tier E: two renderings with the same text, so every mutant of one has its twin in the other
        got = mutate.case_h3(CASE, diff, {"V001": ("E", G_CERT_ONLY), "V002": ("E", G_CERT_ONLY)}, parallel=False)
        e = got["tiers"]["E"]
        self.assertEqual((e["renderings"], e["generated"], e["behavior_changing"]), (["V001", "V002"], 46, 46))
        self.assertEqual((e["transfer_to_none"], e["h3"], e["h3_with_dead_on_arrival"]), (0, 0.0, 0.0))
        self.assertTrue(all(row["transfers_to"] == ["V002"] for row in got["renderings"]["V001"]["mutants"]))
        self.assertEqual((got["tiers"]["P"]["generated"], got["tiers"]["P"]["h3"]), (0, None))
        # one rendering alone has no other rendering to transfer to: H3 is null, not 1
        alone = mutate.case_h3(CASE, diff, {"V004": ("P", G_REFERENCE)}, parallel=False)
        self.assertEqual((alone["tiers"]["P"]["h3"], alone["tiers"]["P"]["transfer_to_none"], alone["renderings"]["V004"]["h3"]), (None, None, None))
        self.assertEqual(alone["tiers"]["P"]["behavior_changing"], 23)
        # Tier P: the reference and the same certificate written with a `not`; tiers are counted apart
        got = mutate.case_h3(CASE, diff, {"V003": ("E", G_PLAIN), "V004": ("P", G_REFERENCE), "V005": ("P", G_NOT)}, parallel=False)
        self.assertEqual(got["renderings"]["V003"]["others_of_its_tier"], [])
        self.assertIsNone(got["tiers"]["E"]["h3"])
        p = got["tiers"]["P"]
        v4, v5 = got["renderings"]["V004"], got["renderings"]["V005"]
        first = v4["mutants"][0]                                    # `-20 <= u` to `-20 < u`: wrong at the one point with u = -20 that passes
        self.assertEqual((first["change"], first["errors"], first["transfers_to"]), ("<= to <", 1, ["V005"]))
        negated = [row for row in v5["mutants"] if row["operator"] == "NOT_DEL"]
        self.assertEqual([(row["errors"], row["dead_on_arrival"], row["transfers_to"]) for row in negated], [(n, True, [])])
        self.assertEqual((p["dead_on_arrival"], v4["dead_on_arrival"], v5["dead_on_arrival"]), (1, 0, 1))
        # the tier's counts are the sums of its renderings', and the two fractions differ by the dead-on-arrival mutant
        for key in ("generated", "behavior_changing", "transfer_to_none", "transfer_to_none_without_dead_on_arrival"):
            self.assertEqual(p[key], v4[key] + v5[key], key)
        self.assertEqual(p["transfer_to_none"], p["transfer_to_none_without_dead_on_arrival"] + 1)
        live = p["behavior_changing"] - p["dead_on_arrival"]
        self.assertEqual(p["h3"], round(p["transfer_to_none_without_dead_on_arrival"] / live, 6))
        self.assertEqual(p["h3_with_dead_on_arrival"], round(p["transfer_to_none"] / p["behavior_changing"], 6))
        self.assertEqual(mutate.DEAD_ON_ARRIVAL, (9, 10))
        # in parallel the rows are the same
        again = mutate.case_h3(CASE, diff, {"V003": ("E", G_PLAIN), "V004": ("P", G_REFERENCE), "V005": ("P", G_NOT)})
        self.assertEqual(again, got)
        # a rendering that does not agree with Lean is not mutated
        with self.assertRaisesRegex(mutate.MutateError, "does not agree with Lean"):
            mutate.case_h3(CASE, diff, {"V004": ("P", G_NOT.replace("20 < u", "21 < u"))}, parallel=False)

    def test_a_mutant_is_admitted_and_run_only_by_the_checks_child(self) -> None:
        source = (VARIANTS / "mutate.py").read_text(encoding="utf-8")
        for forbidden in ("exec(", "eval(", "compile(", "import_module", "__import__", "runpy"):
            self.assertNotIn(forbidden, source)
        self.assertIn("pyadmit.admitted_tree(text, c, tier)", source)
        self.assertIn("render_check.run_rendering(text, c, tier, diff[\"points\"])", source)
        row = mutate.run_mutant("import os\n" + G_REFERENCE, CASE, "P", "reference", g_diff())
        self.assertEqual(row["status"], "not_admitted")
        slow = G_CERT_ONLY + "\n\ndef fallback(x):\n    return 5\n"
        with mock.patch.object(render_check, "run_rendering", return_value=(None, "timeout: the rendering did not answer within 1 s")):
            self.assertEqual(mutate.run_mutant(slow, CASE, "P", "reference", g_diff())["status"], "no_answer")

    def test_the_committed_h3_file_is_about_the_committed_renderings(self) -> None:
        h3 = json.loads(common.H3_FILE.read_text(encoding="utf-8"))
        self.assertEqual((h3["schema"], h3["definition"], h3["operators"]), (common.H3_SCHEMA, mutate.DEFINITION, mutate.OPERATOR_TEXT))
        for c in (CASE, FUSION):
            case = h3["cases"][c.case_id]
            tiers = dict(emit.accepted(c))
            self.assertEqual(sorted(case["renderings"]), render_check.rendered(c))
            for vid, r in case["renderings"].items():
                text = c.rendering_path(vid).read_text(encoding="utf-8")
                self.assertEqual((r["tier"], r["rendering_sha256"]), (tiers[vid], common.sha256_text(text)))
                made = mutate.mutants(text)                        # the mutants are those the operators make of the file as it is
                self.assertEqual([(m.operator, m.site, m.line, m.change) for m in made],
                                 [(row["operator"], row["site"], row["line"], row["change"]) for row in r["mutants"]])
                self.assertEqual(r["by_operator"]["RAISE_DEL"]["generated"], 0)
                self.assertEqual(r, {**r, **mutate.counts(r["mutants"], bool(r["others_of_its_tier"]))})
            for tier, t in case["tiers"].items():
                rows = [row for vid in t["renderings"] for row in case["renderings"][vid]["mutants"]]
                self.assertEqual({k: t[k] for k in mutate.counts(rows, True)}, mutate.counts(rows, len(t["renderings"]) >= 2))
            m = json.loads((VARIANTS / "metrics.json").read_text(encoding="utf-8"))["cases"][c.case_id]["renderings"]["h3"]
            self.assertEqual((m["tier_e"]["h3"], m["tier_p"]["h3"]), (case["tiers"]["E"]["h3"], case["tiers"]["P"]["h3"]))
            self.assertEqual(m["file"], "tools/variants/h3.json")

    def test_metrics_holds_the_h3_file_to_the_renderings_as_they_are(self) -> None:
        case, inp = m_bundle()
        part, problems = metrics.read_h3(CASE, True)
        self.assertEqual(problems, [])
        renderings = {vid: CASE.rendering_path(vid).read_text(encoding="utf-8") for vid in render_check.rendered(CASE)}
        receipts = {vid: {"tier": tier} for vid, tier in emit.accepted(CASE)}
        inp = dataclasses.replace(inp, renderings=renderings, render_receipts=receipts, h3=part, h3_problems=[], diff=None)
        self.assertEqual(metrics.h3_problems(CASE, inp), [])
        summary = metrics.h3_summary(inp)
        self.assertNotIn("mutants", json.dumps(summary["renderings"]))                 # the rows stay in h3.json
        self.assertEqual(summary["tier_p"]["h3"], part["tiers"]["P"]["h3"])
        self.assertIn("| **H3**, without the dead on arrival |", "\n".join(metrics.h3_lines(summary, str)))
        changed = dataclasses.replace(inp, renderings={**renderings, "V001": renderings["V001"] + "\n"})
        self.assertIn("are not the committed ones", "\n".join(metrics.h3_problems(CASE, changed)))
        fewer = dataclasses.replace(inp, renderings={k: v for k, v in renderings.items() if k != "V008"})
        self.assertIn("are not the committed ones", "\n".join(metrics.h3_problems(CASE, fewer)))
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(common, "H3_FILE", pathlib.Path(tmp) / "h3.json"):
            self.assertEqual(metrics.read_h3(CASE, False), (None, []))
            self.assertIn("run `mutate.py write`", metrics.read_h3(CASE, True)[1][0])
            common.H3_FILE.write_text("{}", encoding="utf-8")
            self.assertIn("not an H3 file", metrics.read_h3(CASE, True)[1][0])
        self.assertEqual(metrics.h3_lines(None, str)[0], "- H3 has not been computed for this case (`renderings.h3` is null).")


if __name__ == "__main__":
    unittest.main()
