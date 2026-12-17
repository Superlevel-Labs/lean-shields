#!/usr/bin/env python3
"""Shared paths, the case table and small helpers for the variants pilot's tools (tools/variants/).

Every script here runs as `python3 -I -B`, stdlib only. `-I` keeps a script's own folder off
sys.path, so a sibling module is loaded by path (`load`), as tools/gen_metrics.py loads
tools/gen_axiom_report.py.

The case table (`CASES`) is the one place that names a pilot case's modules and files. A case key
(`gsai01`) is what the command lines take and what attempt ids start with; the case id (`gsai-01`)
is the repository's, used as the key in metrics.json. `case_keys()` gives the keys in the table's
order, the Required case first; the tools list cases in that order.
"""
from __future__ import annotations

import dataclasses
import hashlib
import importlib.util
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
VARIANTS = ROOT / "tools" / "variants"
LIBRARY = ROOT / "FormalVariants"
ATTEMPTS = VARIANTS / "attempts.jsonl"
METRICS = VARIANTS / "metrics.json"
# The log of the rendering attempts (stretch item 2): a file of its own, so that the variants' log
# is never touched. tools/variants/render.py appends to it; tools/variants/metrics.py reads it.
RENDER_ATTEMPTS = VARIANTS / "render_attempts.jsonl"
RENDER_ATTEMPT_SCHEMA = "formal-variants-render-attempt/1"
RENDER_ATTEMPT_KEYS = (
    "schema", "attempt_id", "case", "variant_id", "tier", "source", "started", "ended", "seconds", "model", "prompt_id",
    "prompt_sha256", "shown", "export_sha256", "variant_source_sha256", "max_output_tokens", "rounds", "rounds_used",
    "input_tokens", "output_tokens", "outcome", "rejection_reason", "rendering_sha256", "transcript_sha256", "note",
)
# Why a rendering attempt was rejected: the stages of the rendering check, then what arises in the
# loop around it.
RENDER_REASONS = ("py_admission", "timeout", "run", "diff", "unparseable_reply", "api_error", "token_cap", "pipeline_error")
RENDER_RECEIPT_SCHEMA = "formal-variants-rendering-receipt/1"
RENDER_RECEIPT_KEYS = (
    "schema", "variant_id", "case", "tier", "rendering", "rendering_sha256", "variant_source_sha256", "provenance",
    "attempt_id", "model", "prompt_id", "prompt_sha256", "rounds", "transcript_sha256", "export_sha256", "grid", "classes",
    "accepted_at",
)
RENDER_PROVENANCE = ("llm", "extracted")

# The attempt log's schema (tools/variants/generate.py writes it, tools/variants/metrics.py reads it).
ATTEMPT_SCHEMA = "formal-variants-attempt/1"
ATTEMPT_KEYS = (
    "schema", "attempt_id", "case", "tier", "source", "started", "ended", "seconds", "model", "prompt_id",
    "prompt_sha256", "shown", "calibration_sha256", "grid_sha256", "rounds", "rounds_used", "input_tokens",
    "output_tokens", "outcome", "rejection_reason", "variant_id", "assist", "human_assisted", "transcript_sha256",
    "note",
)
# A key a line may also have. `max_output_tokens` is the reply cap an API attempt was made under:
# the `max_tokens` of each of its requests, which bounds the model's thinking and its text
# together. Lines written before the cap became a setting of the case do not have the key; every
# one of them was made under REPLY_CAP (`reply_cap_of`).
OPTIONAL_ATTEMPT_KEYS = ("max_output_tokens",)
REPLY_CAP = 16_000
ROUND_KEYS = ("reply_sha256", "stage", "reason", "errors", "input_tokens", "output_tokens", "stop_reason", "seconds")
# The reply cap of a rendering call, for both cases: gsai-01's. A transliteration asks for less
# thinking than a new certificate with its proofs; if that turns out wrong the case's runs stop
# (its last two attempts cut off at this cap) and the cap is the project's owner's to change. And the attempts
# a variant gets.
RENDER_REPLY_CAP = REPLY_CAP
RENDER_ATTEMPTS_PER_VARIANT = 2
# The mutants of the renderings and the measure H3 (stretch item 3): written by
# tools/variants/mutate.py, which also recomputes it (`--check`); metrics.py reads its summary.
H3_FILE = VARIANTS / "h3.json"
H3_SCHEMA = "formal-variants-h3/1"
# Why an attempt was rejected. The first eight are the pipeline's stages; the rest arise in the
# loop around it. `pipeline_error` is the pipeline itself failing to run. `pass_floor` is the
# reason of a stage that only a case with a pass-set floor has (`Case.pass_floor`: fusion-01);
# `reasons_of` gives the reasons of one case.
REASONS = ("admission", "build", "harness", "axioms", "duplicate_h2", "h1_zero", "pass_floor", "timeout",
           "unparseable_reply", "api_error", "token_cap", "pipeline_error")
FLOOR_REASON = "pass_floor"
# The pass-set floor (the project's owner, 2026-11-10): a Tier P variant must pass at least this
# fraction, (numerator, denominator), of the number of grid points the reference passes. It is
# applied at acceptance only where the case table sets `Case.pass_floor`, which is fusion-01. It is
# also the fraction every case's Tier P variants are reported against in metrics.json.
HALF = (1, 2)
ASSIST = ("none", "session", "human")
# Set by the project's owner on 2026-11-09: input plus output tokens over the whole attempt log,
# every case together. A case may have a lower ceiling of its own (`Case.token_ceiling`), which
# sits inside this one. Each is raised only by the project's owner.
TOKEN_CEILING = 4_000_000
# What no gsai-01 prompt holds. Each case has its own list (`Case.not_shown`).
NOT_SHOWN = (
    "the H1 grid (tools/variants/H1Export.lean)",
    "the calibration set (FormalVariants/Gsai01/Calibration.lean) and its distances",
    "the H2-Lean threshold",
    "the fixtures under tools/variants/fixtures/",
)

# A variant's id: V001, V002, ... in acceptance order per case. V000 is reserved for the fixtures
# under tools/variants/fixtures/, which are never accepted.
VARIANT_ID_RE = re.compile(r"V[0-9]{3}")
# A Tier P variant's monitor module, generated beside it: V<nnn>Monitor.lean.
MONITOR_STEM_RE = re.compile(r"(V[0-9]{3})Monitor")
FIXTURE_ID = "V000"
TIERS = ("E", "P")


@dataclasses.dataclass(frozen=True)
class Case:
    key: str                      # command-line name and attempt-id prefix: gsai01
    case_id: str                  # the repository's case id: gsai-01
    namespace: str                # the Lean namespace the variants live under
    library_dir: pathlib.Path     # where accepted variant modules are committed
    imports: tuple[str, ...]      # the only modules a variant may import
    base_module: str              # the authored reference module
    reference_cert: str           # the reference certificate's full name
    calibration_module: str       # the authored cosmetic rewrites
    calibration_rewrites: tuple[tuple[str, str], ...]   # (name below the module's namespace, what it changes)
    registry: pathlib.Path        # generated: imports and lists of the accepted variants
    template: pathlib.Path        # authored: the harness blocks
    harness: pathlib.Path         # generated: the template applied to every accepted variant
    receipts: pathlib.Path        # one JSON receipt per accepted variant
    calibration: pathlib.Path     # the committed calibration distances and threshold
    h1_export: pathlib.Path       # authored: the H1 grid and the pass-set export
    # The admissible actions at the default parameters, by the H1 grid's axes: (axis, lowest,
    # highest). A pass set with a point outside them fails metrics.py --check.
    action_box: tuple[tuple[str, int, int], ...] = ()
    cert_type: str = "Int → Int → Bool"      # a certificate's type, as the registry writes it
    fallback_type: str = "Int → Int"         # a Tier P fallback's type, likewise
    registry_imports: tuple[str, ...] = ()   # what the registry imports besides the variants
    # The prompt templates under tools/variants/prompts/: the system prompt's file stem, and per
    # tier the stems a run may name, the first being the default.
    system_prompt: str = "system"
    prompts: dict[str, tuple[str, ...]] = dataclasses.field(default_factory=dict)
    not_shown: tuple[str, ...] = NOT_SHOWN   # what no prompt of the case holds
    # The reply caps the case's API attempts have been made under, in order: (cap, the attempt id
    # the cap applies from), the first with None for "from the first attempt". A cap is the
    # `max_tokens` of a request, the model's thinking and its text together. The last is the one in
    # force (`max_output_tokens`). `metrics.py --check` holds every log line to this order.
    reply_caps: tuple[tuple[int, str | None], ...] = ((REPLY_CAP, None),)
    # Python renderings (stretch item 2). The names of the state's and the action's integer
    # components, which are the parameters of a rendering's functions: `cert(*state, *action)` and,
    # for Tier P, `fallback(*state)`, which returns the action (an integer, or a tuple of them when
    # the action has several components). `diff_export` is the Lean tool that evaluates the
    # reference and every accepted variant on the rendering grid; `diff_source` the existing
    # differential exporter whose records for `diff_case` give that grid its second part.
    render_state: tuple[str, ...] = ()
    render_action: tuple[str, ...] = ()
    diff_export: pathlib.Path | None = None
    diff_source: pathlib.Path | None = None
    diff_case: str = ""
    # The pass-set floor, (numerator, denominator), when acceptance applies one: a Tier P candidate
    # that passes fewer than that fraction of the grid points the reference passes is refused at
    # the stage `pass_floor`. None: the case has no such stage (gsai-01, whose rule was fixed and
    # whose attempts were made before the floor existed).
    pass_floor: tuple[int, int] | None = None
    # The accepted variants aimed at, per tier, and the item of the design the aim belongs to:
    # the Required items R2 and R3, or a stretch item, whose shortfall is reported and fails nothing.
    targets: dict[str, int] = dataclasses.field(default_factory=dict)
    required: bool = True
    item: str = "R2"
    monitor_template: pathlib.Path | None = None   # authored: a Tier P variant's monitor module
    monitor_export: pathlib.Path | None = None     # authored: the Lean tool that computes each run
    monitors: pathlib.Path | None = None           # generated, committed: that tool's output
    # What the term dump must print for a monitor module's four theorems, with the variant's
    # namespace written {V} (so the module's own is {V}Monitor).
    monitor_obligations: tuple[str, ...] = ()
    # Input plus output tokens over this case's lines of the attempt log. Raised only by the project's owner.
    token_ceiling: int = TOKEN_CEILING
    # The files a prompt shows verbatim: (placeholder name in the prompt template, the part's name
    # in the attempt log, repository-relative path).
    prompt_context: tuple[tuple[str, str, str], ...] = ()
    # What the term dump must print for a variant's obligations, per tier, with the variant's
    # namespace written {V}: the stored types (and the value of `spec`) of the contract.
    obligations: dict[str, tuple[str, ...]] = dataclasses.field(default_factory=dict)

    def module(self, variant_id: str) -> str:
        return f"{self.namespace}.{variant_id}"

    def path(self, variant_id: str) -> pathlib.Path:
        return self.library_dir / f"{variant_id}.lean"

    def monitor_module(self, variant_id: str) -> str:
        return f"{self.namespace}.{variant_id}Monitor"

    def monitor_path(self, variant_id: str) -> pathlib.Path:
        return self.library_dir / f"{variant_id}Monitor.lean"

    @property
    def renderings(self) -> pathlib.Path:
        """Where the case's Python renderings are committed: v<nnn>.py per rendered variant, and the
        authored reference.py."""
        return VARIANTS / "renderings" / self.key

    def rendering_path(self, variant_id: str) -> pathlib.Path:
        return self.renderings / f"{variant_id.lower()}.py"

    @property
    def render_receipts(self) -> pathlib.Path:
        return VARIANTS / "render_receipts" / self.key

    @property
    def max_output_tokens(self) -> int:
        """The reply cap in force: the last of `reply_caps`. It is the default of
        `generate.py run --max-output-tokens` for the case."""
        return self.reply_caps[-1][0]


# The fusion-01 types and reference shield as tools/variants/VariantTerms.lean prints them.
_TORAX = "FormalFusion.ToraxCbfShield."
_FUSION01_TYPES = f"{_TORAX}ToraxState {_TORAX}ToraxActuator {_TORAX}ToraxDisturbance"
_FUSION01_REF = f"(FormalInstances.Fusion01.spec {_TORAX}defaultTokamak)"
_FUSION01_CERT = f"(@pi default {_TORAX}ToraxState (@pi default {_TORAX}ToraxActuator Bool))"

# The gsai-01 reference shield as tools/variants/VariantTerms.lean prints it.
_GSAI01_REF = "(FormalInstances.Gsai01.spec FormalSafeguardedAI.SimplexShield.standardWorld)"

# The reference's monitor decider at the default parameters, as VariantTerms.lean prints it.
_GSAI01_EXPLAIN = "(FormalInstances.Gsai01Monitor.explainB FormalSafeguardedAI.SimplexShield.standardWorld)"

CASES: dict[str, Case] = {
    "gsai01": Case(
        key="gsai01",
        case_id="gsai-01",
        namespace="FormalVariants.Gsai01",
        library_dir=LIBRARY / "Gsai01",
        imports=(
            "FormalCore.Shield",
            "FormalCore.Monitor",
            "FormalSafeguardedAI.SimplexShield",
            "FormalInstances.Gsai01",
            "FormalInstances.Gsai01Monitor",
        ),
        base_module="FormalVariants.Gsai01.Base",
        reference_cert="FormalVariants.Gsai01.refCert",
        calibration_module="FormalVariants.Gsai01.Calibration",
        calibration_rewrites=(
            ("c01", "an eta-expanded wrapper around certificateValid standardWorld"),
            ("c02", "the operands of && and of the conjunction commuted"),
            ("c03", "each a <= b written as not (b < a)"),
            ("c04", "subterms lifted into let"),
            ("c05", ">= written as <= with the sides swapped"),
            ("c06", "literals in place of the standardWorld fields"),
            ("c07", "the arithmetic re-associated: x + (u - d) for x + u - d"),
            ("c08", "decide (p and q) written as decide p && decide q"),
        ),
        registry=LIBRARY / "Gsai01" / "Registry.lean",
        template=VARIANTS / "Gsai01Harness.template",
        harness=VARIANTS / "Gsai01Harness.lean",
        receipts=VARIANTS / "receipts" / "gsai01",
        calibration=VARIANTS / "calibration" / "gsai01.json",
        h1_export=VARIANTS / "H1Export.lean",
        action_box=(("u", -20, 20),),
        render_state=("x",),
        render_action=("u",),
        diff_export=VARIANTS / "DiffExportVariants.lean",
        diff_source=ROOT / "tools" / "DiffExportGsaiFusion.lean",
        diff_case="gsai-01-simplex-shield",
        prompts={"E": ("tier_e",), "P": ("tier_p", "tier_p_seeded")},
        targets={"E": 3, "P": 5},
        monitor_template=VARIANTS / "Gsai01Monitor.template",
        monitor_export=VARIANTS / "MonitorExport.lean",
        monitors=VARIANTS / "monitors" / "gsai01.jsonl",
        monitor_obligations=(
            "TYPE {V}Monitor.explain_sound (FormalCore.Shield.ExplainSound Int Int Int {V}.spec " + _GSAI01_EXPLAIN + ")",
            "TYPE {V}Monitor.log_checks (Eq.{1} Bool (FormalCore.Shield.LogCertificate.checkAtB Int Int Int "
            "Int.instDecidableEq Int.instDecidableEq {V}.spec " + _GSAI01_EXPLAIN + " FormalInstances.Gsai01Monitor.safeB "
            "FormalInstances.Gsai01Monitor.s0 {V}Monitor.log) Bool.true)",
            "TYPE {V}Monitor.log_holds (FormalCore.Shield.LogCertificate.HoldsAt Int Int Int {V}.spec "
            "FormalInstances.Gsai01Monitor.s0 {V}Monitor.log)",
            "TYPE {V}Monitor.log_states_safe (@pi default Int (@pi default (Membership.mem.{0, 0} Int (List.{0} Int) "
            "(List.instMembership.{0} Int) (FormalCore.Shield.logStates Int Int (FormalCore.Shield.LogCertificate.s0 Int Int "
            "{V}Monitor.log) (FormalCore.Shield.LogCertificate.rows Int Int {V}Monitor.log)) #0) "
            "(FormalSafeguardedAI.SimplexShield.Safe FormalSafeguardedAI.SimplexShield.standardWorld #1)))",
        ),
        prompt_context=(
            ("SHIELD", "shield_core", "FormalCore/Shield.lean"),
            ("SIMPLEX", "legacy_module", "legacy/formal-safeguarded-ai/FormalSafeguardedAI/SimplexShield.lean"),
            ("GSAI01", "reference_module", "FormalInstances/Gsai01.lean"),
        ),
        obligations={
            "E": (
                "TYPE {V}.cert (@pi default Int (@pi default Int Bool))",
                "TYPE {V}.cert_eq (@pi default Int (@pi default Int (Eq.{1} Bool ({V}.cert #1 #0) "
                "(FormalCore.Shield.Spec.cert Int Int Int " + _GSAI01_REF + " #1 #0))))",
            ),
            "P": (
                "TYPE {V}.cert (@pi default Int (@pi default Int Bool))",
                "TYPE {V}.fallback (@pi default Int Int)",
                "TYPE {V}.spec (FormalCore.Shield.Spec Int Int Int)",
                "TYPE {V}.certified (FormalCore.Shield.Certified Int Int Int {V}.spec {V}.fallback)",
                "VALUE {V}.spec (FormalCore.Shield.Spec.mk Int Int Int"
                " (FormalCore.Shield.Spec.step Int Int Int " + _GSAI01_REF + ")"
                " (FormalCore.Shield.Spec.Safe Int Int Int " + _GSAI01_REF + ")"
                " (FormalCore.Shield.Spec.Admissible Int Int Int " + _GSAI01_REF + ")"
                " (FormalCore.Shield.Spec.ValidDist Int Int Int " + _GSAI01_REF + ")"
                " {V}.cert)",
            ),
        },
    ),
    # Stretch item 1: the same loop on the fusion-01 shield. No monitor module in the
    # pilot, so the monitor fields keep their defaults.
    "fusion01": Case(
        key="fusion01",
        case_id="fusion-01",
        namespace="FormalVariants.Fusion01",
        library_dir=LIBRARY / "Fusion01",
        imports=(
            "FormalCore.Shield",
            "FormalFusion.ToraxCbfShield",
            "FormalInstances.Fusion01",
        ),
        base_module="FormalVariants.Fusion01.Base",
        reference_cert="FormalVariants.Fusion01.refCert",
        calibration_module="FormalVariants.Fusion01.Calibration",
        calibration_rewrites=(
            ("c01", "an eta-expanded wrapper around jointCertValid defaultTokamak"),
            ("c02", "the operands of && and of every conjunction commuted"),
            ("c03", "each a <= b written as not (b < a)"),
            ("c04", "subterms lifted into let"),
            ("c05", "each a <= b written as b >= a"),
            ("c06", "literals in place of the defaultTokamak fields"),
            ("c07", "the arithmetic re-associated: ne + (dFuel + d) for ne + dFuel + d, likewise for the heat and for q0"),
            ("c08", "each decide (p and q) written as decide p && decide q"),
        ),
        registry=LIBRARY / "Fusion01" / "Registry.lean",
        template=VARIANTS / "Fusion01Harness.template",
        harness=VARIANTS / "Fusion01Harness.lean",
        receipts=VARIANTS / "receipts" / "fusion01",
        calibration=VARIANTS / "calibration" / "fusion01.json",
        h1_export=VARIANTS / "H1ExportFusion01.lean",
        action_box=(("dFuel", -15, 15), ("dHeat", -20, 20), ("dIp", -10, 10)),
        render_state=("ne", "w_th", "ip", "q0"),
        render_action=("d_fuel", "d_heat", "d_ip"),
        diff_export=VARIANTS / "DiffExportVariantsFusion01.lean",
        diff_source=ROOT / "tools" / "DiffExport.lean",
        diff_case="fusion-01-torax-cbf-shield",
        cert_type=f"{_TORAX}ToraxState → {_TORAX}ToraxActuator → Bool",
        fallback_type=f"{_TORAX}ToraxState → {_TORAX}ToraxActuator",
        registry_imports=("FormalFusion.ToraxCbfShield",),
        system_prompt="fusion01_system",
        prompts={"E": ("fusion01_tier_e",), "P": ("fusion01_tier_p", "fusion01_tier_p_seeded")},
        not_shown=(
            "the H1 grid (tools/variants/H1ExportFusion01.lean)",
            "the calibration set (FormalVariants/Fusion01/Calibration.lean) and its distances",
            "the H2-Lean threshold",
            "the fixtures under tools/variants/fixtures/",
        ),
        # Decided by the project's owner, each on 2026-11-10, each after results were visible (README,
        # section 10). The first four attempts ran under gsai-01's 16,000. Raised to 32,000 after
        # three of them stopped at that cap, and to 48,000 after fusion01-P-0003 and P-0004
        # stopped at 32,000 with thinking only.
        reply_caps=((REPLY_CAP, None), (32_000, "fusion01-E-0005"), (48_000, "fusion01-P-0005")),
        pass_floor=HALF,
        targets={"E": 2, "P": 3},
        required=False,
        item="S1",
        # Decided by the project's owner, both on 2026-11-10, inside the whole log's ceiling. First 1,000,000
        # tokens. Then raised to 2,500,000, when the
        # case stood at 1,098,162 and two Tier P attempts had been seen, one accepted and one refused
        # at pass_floor: the ceiling was raised after results were visible (README, section 10).
        token_ceiling=2_500_000,
        prompt_context=(
            ("SHIELD", "shield_core", "FormalCore/Shield.lean"),
            ("TORAX", "legacy_module", "legacy/formal-fusion/FormalFusion/ToraxCbfShield.lean"),
            ("FUSION01", "reference_module", "FormalInstances/Fusion01.lean"),
        ),
        obligations={
            "E": (
                "TYPE {V}.cert " + _FUSION01_CERT,
                "TYPE {V}.cert_eq (@pi default " + _TORAX + "ToraxState (@pi default " + _TORAX + "ToraxActuator "
                "(Eq.{1} Bool ({V}.cert #1 #0) (FormalCore.Shield.Spec.cert " + _FUSION01_TYPES + " " + _FUSION01_REF + " #1 #0))))",
            ),
            "P": (
                "TYPE {V}.cert " + _FUSION01_CERT,
                "TYPE {V}.fallback (@pi default " + _TORAX + "ToraxState " + _TORAX + "ToraxActuator)",
                "TYPE {V}.spec (FormalCore.Shield.Spec " + _FUSION01_TYPES + ")",
                "TYPE {V}.certified (FormalCore.Shield.Certified " + _FUSION01_TYPES + " {V}.spec {V}.fallback)",
                "VALUE {V}.spec (FormalCore.Shield.Spec.mk " + _FUSION01_TYPES +
                " (FormalCore.Shield.Spec.step " + _FUSION01_TYPES + " " + _FUSION01_REF + ")"
                " (FormalCore.Shield.Spec.Safe " + _FUSION01_TYPES + " " + _FUSION01_REF + ")"
                " (FormalCore.Shield.Spec.Admissible " + _FUSION01_TYPES + " " + _FUSION01_REF + ")"
                " (FormalCore.Shield.Spec.ValidDist " + _FUSION01_TYPES + " " + _FUSION01_REF + ")"
                " {V}.cert)",
            ),
        },
    ),
}


def reply_cap_of(entry: dict) -> int:
    """The reply cap a log line's attempt was made under: its `max_output_tokens`, or REPLY_CAP for
    a line written before the key existed."""
    return entry.get("max_output_tokens", REPLY_CAP)


def expected_reply_caps(c: Case, log: list[dict]) -> list[int | None]:
    """For each line of the case's log, in order: the reply cap the case's history gives an API
    attempt at that place, or None for a line that is no API attempt (a module recorded outside
    the API has no cap). The history moves to its next cap at the line whose attempt id that cap
    is said to apply from, and never moves back."""
    index = 0
    out: list[int | None] = []
    for e in log:
        if e.get("source") != "api":
            out.append(None)
            continue
        while index + 1 < len(c.reply_caps) and c.reply_caps[index + 1][1] == e.get("attempt_id"):
            index += 1
        out.append(c.reply_caps[index][0])
    return out


def reasons_of(c: Case) -> tuple[str, ...]:
    """The rejection reasons an attempt at this case can have: every reason, less the floor's for
    a case that has no floor stage."""
    return tuple(r for r in REASONS if r != FLOOR_REASON or c.pass_floor is not None)


def case_keys() -> list[str]:
    """The case keys in the table's order: the Required case, then the stretch cases."""
    return list(CASES)


def case(key: str) -> Case:
    if key not in CASES:
        raise ValueError(f"unknown case {key!r}; known: {', '.join(sorted(CASES))}")
    return CASES[key]


def load(name: str, path: pathlib.Path):
    """A Python file as a module, loaded by path under a name of its own."""
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def sibling(name: str):
    """tools/variants/<name>.py, loaded once."""
    full = f"variants_{name}"
    return sys.modules.get(full) or load(full, VARIANTS / f"{name}.py")


def log_line():
    """python/formal_core/workflow_log.line: every line a script prints with text from a variant, a
    fixture or a model's reply goes through it, so that text cannot act as a workflow command in a
    GitHub Actions log."""
    mod = sys.modules.get("variants_workflow_log") or load(
        "variants_workflow_log", ROOT / "python" / "formal_core" / "workflow_log.py")
    return mod.line


def rel(path: pathlib.Path) -> str:
    """path relative to the repository, with forward slashes; as given when it lies outside."""
    try:
        return path.resolve().relative_to(ROOT).as_posix()
    except ValueError:
        return str(path)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_text(text: str) -> str:
    return sha256_bytes(text.encode("utf-8"))


def sha256_file(path: pathlib.Path) -> str:
    return sha256_bytes(path.read_bytes())


def read_jsonl(path: pathlib.Path) -> list[dict]:
    """The objects of a JSON-lines file, in order; an empty list when the file is absent."""
    if not path.is_file():
        return []
    out = []
    for n, line in enumerate(path.read_text(encoding="utf-8").split("\n"), 1):
        if line == "":
            continue
        try:
            obj = json.loads(line)
        except ValueError as e:
            raise ValueError(f"{rel(path)}:{n}: not JSON: {e}") from None
        if not isinstance(obj, dict):
            raise ValueError(f"{rel(path)}:{n}: not a JSON object")
        out.append(obj)
    return out


def append_jsonl(path: pathlib.Path, obj: dict) -> None:
    """Append one object as one line. The file is only ever appended to: no caller rewrites it."""
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a", encoding="utf-8") as f:
        f.write(json.dumps(obj, sort_keys=True, ensure_ascii=False) + "\n")


def write_json(path: pathlib.Path, obj: object) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + "\n", encoding="utf-8")


def variant_files(c: Case) -> list[str]:
    """The ids of the variant modules on disk, sorted: every <library_dir>/V<nnn>.lean. The
    generated monitor modules V<nnn>Monitor.lean are not variants and are left out
    (`monitor_files`). Any other file whose name starts with V and a digit raises ValueError."""
    ids = []
    for p in sorted(c.library_dir.glob("V[0-9]*.lean")) if c.library_dir.is_dir() else []:
        if MONITOR_STEM_RE.fullmatch(p.stem):
            continue
        if not VARIANT_ID_RE.fullmatch(p.stem):
            raise ValueError(f"{rel(p)} is not named V<nnn>.lean or V<nnn>Monitor.lean")
        ids.append(p.stem)
    return ids


def monitor_files(c: Case) -> list[str]:
    """The ids of the variants that have a monitor module on disk, sorted."""
    found = []
    for p in sorted(c.library_dir.glob("V[0-9]*Monitor.lean")) if c.library_dir.is_dir() else []:
        m = MONITOR_STEM_RE.fullmatch(p.stem)
        if m:
            found.append(m.group(1))
    return found


def receipt_files(c: Case) -> list[str]:
    """The ids of the receipts on disk, sorted: every <receipts>/V<nnn>.json. Any other file in
    the folder raises ValueError."""
    ids = []
    for p in sorted(c.receipts.iterdir()) if c.receipts.is_dir() else []:
        if p.suffix != ".json" or not VARIANT_ID_RE.fullmatch(p.stem):
            raise ValueError(f"{rel(p)} is not named V<nnn>.json")
        ids.append(p.stem)
    return ids


def render_receipt_files(c: Case) -> list[str]:
    """The ids of the rendering receipts on disk, sorted: every <render_receipts>/V<nnn>.json. Any
    other file in the folder raises ValueError."""
    ids = []
    for p in sorted(c.render_receipts.iterdir()) if c.render_receipts.is_dir() else []:
        if p.suffix != ".json" or not VARIANT_ID_RE.fullmatch(p.stem):
            raise ValueError(f"{rel(p)} is not named V<nnn>.json")
        ids.append(p.stem)
    return ids


def rendering_files(c: Case) -> list[str]:
    """The ids of the variants that have a rendering file on disk, sorted: every
    <renderings>/v<nnn>.py. The authored reference.py is not one of them; any other file raises."""
    ids = []
    for p in sorted(c.renderings.iterdir()) if c.renderings.is_dir() else []:
        if p.name == "reference.py":
            continue
        if p.suffix != ".py" or not VARIANT_ID_RE.fullmatch(p.stem.upper()) or p.stem != p.stem.lower():
            raise ValueError(f"{rel(p)} is not named v<nnn>.py or reference.py")
        ids.append(p.stem.upper())
    return ids


def tokens_logged(case_id: str | None = None) -> int:
    """Input plus output tokens of every logged API call, the variants' and the renderings', of
    one case or of all: what the ceilings count."""
    total = 0
    for path in (ATTEMPTS, RENDER_ATTEMPTS):
        for e in read_jsonl(path):
            if case_id is None or e.get("case") == case_id:
                total += (e.get("input_tokens") or 0) + (e.get("output_tokens") or 0)
    return total


def next_variant_id(c: Case) -> str:
    """The next free id: one more than the largest id among the modules and the receipts."""
    used = [int(v[1:]) for v in {*variant_files(c), *receipt_files(c)}]
    n = max(used, default=0) + 1
    if n > 999:
        raise ValueError("no free variant id below V1000")
    return f"V{n:03d}"
