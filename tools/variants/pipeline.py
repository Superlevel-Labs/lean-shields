#!/usr/bin/env python3
"""The acceptance pipeline for one candidate variant.

`evaluate(case, tier, text, accept=...)` runs the stages below in order on the text of a variant
module and stops at the first that fails. Only these stages decide: the admission policy, Lean's
build, the fixed harness, the axiom check, and the two distance checks. Nothing a model says about
its own module is read.

 1. `admission`: tools/variants/admit.py on the text. Nothing of the text is elaborated before
    this passes.
 2. `build`: the text is written to FormalVariants/<Case>/V<nnn>.lean (the next free number) and
    built with `lake build --wfail <module>`, under a time limit. Passing the limit is the
    rejection reason `timeout`.
 3. `harness`: the tier's block of the harness template, for this module, is written to a scratch
    file outside the repository and elaborated with `lake env lean -DwarningAsError=true`. Then
    the term dump (tools/variants/VariantTerms.lean) is read, and the stored types of the tier's
    obligations must be exactly the contract's (`Case.obligations`): what the kernel replay will
    replay is then what the harness stated.
 4. `axioms`: every axiom of every constant the module declares is `propext` or `Quot.sound`.
    `Classical.choice` is a rejection here, though the repository's own gate only reports it.
 5. `duplicate_h2`: the H2-Lean distance of the certificate to the reference and to every accepted
    variant of the tier is strictly greater than the calibrated threshold.
 6. `h1_zero` (Tier P only): the registry is emitted with the candidate, built, and the H1 export
    run; H1 is above 0 against the reference and every accepted Tier P variant.
 7. `pass_floor` (Tier P only, and only for a case whose table entry sets `pass_floor`, which is
    fusion-01): the candidate passes at least that fraction of the number of grid points the
    reference passes, both counted on the same export. For fusion-01 the fraction is a half: a
    candidate is refused when twice its count is less than the reference's. gsai-01 has no such
    stage.
 8. accept, only when `accept` is true and every stage passed: the whole package is built, the
    axiom report is regenerated and must pass its own gate with the module in it, the committed
    harness must elaborate, and then the receipt is written and the generated files and
    reports are brought up to date.

On any failure, and after a dry run (`accept` false), the candidate file and its build outputs
are removed and `emit.py --emit` restores the generated files, whatever happened. At its start
`evaluate` refuses to run (PipelineError) if `emit.py --check` fails, so a module left behind by an
interrupted run is found before anything else is built.

A `Result` says which stage failed and why. `errors` goes to the attempt log and may hold measured
distances and counts; `feedback` is what may be sent back to the model for a repair round, and
never holds the threshold, a distance, a count, the floor's fraction, or anything of the grid or
the calibration set.

Needs `lake` on PATH, a built tree, and LeanLint built. Stdlib only.
"""
from __future__ import annotations

import dataclasses
import datetime as dt
import importlib.util
import os
import pathlib
import signal
import subprocess
import sys
import tempfile
import time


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
admit = common.sibling("admit")
emit = common.sibling("emit")
measures = common.sibling("measures")
metrics = common.sibling("metrics")
ROOT = common.ROOT

STAGES = ("admission", "build", "harness", "axioms", "duplicate_h2", "h1_zero", "pass_floor", "accept")
# The rejection reasons a stage can give (the attempt log's `rejection_reason`; generate.py adds
# `unparseable_reply`, `api_error` and `token_cap`, which arise before a module exists).
REASONS = ("admission", "build", "harness", "axioms", "duplicate_h2", "h1_zero", "pass_floor", "timeout")
# What a repair message says when the floor refuses a candidate: no count, no fraction, no grid.
FLOOR_FEEDBACK = ("the certificate passes too few proposals compared with the reference; a Tier P variant must permit "
                  "substantially more")
ALLOWED_AXIOMS = ("propext", "Quot.sound")
BUILD_TIMEOUT_SECONDS = 600
LEAN_TIMEOUT_SECONDS = 600
MAX_ERROR_LINES = 60
MAX_ERROR_CHARS = 6000
RECEIPT_SCHEMA = "formal-variants-receipt/1"
ASSIST = common.ASSIST
# What the caller supplies for a receipt: who wrote the module and in which attempt.
PROVENANCE_KEYS = ("attempt_id", "model", "prompt_id", "rounds", "assist", "transcript_sha256")
RECEIPT_KEYS = (
    "schema", "variant_id", "case", "tier", "module", "source_sha256", "theorems", "obligation_type_sha256",
    "axioms", "cert_tree_nodes", "cert_tree_sha256", "h2_lean", "h1", "attempt_id", "model", "prompt_id",
    "rounds", "assist", "human_assisted", "transcript_sha256", "calibration_sha256", "accepted_at", "monitor",
    "rendering_provenance",
)


class PipelineError(RuntimeError):
    """The pipeline itself could not run or finish: not a verdict on the candidate."""


@dataclasses.dataclass
class Result:
    case: str
    tier: str
    variant_id: str
    passed: bool = False                 # every stage passed
    accepted: bool = False               # and the receipt was written
    stage: str | None = None             # the stage that failed
    reason: str | None = None            # its rejection reason, one of REASONS
    errors: list[str] = dataclasses.field(default_factory=list)      # for the log
    feedback: list[str] = dataclasses.field(default_factory=list)    # for a repair message
    seconds: dict[str, float] = dataclasses.field(default_factory=dict)
    measured: dict = dataclasses.field(default_factory=dict)         # what a receipt needs
    receipt: dict | None = None

    def fail(self, stage: str, reason: str, errors: list[str], feedback: list[str] | None = None) -> "Result":
        self.stage, self.reason = stage, reason
        self.errors = clip(errors)
        self.feedback = clip(errors if feedback is None else feedback)
        return self


def clip(lines: list[str]) -> list[str]:
    """At most MAX_ERROR_LINES lines and MAX_ERROR_CHARS characters, marked when cut."""
    out: list[str] = []
    used = 0
    for line in lines:
        if len(out) == MAX_ERROR_LINES or used + len(line) > MAX_ERROR_CHARS:
            out.append("... (cut)")
            break
        out.append(line)
        used += len(line)
    return out


def run(command: list[str], timeout: float, cwd: pathlib.Path = ROOT) -> tuple[int | None, str]:
    """(exit status, stdout then stderr) of a command, or (None, output so far) when it passed the
    time limit. The command runs in its own process group, and the whole group is killed at the
    limit: `lake` starts `lean`, which would otherwise go on."""
    try:
        proc = subprocess.Popen(command, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                                start_new_session=True)
    except OSError as e:
        raise PipelineError(f"`{command[0]}` did not start: {type(e).__name__}: {e}") from None
    try:
        out, err = proc.communicate(timeout=timeout)
        return proc.returncode, out + err
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        out, err = proc.communicate()
        return None, (out or "") + (err or "")


def lean_lines(output: str, scratch: dict[str, str] | None = None) -> list[str]:
    """The lines of Lake's or Lean's output worth keeping: no `trace:` line (the compiler's command
    line), no progress line of a target that built, scratch paths replaced by a short name."""
    lines = []
    for line in output.splitlines():
        if line.startswith(("trace:", "✔", "ℹ")) or not line.strip():
            continue
        for path, name in (scratch or {}).items():
            line = line.replace(path, name)
        lines.append(line.replace(str(ROOT) + "/", ""))
    return lines


def build_outputs(c, vid: str) -> list[pathlib.Path]:
    """The files Lake wrote for the module V<nnn> under .lake/build."""
    rel_dir = c.library_dir.relative_to(ROOT)
    build = ROOT / ".lake" / "build"
    found = []
    for sub in ("lib/lean", "ir", "lib"):
        folder = build / sub / rel_dir
        if folder.is_dir():
            found += [p for p in folder.iterdir() if p.is_file() and p.name.startswith(vid + ".")]
    return sorted(set(found))


def remove_candidate(c, vid: str) -> None:
    """Remove the candidate's source file and its build outputs, so that no stale .olean of a
    module that is no longer in the tree can be loaded later."""
    c.path(vid).unlink(missing_ok=True)
    for p in build_outputs(c, vid):
        p.unlink(missing_ok=True)


def obligation_lines(record: dict, c, vid: str) -> list[str]:
    """The term dump's TYPE and VALUE lines of a variant, with its namespace written `{V}`."""
    ns = c.module(vid)
    lines = [f"TYPE {name} {term}" for name, term in record["types"].items()]
    lines += [f"VALUE {name} {term}" for name, term in record["values"].items()]
    return [line.replace(ns, "{V}") for line in lines]


def now() -> str:
    return dt.datetime.now(dt.timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")


def floor_refusal(c, mine: set, reference: set) -> tuple[list[str], list[str]] | None:
    """The stage `pass_floor` on a Tier P candidate's pass set and the reference's, both from the
    same H1 export: None when the case has no floor or the candidate meets it, else (the errors for
    the log, which hold the two counts, and the feedback for a repair message, which holds no
    number). Nothing here is a constant of the grid: the counts are the sets' sizes."""
    if c.pass_floor is None or metrics.meets_floor(c.pass_floor, len(mine), len(reference)):
        return None
    numerator, denominator = c.pass_floor
    errors = [f"the certificate passes {len(mine)} grid points and the reference {len(reference)}: "
              f"fewer than {numerator}/{denominator} of the reference's count (the pass-set floor)"]
    return errors, [FLOOR_FEEDBACK]


def make_receipt(c, result: Result, source_sha256: str, provenance: dict) -> dict:
    """The receipt of an accepted variant (schema formal-variants-receipt/1). Raises
    PipelineError on provenance that is missing a key, has an unknown one, or an unknown assist."""
    if set(provenance) != set(PROVENANCE_KEYS):
        raise PipelineError(f"a receipt needs exactly the provenance keys {list(PROVENANCE_KEYS)}, got {sorted(provenance)}")
    if provenance["assist"] not in ASSIST:
        raise PipelineError(f"assist {provenance['assist']!r} is not one of {list(ASSIST)}")
    m = result.measured
    receipt = {
        "schema": RECEIPT_SCHEMA,
        "variant_id": result.variant_id,
        "case": c.case_id,
        "tier": result.tier,
        "module": c.module(result.variant_id),
        "source_sha256": source_sha256,
        "theorems": m["theorems"],
        "obligation_type_sha256": m["obligation_type_sha256"],
        "axioms": m["axioms"],
        "cert_tree_nodes": m["cert_tree_nodes"],
        "cert_tree_sha256": m["cert_tree_sha256"],
        "h2_lean": m["h2_lean"],
        "h1": m["h1"],
        "attempt_id": provenance["attempt_id"],
        "model": provenance["model"],
        "prompt_id": provenance["prompt_id"],
        "rounds": provenance["rounds"],
        "assist": provenance["assist"],
        "human_assisted": provenance["assist"] == "human",
        "transcript_sha256": provenance["transcript_sha256"],
        "calibration_sha256": metrics.fixed_hashes(c)["calibration_sha256"],
        "accepted_at": now(),
        "monitor": None,
        "rendering_provenance": None,
    }
    problems = receipt_problems(receipt)
    if problems:
        raise PipelineError("the receipt is malformed: " + "; ".join(problems))
    return receipt


def receipt_problems(receipt: object) -> list[str]:
    """How an object departs from a receipt: its keys must be exactly RECEIPT_KEYS, and each value
    of the kind the schema gives."""
    if not isinstance(receipt, dict):
        return ["not an object"]
    missing, extra = sorted(set(RECEIPT_KEYS) - set(receipt)), sorted(set(receipt) - set(RECEIPT_KEYS))
    if missing or extra:
        return [f"keys differ (missing {missing}, unknown {extra})"]
    r = receipt
    out = []

    def want(ok: bool, what: str) -> None:
        if not ok:
            out.append(what)

    def is_hash(v: object) -> bool:
        return isinstance(v, str) and len(v) == 64 and all(ch in "0123456789abcdef" for ch in v)

    def is_distance(v: object) -> bool:
        return type(v) in (int, float) and 0 <= v < 2

    want(r["schema"] == RECEIPT_SCHEMA, f"schema is not {RECEIPT_SCHEMA}")
    want(isinstance(r["variant_id"], str) and bool(common.VARIANT_ID_RE.fullmatch(r["variant_id"])), "variant_id is not V<nnn>")
    want(r["tier"] in common.TIERS, "tier is not E or P")
    want(isinstance(r["case"], str) and isinstance(r["module"], str) and str(r["module"]).endswith("." + str(r["variant_id"])),
         "module does not end with the variant id")
    for key in ("source_sha256", "obligation_type_sha256", "cert_tree_sha256", "calibration_sha256"):
        want(is_hash(r[key]), f"{key} is not a sha256")
    want(r["transcript_sha256"] is None or is_hash(r["transcript_sha256"]), "transcript_sha256 is neither null nor a sha256")
    want(isinstance(r["theorems"], list) and bool(r["theorems"]) and all(isinstance(t, str) for t in r["theorems"]),
         "theorems is not a non-empty list of names")
    want(isinstance(r["axioms"], list) and all(a in ALLOWED_AXIOMS for a in r["axioms"]),
         f"axioms is not a list within {list(ALLOWED_AXIOMS)}")
    want(type(r["cert_tree_nodes"]) is int and r["cert_tree_nodes"] > 0, "cert_tree_nodes is not a positive integer")
    h2 = r["h2_lean"]
    want(isinstance(h2, dict) and set(h2) == {"vs_reference", "min_vs_earlier", "threshold"}
         and is_distance(h2.get("vs_reference")) and is_distance(h2.get("threshold"))
         and (h2.get("min_vs_earlier") is None or is_distance(h2.get("min_vs_earlier"))),
         "h2_lean is not {vs_reference, min_vs_earlier, threshold}")
    h1 = r["h1"]
    if r["tier"] == "E":
        want(h1 is None, "h1 is not null for a Tier E variant")
    else:
        want(isinstance(h1, dict) and set(h1) == {"vs_reference", "min_vs_earlier"} and is_distance(h1.get("vs_reference"))
             and (h1.get("min_vs_earlier") is None or is_distance(h1.get("min_vs_earlier"))),
             "h1 is not {vs_reference, min_vs_earlier}")
    want(isinstance(r["attempt_id"], str) and bool(r["attempt_id"]), "attempt_id is not a string")
    want(r["model"] is None or isinstance(r["model"], str), "model is neither null nor a string")
    want(isinstance(r["prompt_id"], str) or r["prompt_id"] is None, "prompt_id is neither null nor a string")
    want(type(r["rounds"]) is int and r["rounds"] >= 0, "rounds is not a count")
    want(r["assist"] in ASSIST, f"assist is not one of {list(ASSIST)}")
    want(r["human_assisted"] is (r["assist"] == "human"), "human_assisted is not (assist == human)")
    want(isinstance(r["accepted_at"], str) and r["accepted_at"].endswith("Z"), "accepted_at is not a UTC timestamp")
    want(r["monitor"] is None or (isinstance(r["monitor"], dict) and set(r["monitor"]) == {"module", "theorem"}),
         "monitor is neither null nor {module, theorem}")
    want(r["rendering_provenance"] in (None, "llm", "extracted"), "rendering_provenance is not null, llm or extracted")
    return out


def evaluate(c, tier: str, text: str, *, accept: bool, provenance: dict | None = None,
             build_timeout: float = BUILD_TIMEOUT_SECONDS, staged: tuple[tuple[str, str], ...] | None = None,
             regen=None) -> Result:
    """Run the stages on `text` as the next variant of case `c` in `tier` (module docstring).

    `staged` is for the self-test only. When given (it may be empty), the distance checks compare
    the candidate with the reference and with exactly these modules, (variant id, tier) each, which
    are already on disk and built without a receipt; the accepted variants are left out, so the
    self-test's verdicts do not depend on what has been accepted. Nothing can be accepted in that
    mode. `regen` is the function that brings the committed reports up to date before an
    acceptance (default: `regen` below)."""
    if tier not in common.TIERS:
        raise PipelineError(f"tier {tier!r} is not E or P")
    if accept and provenance is None:
        raise PipelineError("accepting a variant needs its provenance")
    if accept and staged is not None:
        raise PipelineError("nothing is accepted in the self-test's mode")
    self_test = staged is not None
    staged = staged or ()
    staged_ids = [v for v, _ in staged]
    found = [p for p in emit.problems(c) if not any(f"{v}.lean has no receipt" in p for v in staged_ids)]
    if found:
        raise PipelineError("emit.py --check fails; the tree is not clean for an evaluation: " + "; ".join(found))
    vid = common.next_variant_id(c)
    result = Result(case=c.key, tier=tier, variant_id=vid)
    earlier = [(v, t) for v, t in (staged if self_test else emit.accepted(c)) if t == tier]
    registry_touched = False
    reports_touched = False
    keep = False
    clock = time.monotonic()

    def lap(stage: str) -> None:
        nonlocal clock
        t = time.monotonic()
        result.seconds[stage] = round(t - clock, 3)
        clock = t

    try:
        # 1. admission
        reasons = admit.check_text(text, c, vid)
        lap("admission")
        if reasons:
            return result.fail("admission", "admission", reasons)

        # 2. build
        c.path(vid).write_text(text, encoding="utf-8")
        status, output = run(["lake", "build", "--wfail", c.module(vid)], build_timeout)
        lap("build")
        if status is None:
            said = f"the build passed its time limit of {build_timeout:g} s"
            return result.fail("build", "timeout", [said, *lean_lines(output)], [said])
        if status != 0:
            return result.fail("build", "build", lean_lines(output))

        # 3. harness: the tier's statements, then the stored obligation types
        with tempfile.TemporaryDirectory(prefix="variants-harness-") as tmp:
            scratch = pathlib.Path(tmp) / f"{vid}Harness.lean"
            scratch.write_text(emit.candidate_harness_text(c, vid, tier), encoding="utf-8")
            status, output = run(["lake", "env", "lean", "-DwarningAsError=true", str(scratch)], LEAN_TIMEOUT_SECONDS)
            said = lean_lines(output, {str(scratch): "harness"})
        if status != 0:
            lap("harness")
            head = "the fixed harness does not accept the module" if status is not None else "the harness passed its time limit"
            return result.fail("harness", "harness" if status is not None else "timeout", [head, *said])
        items = [(c.base_module, c.reference_cert, "R"), *[(c.module(v), c.module(v), t) for v, t in earlier],
                 (c.module(vid), c.module(vid), tier)]
        try:
            terms = metrics.parse_terms(metrics.run_terms(items))
            record = terms[c.module(vid)]
        except (metrics.MetricsError, KeyError) as e:
            raise PipelineError(f"the term dump could not be read: {e}") from None
        got = obligation_lines(record, c, vid)
        want = list(c.obligations[tier])
        lap("harness")
        if got != want:
            diff = [f"expected: {w}" for w in want if w not in got] + [f"found:    {g}" for g in got if g not in want]
            missing = [e for e in record["errors"] if e.startswith("missing constant")]
            said = ["the stored statements are not the contract's; state each obligation exactly as the contract gives it",
                    *missing, *diff]
            return result.fail("harness", "harness", said)

        # 4. axioms
        axioms = record["axioms"] or []
        lap("axioms")
        outside = [a for a in axioms if a not in ALLOWED_AXIOMS]
        if outside:
            said = [f"the module depends on axioms outside {' and '.join(ALLOWED_AXIOMS)}: {', '.join(outside)}"]
            return result.fail("axioms", "axioms", said)

        # 5. duplicate_h2
        if record["errors"] or record["tree"] is None:
            lap("duplicate_h2")
            return result.fail("duplicate_h2", "duplicate_h2",
                               ["the certificate's term could not be measured", *record["errors"]])
        tree = record["tree"]
        try:
            threshold = metrics.load_calibration(c)["threshold"]
            vs_reference = measures.h2(tree, metrics.term(terms, c.reference_cert)["tree"])
            vs_earlier = {v: measures.h2(tree, metrics.term(terms, c.module(v))["tree"]) for v, _ in earlier}
        except (metrics.MetricsError, KeyError) as e:
            raise PipelineError(f"the distances could not be computed: {e}") from None
        lap("duplicate_h2")
        close = ([("the reference", vs_reference)] if vs_reference <= threshold else []) + \
            [(v, d) for v, d in vs_earlier.items() if d <= threshold]
        if close:
            errors = [f"H2-Lean to {who} is {d:.6f}, not above the threshold {threshold:.6f}" for who, d in close]
            feedback = [f"the certificate is too close in structure to {who}: it counts as a duplicate, not a new variant"
                        for who, _ in close]
            return result.fail("duplicate_h2", "duplicate_h2", errors, feedback)

        # 6. h1_zero (Tier P)
        h1 = None
        if tier == "P":
            registry_touched = True
            emit.emit(c, (vid, tier), staged=staged)
            status, output = run(["lake", "build", "--wfail", f"{c.namespace}.Registry"], build_timeout)
            if status != 0:
                raise PipelineError("the registry did not build with the candidate: " + " | ".join(lean_lines(output)[:8]))
            try:
                export = metrics.parse_h1(metrics.run_h1(c), c)
                mine = export["pass"][vid]
                reference_pass = export["pass"]["reference"]
                h1_reference = measures.jaccard_distance(mine, reference_pass)
                h1_earlier = {v: measures.jaccard_distance(mine, export["pass"][v]) for v, _ in earlier}
            except (metrics.MetricsError, KeyError) as e:
                raise PipelineError(f"the H1 export could not be read: {e}") from None
            # for the self-test's report; the floor below reads the sets themselves
            result.measured["pass_set_size"] = len(mine)
            lap("h1_zero")
            same = ([("the reference", h1_reference)] if h1_reference <= 0 else []) + \
                [(v, d) for v, d in h1_earlier.items() if d <= 0]
            if same:
                errors = [f"H1 to {who} is 0: the same pass set on the grid" for who, _ in same]
                feedback = [f"the certificate passes exactly the same proposals as {who} wherever it was evaluated; "
                            "a Tier P variant must change which proposals pass" for who, _ in same]
                return result.fail("h1_zero", "h1_zero", errors, feedback)
            h1 = {"vs_reference": h1_reference, "min_vs_earlier": min(h1_earlier.values()) if h1_earlier else None}

            # 7. pass_floor (Tier P, and only for a case that sets one)
            if c.pass_floor is not None:
                refused = floor_refusal(c, mine, reference_pass)
                lap("pass_floor")
                if refused:
                    return result.fail("pass_floor", "pass_floor", *refused)

        result.passed = True
        result.measured = {
            **result.measured,
            "theorems": [f"{c.module(vid)}.{'cert_eq' if tier == 'E' else 'certified'}"],
            "obligation_type_sha256": common.sha256_text("\n".join(got)),
            "axioms": sorted(axioms),
            "cert_tree_nodes": record["nodes"],
            "cert_tree_sha256": common.sha256_text(record["tree_json"]),
            "h2_lean": {"vs_reference": vs_reference, "min_vs_earlier": min(vs_earlier.values()) if vs_earlier else None,
                        "threshold": threshold},
            "h1": h1,
        }
        if not accept:
            return result

        # 8. accept
        registry_touched = reports_touched = True
        keep = accept_candidate(c, result, text, provenance, regen or globals()["regen"])
        lap("accept")
        return result
    finally:
        if not keep:
            remove_candidate(c, vid)
            emit.emit(c)
            if reports_touched:
                restore_reports()
            if registry_touched:
                status, output = run(["lake", "build", "--wfail", f"{c.namespace}.Registry"], BUILD_TIMEOUT_SECONDS)
                if status != 0:
                    raise PipelineError("the registry did not rebuild after the candidate was removed: "
                                        + " | ".join(lean_lines(output)[:8]))


def accept_candidate(c, result: Result, text: str, provenance: dict, regen_fn) -> bool:
    """Stage 7, for a candidate that passed every other stage and whose module is on disk. The
    registry and the harness are emitted with it, `regen_fn` brings the build and the reports up to
    date and says what failed, and only if nothing did is the receipt written. Returns whether the
    variant was accepted; when it was not, `result` says why and the caller removes the candidate
    and restores the generated files and the reports."""
    vid = result.variant_id
    receipt = make_receipt(c, result, common.sha256_text(text), provenance)
    emit.emit(c, (vid, result.tier))
    said = regen_fn(c, vid)
    if said:
        # The package's own gates object to the module: it is not accepted.
        result.fail("accept", "axioms" if any("AxiomReport" in s for s in said) else "build", said)
        result.passed = False
        return False
    common.write_json(c.receipts / f"{vid}.json", receipt)
    emit.emit(c)
    left = emit.problems(c)
    if left:
        raise PipelineError("after acceptance emit.py --check fails: " + "; ".join(left))
    result.accepted, result.receipt = True, receipt
    return True


def regen(c, vid: str) -> list[str]:
    """Bring the build and the committed reports up to date with the candidate in the registry,
    before its receipt is written: the whole package builds, the axiom report (regenerated for the
    new module) passes its own gate and is written to its fixture, docs/metrics.md is rendered, and
    the committed harness elaborates. Returns what failed, each line naming the step; empty when
    everything passed. On a failure the reports are regenerated again by the caller's clean-up."""
    steps = [
        ("lake build --wfail", ["lake", "build", "--wfail"]),
        ("tools/gen_axiom_report.py", [sys.executable, "-I", "-B", "tools/gen_axiom_report.py"]),
    ]
    for name, command in steps:
        status, output = run(command, BUILD_TIMEOUT_SECONDS)
        if status != 0:
            return [f"{name} failed with the module in the package", *lean_lines(output)]
    status, output = run(["lake", "env", "lean", "tools/AxiomReport.lean"], BUILD_TIMEOUT_SECONDS)
    if status != 0:
        return ["tools/AxiomReport.lean's gate fails with the module in the package", *lean_lines(output)[:20]]
    fixture = ROOT / "python" / "tests" / "fixtures" / "metrics" / "axiom_report.out"
    fixture.write_text(output, encoding="utf-8")
    for name, command in (
        ("tools/gen_metrics.py", [sys.executable, "-I", "-B", "tools/gen_metrics.py", str(fixture.relative_to(ROOT))]),
        ("the committed harness", ["lake", "env", "lean", "-DwarningAsError=true", common.rel(c.harness)]),
    ):
        status, output = run(command, BUILD_TIMEOUT_SECONDS)
        if status != 0:
            return [f"{name} failed with the module in the package", *lean_lines(output)]
    return []


def restore_reports() -> None:
    """Regenerate the axiom report, its fixture and docs/metrics.md for the tree as it is. Used
    after an acceptance was refused at its last stage, when they were written with the candidate."""
    for command in ([sys.executable, "-I", "-B", "tools/gen_axiom_report.py"], ["lake", "build", "--wfail"]):
        status, output = run(command, BUILD_TIMEOUT_SECONDS)
        if status != 0:
            raise PipelineError("the reports could not be restored: " + " | ".join(lean_lines(output)[:8]))
    status, output = run(["lake", "env", "lean", "tools/AxiomReport.lean"], BUILD_TIMEOUT_SECONDS)
    if status != 0:
        raise PipelineError("tools/AxiomReport.lean fails on the restored tree")
    fixture = ROOT / "python" / "tests" / "fixtures" / "metrics" / "axiom_report.out"
    fixture.write_text(output, encoding="utf-8")
    status, output = run([sys.executable, "-I", "-B", "tools/gen_metrics.py", str(fixture.relative_to(ROOT))], BUILD_TIMEOUT_SECONDS)
    if status != 0:
        raise PipelineError("tools/gen_metrics.py fails on the restored tree")
