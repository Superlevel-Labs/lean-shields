#!/usr/bin/env python3
"""The variants pilot's generation loop.

    python3 -I -B tools/variants/generate.py run --case gsai01|fusion01 --tier E|P --attempts N [--model M]
        [--rounds 3] [--max-output-tokens N] [--token-budget N] [--prompt ID]
        [--transcripts DIR] [--keep-going]
    python3 -I -B tools/variants/generate.py record [--case K] --tier E|P --file F --assist session|human --note TEXT
    python3 -I -B tools/variants/generate.py prompt [--case K] --tier E|P [--prompt ID] [--show]
    python3 -I -B tools/variants/generate.py check [--case K] --tier E|P --file F [--fixture]
    python3 -I -B tools/variants/generate.py selftest [--case K]

`run` asks a language model for variants through the Anthropic Messages API (tools/variants/llm.py)
and has the acceptance pipeline (tools/variants/pipeline.py) judge each reply. The model is outside
the trusted base: only the pipeline's stages accept a module, and nothing the model says about its
module is read.

One attempt is one conversation: the first reply, then at most `--rounds` repair messages. A reply
must hold exactly one module between the markers `<<<LEAN>>>` and `<<<END LEAN>>>`. The module goes
through `pipeline.evaluate`; a refusal at any stage is sent back as the next user message, with the
stage's name and the pipeline's `feedback` lines (never the threshold, a distance, a count of
proposals passed, the floor's fraction, or anything of the grid or the calibration set). The attempt ends at the first acceptance, when the rounds are
used, on a reply that was cut off or refused (`stop_reason` other than `end_turn`), on an API
error, or at a token cap. A run ends after its first acceptance unless `--keep-going`, so that
each accepted variant can be committed on its own.

The prompt (`build_prompt`) holds, in this order: the three context files verbatim, proofs
included (the shield core, the case's legacy module, the reference instance); the tier's contract;
the tier's block of the harness template for this module; the instruction to differ; and the
definitions, without proofs, of the tier's accepted variants. The admission and build rules are
the system prompt. `tier_p_seeded` is `tier_p` plus one paragraph naming the design's four ideas.
Each case has its own templates (`Case.system_prompt`, `Case.prompts`: fusion-01's are the
`fusion01_*` files), written to the same plan.
Not in any prompt: the H1 grid, the calibration set, the threshold, the fixtures. Since the
reference module is shown with its proofs, no variant is written without sight of the reference.
`prompt` prints the parts and their sha256 and calls nothing.

Every attempt is one line of tools/variants/attempts.jsonl (schema formal-variants-attempt/1),
appended and never rewritten: ids, times, the model, the prompt's id and sha256, each part shown
with its path and sha256, the sha256 of the calibration file and of the H1 export, one entry per
round (the reply's sha256, the stage that refused it, the reason, the first error lines, token
counts, the stop reason, seconds), the outcome, the rejection reason, the variant id, and who
wrote the module (`assist`: none, session or human). It holds no prompt text and no reply text.
The full prompts and replies of an attempt go to one transcript file outside the repository
(`--transcripts`, default ~/formal-variants-transcripts); the log line and the receipt carry
its sha256.

The reply cap (`--max-output-tokens`, by default the case's `Case.max_output_tokens`) is the
`max_tokens` of each request. The request holds the model id, that number, the system prompt and
the messages, and nothing else; the model thinks before it answers, and its thinking counts toward
the cap. A log line of an API attempt carries the cap it was made under (`max_output_tokens`), and
so does the transcript; the lines written before that key existed were all made under 16,000.

Token caps (set by the project's owner; each raised only by them). Before each API call the run stops
if the input plus output tokens of the whole attempt log have reached TOKEN_CEILING, if those of
the case's own lines have reached the case's ceiling (`Case.token_ceiling`), or if those of this
run have reached `--token-budget`. An attempt cut short that way is logged with the
rejection reason `token_cap`.

`record` logs a module written outside the API, by the coding agent or by a person, and runs it
through the same pipeline; it has no token counts, and `assist` says who wrote it. `check` is a
dry run of the pipeline on one file. `selftest` runs the pipeline on the hand-written fixtures of
each case (SELFTESTS), or of one case with `--case`: they are never accepted, never shown to the
model, and are not results.

The key is read by llm.api_key from ~/.env into one variable, passed to the API call, and never
printed, logged, or written to a transcript; before anything is written, its text is searched for
the key and the write is refused if it is there. Needs `lake` on PATH, a built tree and LeanLint
built. Stdlib only.
"""
from __future__ import annotations

import argparse
import datetime as dt
import importlib.util
import json
import pathlib
import re
import sys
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
pipeline = common.sibling("pipeline")
emit = common.sibling("emit")
admit = common.sibling("admit")
metrics = common.sibling("metrics")
llm = common.sibling("llm")
ROOT = common.ROOT
FIXTURES = common.VARIANTS / "fixtures"
PROMPTS = common.VARIANTS / "prompts"
PAD_MARKER = "-- {PAD}\n"
PAD_COUNT = 1500

ATTEMPT_SCHEMA = common.ATTEMPT_SCHEMA
TRANSCRIPT_SCHEMA = "formal-variants-transcript/1"
DEFAULT_MODEL = "claude-fable-5-1"
ROUNDS = 3
# The reply cap until it became a setting of the case, and still gsai-01's (Case.max_output_tokens;
# fusion-01's is higher). It is the request's `max_tokens`: the model's thinking and its text together.
MAX_OUTPUT_TOKENS = common.REPLY_CAP
# Set by the project's owner: input plus output tokens over the whole attempt log
# (common.TOKEN_CEILING), each case's own ceiling inside it (Case.token_ceiling), and the default
# for one run. Each is raised only by the project's owner.
TOKEN_CEILING = common.TOKEN_CEILING
RUN_TOKEN_BUDGET = 400_000
LEAN_OPEN, LEAN_CLOSE = "<<<LEAN>>>", "<<<END LEAN>>>"
# gsai-01's prompt templates per tier, the first the default. Each case names its own (Case.prompts).
PROMPT_IDS = common.CASES["gsai01"].prompts
PLACEHOLDER = re.compile(r"@@([A-Z0-9_]+)@@")
# What no gsai-01 prompt holds; each case has its list (Case.not_shown). metrics.json
# repeats it.
NOT_SHOWN = common.NOT_SHOWN
# Rejection reasons that arise outside the pipeline's stages. `pipeline_error` is the pipeline
# itself failing to run, which says nothing about the module.
LOOP_REASONS = ("unparseable_reply", "api_error", "token_cap", "pipeline_error")
REASONS = common.REASONS
assert REASONS == (*pipeline.REASONS, *LOOP_REASONS)
STOPPING_REASONS = ("api_error", "token_cap", "pipeline_error")
ATTEMPT_KEYS = common.ATTEMPT_KEYS
ROUND_KEYS = common.ROUND_KEYS

# Fixture -> (folder, tier, the stage it must stop at or None, the reason, options). Options:
# `staged`: a fixture to put in the tree as an earlier variant first; `distance`: the H2-Lean
# distance the refusal must report; `build_timeout`: the build's limit in seconds; `pad`: replace
# the marker line with PAD_COUNT small theorems; `no_stage`: a stage that must not have run;
# `pass_set_size`: the number of grid points the certificate must pass.
SELFTEST: dict[str, tuple[str, str, str | None, str | None, dict]] = {
    "control_e": ("controls", "E", None, None, {}),
    "control_p": ("controls", "P", None, None, {}),
    "neg_safe": ("controls", "P", "harness", "harness", {}),
    "neg_classical": ("controls", "E", "axioms", "axioms", {}),
    "neg_warning": ("controls", "E", "build", "build", {}),
    "neg_renamed": ("controls", "E", "duplicate_h2", "duplicate_h2", {"staged": "control_e", "distance": "0.000000"}),
    "neg_rate": ("controls", "P", "duplicate_h2", "duplicate_h2", {}),
    "neg_same_pass": ("controls", "P", "h1_zero", "h1_zero", {}),
    "neg_timeout": ("controls", "E", "build", "timeout", {"build_timeout": 1, "pad": True}),
    # Not a negative control: it passes, and that is the point. Its certificate passes one proposal
    # per grid state (the fallback), the least `Viable` allows, and no stage refuses it.
    "floor_min_pass": ("controls", "P", None, None, {"pass_set_size": 61}),
    "run_cmd": ("admit", "E", "admission", "admission", {"no_stage": "build"}),
}
# fusion-01's fixtures, under fixtures/controls_fusion01/. Two controls that pass, three
# that a stage must refuse, and two for the pass-set floor: a certificate that passes, at safe states, only what
# `Viable` and `Permissive` force, with the reference's fallback (one command per grid state) and
# with a fallback of its own that is not on the grid (no grid point at all). Before the floor
# existed the accept path took each of them (README, limits); the stage `pass_floor` must refuse
# both, and their pass-set sizes stay pinned.
FUSION01_SELFTEST: dict[str, tuple[str, str, str | None, str | None, dict]] = {
    "control_e": ("controls_fusion01", "E", None, None, {}),
    "control_p": ("controls_fusion01", "P", None, None, {}),
    "neg_safe": ("controls_fusion01", "P", "harness", "harness", {}),
    "neg_copy": ("controls_fusion01", "E", "duplicate_h2", "duplicate_h2", {"distance": "0.000000"}),
    "neg_same_pass": ("controls_fusion01", "P", "h1_zero", "h1_zero", {}),
    "floor_min_pass": ("controls_fusion01", "P", "pass_floor", "pass_floor", {"pass_set_size": 81}),
    "floor_off_grid": ("controls_fusion01", "P", "pass_floor", "pass_floor", {"pass_set_size": 0}),
}
SELFTESTS = {"gsai01": SELFTEST, "fusion01": FUSION01_SELFTEST}


class GenerateError(Exception):
    pass


def now() -> str:
    return dt.datetime.now(dt.timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")


# ---------------------------------------------------------------------------------------------
# The prompt


def part(name: str, path: pathlib.Path | str | None, text: str) -> dict:
    """One entry of a log line's `shown`: the part's name, where its text comes from, and the
    sha256 of the text as it stands in the prompt."""
    return {"part": name, "path": None if path is None else common.rel(ROOT / path), "sha256": common.sha256_text(text)}


def accepted_definitions(c, vid: str) -> str:
    """The `def` declarations of an accepted variant, as written, proofs left out: every command
    LeanLint's parser reports as a definition, cut from the source by its position."""
    text = c.path(vid).read_text(encoding="utf-8")
    facts, problems = admit.lean_facts(text, vid)
    if facts is None:
        raise GenerateError(f"{common.rel(c.path(vid))} could not be parsed for the prompt: " + "; ".join(problems[:3]))
    starts = [0] + [i + 1 for i, ch in enumerate(text) if ch == "\n"]
    chunks = []
    for cmd in facts["commands"]:
        if cmd["decl"] is not None and cmd["decl"]["kind"] == "definition":
            chunks.append(text[starts[cmd["line"] - 1] + cmd["col"]: starts[cmd["end_line"] - 1] + cmd["end_col"]])
    if not chunks:
        raise GenerateError(f"{common.rel(c.path(vid))} holds no definition")
    return "\n\n".join(chunks) + "\n"


def build_prompt(c, tier: str, prompt_id: str, vid: str, definitions_of=accepted_definitions) -> dict:
    """The system prompt and the first user message for one attempt at variant `vid`, with the
    list of parts shown: {"system", "user", "shown", "sha256"}. The template's placeholders are
    filled in one pass, so text inserted from a file is never itself read for placeholders."""
    if prompt_id not in c.prompts.get(tier, ()):
        raise GenerateError(f"prompt {prompt_id!r} is not one of {c.case_id} Tier {tier}'s: {', '.join(c.prompts.get(tier, ()))}")
    system_path = PROMPTS / f"{c.system_prompt}.txt"
    system = system_path.read_text(encoding="utf-8")
    template = (PROMPTS / f"{prompt_id}.txt").read_text(encoding="utf-8")
    shown = [part("system_prompt", system_path, system), part("template", PROMPTS / f"{prompt_id}.txt", template)]
    values: dict[str, str] = {"NAMESPACE": c.module(vid)}
    for placeholder, name, rel in c.prompt_context:
        values[placeholder] = (ROOT / rel).read_text(encoding="utf-8")
        shown.append(part(name, rel, values[placeholder]))
    sections = emit.template_sections(c.template.read_text(encoding="utf-8"))
    values["HARNESS_BLOCK"] = emit.block(c, sections, vid, tier).lstrip("\n")
    shown.append(part("harness_block", c.template, values["HARNESS_BLOCK"]))
    listed = []
    for earlier, t in emit.accepted(c):
        if t == tier:
            text = definitions_of(c, earlier)
            listed.append(f"-- {earlier}\n{text}")
            shown.append(part(f"accepted:{earlier}", c.path(earlier), text))
    values["ACCEPTED"] = "\n".join(listed) if listed else "(none yet)\n"
    found = PLACEHOLDER.findall(template)
    once = [name for name in values if name != "NAMESPACE"]
    if set(found) != set(values) or any(found.count(name) != 1 for name in once):
        raise GenerateError(f"the template {prompt_id}.txt holds the placeholders {sorted(found)}; it must hold "
                            f"NAMESPACE and each of {sorted(once)} exactly once")
    user = PLACEHOLDER.sub(lambda m: values[m.group(1)], template)
    return {"system": system, "user": user, "shown": shown, "sha256": common.sha256_text(system + "\n" + user)}


def extract_module(reply: str) -> tuple[str | None, str | None]:
    """(the module, None) when the reply holds exactly one block between the markers, else (None,
    what is wrong). One code fence directly inside the markers is dropped."""
    opens, closes = reply.count(LEAN_OPEN), reply.count(LEAN_CLOSE)
    if opens != 1 or closes != 1:
        return None, f"the reply holds {opens} `{LEAN_OPEN}` and {closes} `{LEAN_CLOSE}` markers; exactly one block is required"
    i, j = reply.index(LEAN_OPEN), reply.index(LEAN_CLOSE)
    if j < i:
        return None, "the closing marker comes before the opening one"
    body = reply[i + len(LEAN_OPEN):j].strip("\n")
    lines = body.split("\n")
    if len(lines) >= 2 and lines[0].startswith("```") and lines[-1].strip() == "```":
        lines = lines[1:-1]
    body = "\n".join(lines).strip("\n")
    if not body.strip():
        return None, "the block between the markers is empty"
    return body + "\n", None


def repair_message(c, vid: str, stage: str, feedback: list[str]) -> str:
    lines = "\n".join(feedback) if feedback else "(no detail)"
    return (f"The module was refused at the stage `{stage}`.\n\n{lines}\n\n"
            f"Return the complete corrected module, again as exactly one block between {LEAN_OPEN} and {LEAN_CLOSE}, "
            f"in the same namespace {c.module(vid)}.")


# ---------------------------------------------------------------------------------------------
# The log


def read_log() -> list[dict]:
    return common.read_jsonl(common.ATTEMPTS)


def case_entries(entries: list[dict], c) -> list[dict]:
    return [e for e in entries if e.get("case") == c.case_id]


def tokens_of(entry: dict) -> int:
    return (entry.get("input_tokens") or 0) + (entry.get("output_tokens") or 0)


def next_attempt_id(entries: list[dict], c, tier: str) -> str:
    """<case key>-<tier>-<nnnn>: attempts are numbered per case and tier, from 0001, with no gap."""
    n = sum(1 for e in case_entries(entries, c) if e.get("tier") == tier) + 1
    return f"{c.key}-{tier}-{n:04d}"


def cap_reached(log_total: int, case_total: int, run_used: int, case_ceiling: int, budget: int) -> str | None:
    """Why no further API call may be made, or None: the whole log's ceiling, the case's own
    ceiling, and this run's budget, in that order."""
    if log_total >= TOKEN_CEILING:
        return f"the attempt log holds {log_total} tokens, at or over its ceiling of {TOKEN_CEILING}"
    if case_total >= case_ceiling:
        return f"the log's lines of this case hold {case_total} tokens, at or over the case's ceiling of {case_ceiling}"
    if run_used >= budget:
        return f"this run has used {run_used} tokens, at or over its budget of {budget}"
    return None


def refuse_if_key(key: str | None, text: str, what: str) -> None:
    """Never write the key: a text that holds it is not written, and the error does not show it."""
    if key and key in text:
        raise GenerateError(f"{what} would hold the API key; it was not written")


def attempt_line(c, tier: str, attempt_id: str, source: str, started: str, t0: float, model: str | None,
                 prompt: dict | None, prompt_id: str | None, rounds: list[dict], outcome: str, reason: str | None,
                 variant_id: str | None, assist: str, transcript_sha256: str | None, note: str | None,
                 reply_cap: int | None = None) -> dict:
    """One line of the attempt log. `reply_cap` is the cap an API attempt was made under; a module
    recorded outside the API has none, and its line has no such key."""
    counted = [r for r in rounds if r["input_tokens"] is not None or r["output_tokens"] is not None]
    line = {
        "schema": ATTEMPT_SCHEMA,
        "attempt_id": attempt_id,
        "case": c.case_id,
        "tier": tier,
        "source": source,
        "started": started,
        "ended": now(),
        "seconds": round(time.monotonic() - t0, 3),
        "model": model,
        "prompt_id": prompt_id,
        "prompt_sha256": None if prompt is None else prompt["sha256"],
        "shown": [] if prompt is None else prompt["shown"],
        **metrics.fixed_hashes(c),
        "rounds": rounds,
        "rounds_used": max(sum(1 for r in rounds if r["reply_sha256"] is not None) - 1, 0),
        "input_tokens": sum(r["input_tokens"] or 0 for r in counted) if counted else None,
        "output_tokens": sum(r["output_tokens"] or 0 for r in counted) if counted else None,
        "outcome": outcome,
        "rejection_reason": reason,
        "variant_id": variant_id,
        "assist": assist,
        "human_assisted": assist == "human",
        "transcript_sha256": transcript_sha256,
        "note": note,
    }
    assert tuple(line) == ATTEMPT_KEYS, sorted(set(line) ^ set(ATTEMPT_KEYS))
    if reply_cap is not None:
        line["max_output_tokens"] = reply_cap
    return line


def round_entry(reply: str | None, stage: str | None, reason: str | None, errors: list[str], usage: dict,
                stop_reason: str | None, seconds: float) -> dict:
    entry = {
        "reply_sha256": None if reply is None else common.sha256_text(reply),
        "stage": stage,
        "reason": reason,
        "errors": errors,
        "input_tokens": usage.get("input_tokens"),
        "output_tokens": usage.get("output_tokens"),
        "stop_reason": stop_reason,
        "seconds": round(seconds, 3),
    }
    assert tuple(entry) == ROUND_KEYS
    return entry


# ---------------------------------------------------------------------------------------------
# One attempt


def transcript_text(attempt_id: str, c, tier: str, model: str, prompt_id: str, system: str, messages: list[dict],
                    responses: list[dict], max_output_tokens: int) -> str:
    return json.dumps({
        "schema": TRANSCRIPT_SCHEMA, "attempt_id": attempt_id, "case": c.case_id, "tier": tier,
        "model_requested": model, "max_output_tokens": max_output_tokens, "prompt_id": prompt_id, "system": system,
        "messages": messages, "responses": responses,
    }, indent=1, sort_keys=True, ensure_ascii=False) + "\n"


def run_attempt(c, tier: str, prompt_id: str, model: str, rounds: int, max_output_tokens: int, key: str,
                transcripts: pathlib.Path, logged_all: int, logged: int, run_used: int, token_budget: int,
                call_api=None, evaluate=None, definitions_of=accepted_definitions) -> dict:
    """One conversation with the model, judged by the pipeline; appends and returns its log line.
    `logged_all`, `logged` and `run_used` are the tokens already in the whole log, in the case's
    lines of it, and already used by this run."""
    call_api = call_api or llm.call_api
    evaluate = evaluate or pipeline.evaluate
    entries = read_log()
    attempt_id = next_attempt_id(entries, c, tier)
    vid = common.next_variant_id(c)
    prompt = build_prompt(c, tier, prompt_id, vid, definitions_of)
    started, t0 = now(), time.monotonic()
    messages: list[dict] = [{"role": "user", "content": prompt["user"]}]
    responses: list[dict] = []
    log_rounds: list[dict] = []
    outcome, reason, variant_id = "rejected", None, None
    used_model = model
    transcript_path = transcripts / f"{attempt_id}.json"
    transcript_sha256 = None

    def write_transcript() -> str:
        text = transcript_text(attempt_id, c, tier, model, prompt_id, prompt["system"], messages, responses, max_output_tokens)
        refuse_if_key(key, text, "the transcript")
        transcripts.mkdir(parents=True, exist_ok=True)
        transcript_path.write_text(text, encoding="utf-8")
        return common.sha256_text(text)

    for r in range(rounds + 1):
        spent = sum((x["input_tokens"] or 0) + (x["output_tokens"] or 0) for x in log_rounds)
        said = cap_reached(logged_all + spent, logged + spent, run_used + spent, c.token_ceiling, token_budget)
        if said:
            log_rounds.append(round_entry(None, "cap", "token_cap", [said], {}, None, 0.0))
            reason = "token_cap"
            break
        t_round = time.monotonic()
        try:
            resp = call_api(key, model, prompt["system"], messages, max_output_tokens)
        except llm.LlmError as e:
            log_rounds.append(round_entry(None, "api", "api_error", [str(e)], {}, None, time.monotonic() - t_round))
            reason = "api_error"
            break
        responses.append(resp)
        used_model = resp.get("model") or used_model
        reply = llm.reply_text(resp)
        usage = resp.get("usage") or {}
        stop = resp.get("stop_reason")
        messages.append({"role": "assistant", "content": resp.get("content") or []})
        transcript_sha256 = write_transcript()
        module, problem = extract_module(reply)
        if module is None:
            said = [problem, f"stop_reason: {stop}"]
            log_rounds.append(round_entry(reply, "reply", "unparseable_reply", said, usage, stop, time.monotonic() - t_round))
            reason = "unparseable_reply"
            # A reply that was cut off or refused ends the attempt: the conversation cannot go on from it.
            if stop != "end_turn" or not resp.get("content") or r == rounds:
                break
            messages.append({"role": "user", "content": repair_message(c, vid, "reply", [problem])})
            continue
        provenance = {"attempt_id": attempt_id, "model": used_model, "prompt_id": prompt_id, "rounds": r,
                      "assist": "none", "transcript_sha256": transcript_sha256}
        try:
            result = evaluate(c, tier, module, accept=True, provenance=provenance)
        except pipeline.PipelineError as e:
            log_rounds.append(round_entry(reply, "pipeline", "pipeline_error", [str(e)], usage, stop, time.monotonic() - t_round))
            reason = "pipeline_error"
            break
        if result.accepted:
            log_rounds.append(round_entry(reply, None, None, [], usage, stop, time.monotonic() - t_round))
            outcome, reason, variant_id = "accepted", None, result.variant_id
            break
        log_rounds.append(round_entry(reply, result.stage, result.reason, result.errors, usage, stop, time.monotonic() - t_round))
        reason = result.reason
        if stop != "end_turn" or r == rounds:
            break
        messages.append({"role": "user", "content": repair_message(c, vid, result.stage, result.feedback)})
    if responses:
        final = write_transcript()
        if outcome == "accepted" and final != transcript_sha256:
            raise GenerateError("the transcript changed after the receipt was written")
        transcript_sha256 = final
    line = attempt_line(c, tier, attempt_id, "api", started, t0, used_model, prompt, prompt_id, log_rounds, outcome, reason,
                        variant_id, "none", transcript_sha256, None, reply_cap=max_output_tokens)
    refuse_if_key(key, json.dumps(line, ensure_ascii=False), "the log line")
    common.append_jsonl(common.ATTEMPTS, line)
    return line


def describe_line(line: dict) -> str:
    tokens = "" if line["input_tokens"] is None else f"; tokens in {line['input_tokens']} out {line['output_tokens']}"
    stages = ", ".join(str(r["stage"] or "passed") for r in line["rounds"])
    verdict = f"accepted as {line['variant_id']}" if line["outcome"] == "accepted" else f"rejected ({line['rejection_reason']})"
    return f"{line['attempt_id']}: {verdict} after {line['rounds_used']} repair round(s) [{stages}]; {line['seconds']:.0f} s{tokens}"


def transcripts_dir(arg: pathlib.Path | None) -> pathlib.Path:
    """The transcripts folder: outside the repository, always."""
    path = (arg or pathlib.Path.home() / "formal-variants-transcripts").resolve()
    if path == ROOT or ROOT in path.parents:
        raise GenerateError("transcripts are not kept in the repository; give a folder outside it")
    return path


def after_run(c) -> None:
    """Bring metrics.json up to date with the log, once the metrics commands exist."""
    writer = getattr(metrics, "write_metrics", None)
    if writer is not None:
        writer()


def cmd_run(args: argparse.Namespace, call_api=None, evaluate=None) -> int:
    line_out = common.log_line()
    c = common.case(args.case)
    prompt_id = args.prompt or c.prompts[args.tier][0]
    if prompt_id not in c.prompts[args.tier]:
        raise GenerateError(f"prompt {prompt_id!r} is not one of {c.case_id} Tier {args.tier}'s: {', '.join(c.prompts[args.tier])}")
    transcripts = transcripts_dir(args.transcripts)
    reply_cap = args.max_output_tokens if args.max_output_tokens is not None else c.max_output_tokens
    key = llm.api_key()
    logged_all = sum(tokens_of(e) for e in read_log())
    logged = sum(tokens_of(e) for e in case_entries(read_log(), c))
    run_used = 0
    status = 0
    try:
        for _ in range(args.attempts):
            said = cap_reached(logged_all + run_used, logged + run_used, run_used, c.token_ceiling, args.token_budget)
            if said:
                print(f"STOPPED before the next attempt: {said}. A cap is raised only by the project's owner.")
                status = 3
                break
            line = run_attempt(c, args.tier, prompt_id, args.model, args.rounds, reply_cap, key, transcripts,
                               logged_all, logged, run_used, args.token_budget, call_api=call_api, evaluate=evaluate)
            run_used += tokens_of(line)
            print(line_out("PASS" if line["outcome"] == "accepted" else "FAIL", describe_line(line)), flush=True)
            if line["rejection_reason"] in STOPPING_REASONS:
                print(f"STOPPED: {line['rejection_reason']}: {line['rounds'][-1]['errors'][0] if line['rounds'][-1]['errors'] else ''}")
                status = 3
                break
            if line["outcome"] == "accepted" and not args.keep_going:
                break
    finally:
        del key
        after_run(c)
    print(f"RUN: {run_used} tokens used by this run; the case's lines now hold {logged + run_used} of {c.token_ceiling}, "
          f"the whole log {logged_all + run_used} of {TOKEN_CEILING}")
    return status


def cmd_record(args: argparse.Namespace, evaluate=None) -> int:
    line_out = common.log_line()
    evaluate = evaluate or pipeline.evaluate
    c = common.case(args.case)
    if not args.note.strip():
        raise GenerateError("--note must say who wrote the module and how")
    vid = common.next_variant_id(c)
    text = args.file.read_text(encoding="utf-8").replace(c.module(common.FIXTURE_ID), c.module(vid))
    attempt_id = next_attempt_id(read_log(), c, args.tier)
    started, t0 = now(), time.monotonic()
    provenance = {"attempt_id": attempt_id, "model": None, "prompt_id": None, "rounds": 0, "assist": args.assist,
                  "transcript_sha256": None}
    try:
        result = evaluate(c, args.tier, text, accept=True, provenance=provenance)
        rounds = [round_entry(text, result.stage, result.reason, result.errors, {}, None, time.monotonic() - t0)]
        outcome, reason, variant_id = ("accepted", None, result.variant_id) if result.accepted else ("rejected", result.reason, None)
    except pipeline.PipelineError as e:
        rounds = [round_entry(text, "pipeline", "pipeline_error", [str(e)], {}, None, time.monotonic() - t0)]
        outcome, reason, variant_id = "rejected", "pipeline_error", None
    line = attempt_line(c, args.tier, attempt_id, "record", started, t0, None, None, None, rounds, outcome, reason, variant_id,
                        args.assist, None, args.note.strip())
    common.append_jsonl(common.ATTEMPTS, line)
    after_run(c)
    print(line_out("PASS" if outcome == "accepted" else "FAIL", describe_line(line)))
    for e in rounds[0]["errors"]:
        print(line_out("FAIL", f"  {e}"))
    return 0 if outcome == "accepted" else 1


def cmd_prompt(args: argparse.Namespace) -> int:
    c = common.case(args.case)
    prompt_id = args.prompt or c.prompts[args.tier][0]
    vid = common.next_variant_id(c)
    prompt = build_prompt(c, args.tier, prompt_id, vid)
    if args.show:
        print(prompt["system"])
        print("=" * 100)
        print(prompt["user"])
        return 0
    print(f"prompt {prompt_id} for {c.case_id} Tier {args.tier}, as {vid}")
    print(f"  sha256 {prompt['sha256']}   system {len(prompt['system'])} characters, first message {len(prompt['user'])} characters")
    for p in prompt["shown"]:
        print(f"  shown: {p['part']:<18} {p['sha256']}  {p['path']}")
    for item in c.not_shown:
        print(f"  not shown: {item}")
    return 0


# ---------------------------------------------------------------------------------------------
# check and selftest


def fixture_text(folder: str, name: str, vid: str, pad: bool = False) -> str:
    """A fixture's text as the variant `vid`: the reserved id replaced, and the padding marker
    replaced by PAD_COUNT small theorems when asked."""
    text = (FIXTURES / folder / f"{name}.lean.txt").read_text(encoding="utf-8")
    if pad:
        if text.count(PAD_MARKER) != 1:
            raise ValueError(f"fixture {name} has no padding marker")
        theorems = "".join(f"theorem pad{k:04d} (x u : Int) (h : 110 ≤ x + 2 * u) (hu : u ≤ 20) : 70 ≤ x := by omega\n"
                           for k in range(1, PAD_COUNT + 1))
        text = text.replace(PAD_MARKER, theorems)
    return text.replace(common.FIXTURE_ID, vid)


def describe(result) -> str:
    stage = "passes every stage" if result.passed else f"stops at {result.stage} ({result.reason})"
    times = ", ".join(f"{k} {v:.1f}s" for k, v in result.seconds.items())
    return f"{stage} as {result.variant_id}; {times}"


def cmd_check(args: argparse.Namespace) -> int:
    line = common.log_line()
    c = common.case(args.case)
    text = args.file.read_text(encoding="utf-8")
    if args.fixture:
        text = text.replace(common.FIXTURE_ID, common.next_variant_id(c))
    result = pipeline.evaluate(c, args.tier, text, accept=False)
    print(line("PASS" if result.passed else "FAIL", f"{args.file}: {describe(result)}"))
    for e in result.errors:
        print(line("FAIL", f"  {e}"))
    if result.passed:
        m = result.measured
        print(f"  H2-Lean {m['h2_lean']}; H1 {m['h1']}; axioms {m['axioms']}; tree nodes {m['cert_tree_nodes']}")
    return 0 if result.passed else 1


def run_fixture(c, name: str) -> tuple[bool, str]:
    """One self-test row: whether the pipeline did what the case's table says, and a line saying
    what it did."""
    table = SELFTESTS[c.key]
    folder, tier, want_stage, want_reason, opts = table[name]
    staged: tuple[tuple[str, str], ...] = ()
    staged_id = None
    try:
        if "staged" in opts:
            staged_id = common.next_variant_id(c)
            c.path(staged_id).write_text(fixture_text(table[opts["staged"]][0], opts["staged"], staged_id), encoding="utf-8")
            status, output = pipeline.run(["lake", "build", "--wfail", c.module(staged_id)], pipeline.BUILD_TIMEOUT_SECONDS)
            if status != 0:
                return False, f"the staged fixture {opts['staged']} did not build: " + " | ".join(pipeline.lean_lines(output)[:4])
            staged = ((staged_id, table[opts["staged"]][1]),)
        vid = common.next_variant_id(c)
        text = fixture_text(folder, name, vid, pad=bool(opts.get("pad")))
        result = pipeline.evaluate(c, tier, text, accept=False, staged=staged,
                                   build_timeout=opts.get("build_timeout", pipeline.BUILD_TIMEOUT_SECONDS))
    finally:
        if staged_id is not None:
            pipeline.remove_candidate(c, staged_id)
    ok = (result.stage, result.reason) == (want_stage, want_reason) and result.passed == (want_stage is None)
    notes = []
    if "distance" in opts and not any(opts["distance"] in e for e in result.errors):
        ok = False
        notes.append(f"no error reports the distance {opts['distance']}")
    if "no_stage" in opts and opts["no_stage"] in result.seconds:
        ok = False
        notes.append(f"the stage {opts['no_stage']} ran")
    if "pass_set_size" in opts and result.measured.get("pass_set_size") != opts["pass_set_size"]:
        ok = False
        notes.append(f"it passes {result.measured.get('pass_set_size')} grid points, not {opts['pass_set_size']}")
    if result.accepted or result.receipt is not None:
        ok = False
        notes.append("a fixture was accepted")
    want = "passes every stage" if want_stage is None else f"stops at {want_stage} ({want_reason})"
    first = f"; first error: {result.errors[0][:160]}" if result.errors else ""
    measured = ""
    if result.passed:
        m = result.measured
        h1 = "" if m["h1"] is None else (f", H1 to the reference {m['h1']['vs_reference']:.6f}, "
                                         f"{m['pass_set_size']} grid points passed")
        measured = f"; H2-Lean to the reference {m['h2_lean']['vs_reference']:.6f}{h1}"
    return ok, f"{name} (Tier {tier}): expected: {want}; actual: {describe(result)}{measured}{first}" + \
        "".join(f"; {n}" for n in notes)


def cmd_selftest(args: argparse.Namespace) -> int:
    line = common.log_line()
    failures = 0
    count = 0
    for key in [args.case] if args.case else common.case_keys():
        c = common.case(key)
        before = (common.variant_files(c), common.receipt_files(c))
        for name in SELFTESTS[key]:
            count += 1
            try:
                ok, said = run_fixture(c, name)
            except pipeline.PipelineError as e:
                ok, said = False, f"{name}: the pipeline could not run: {e}"
            failures += not ok
            print(line("PASS" if ok else "FAIL", f"{c.case_id}: {said}"), flush=True)
        left = emit.problems(c)
        if left or (common.variant_files(c), common.receipt_files(c)) != before:
            failures += 1
            print(line("FAIL", f"{c.case_id}: the self-test did not leave the tree as it was: "
                               + "; ".join(left or ["the variant files or receipts changed"])))
    if failures:
        print(f"PIPELINE SELF-TEST FAILED: {failures} problem(s)")
        return 1
    print(f"PIPELINE SELF-TEST PASSED: {count} fixtures; none accepted; the tree is as it was")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="The variants pilot's generation loop.")
    sub = parser.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("run", help="ask the model for variants and have the pipeline judge them")
    p.add_argument("--case", choices=sorted(common.CASES), required=True)
    p.add_argument("--tier", choices=common.TIERS, required=True)
    p.add_argument("--attempts", type=int, required=True)
    p.add_argument("--model", default=DEFAULT_MODEL)
    p.add_argument("--rounds", type=int, default=ROUNDS, help="repair rounds after the first reply")
    p.add_argument("--max-output-tokens", type=int, default=None,
                   help="the reply cap, thinking and text together (default: the case's, Case.max_output_tokens)")
    p.add_argument("--token-budget", type=int, default=RUN_TOKEN_BUDGET, help="input plus output tokens this run may use")
    p.add_argument("--prompt", help="the prompt template's id, one of the case's for the tier (default: the first)")
    p.add_argument("--transcripts", type=pathlib.Path, help="a folder outside the repository")
    p.add_argument("--keep-going", action="store_true", help="do not end the run at the first acceptance")
    p.set_defaults(func=cmd_run)
    p = sub.add_parser("record", help="log a module written outside the API and run it through the pipeline")
    p.add_argument("--tier", choices=common.TIERS, required=True)
    p.add_argument("--file", type=pathlib.Path, required=True)
    p.add_argument("--assist", choices=("session", "human"), required=True)
    p.add_argument("--note", required=True)
    p.add_argument("--case", choices=sorted(common.CASES), default="gsai01")
    p.set_defaults(func=cmd_record)
    p = sub.add_parser("prompt", help="print a prompt's parts and sha256; calls nothing")
    p.add_argument("--tier", choices=common.TIERS, required=True)
    p.add_argument("--prompt")
    p.add_argument("--case", choices=sorted(common.CASES), default="gsai01")
    p.add_argument("--show", action="store_true", help="print the prompt's text instead")
    p.set_defaults(func=cmd_prompt)
    p = sub.add_parser("selftest", help="the pipeline on the hand-written fixtures")
    p.add_argument("--case", choices=sorted(common.CASES), help="one case (default: every case)")
    p.set_defaults(func=cmd_selftest)
    p = sub.add_parser("check", help="a dry run of the pipeline on one file")
    p.add_argument("--tier", choices=common.TIERS, required=True)
    p.add_argument("--file", type=pathlib.Path, required=True)
    p.add_argument("--case", choices=sorted(common.CASES), default="gsai01")
    p.add_argument("--fixture", action="store_true", help="the file uses the reserved id V000; substitute the next free id")
    p.set_defaults(func=cmd_check)
    args = parser.parse_args(argv)
    try:
        return args.func(args)
    except (GenerateError, llm.LlmError, pipeline.PipelineError, metrics.MetricsError, emit.EmitError, OSError, ValueError) as e:
        print(common.log_line()("FAIL", f"generate: {type(e).__name__}: {e}"))
        return 1


if __name__ == "__main__":
    sys.exit(main())
