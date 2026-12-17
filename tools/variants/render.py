#!/usr/bin/env python3
"""The loop that asks a language model for Python renderings of accepted variants (README section 12).

    python3 -I -B tools/variants/render.py run --case gsai01|fusion01 [--variant V<nnn>] [--attempts N]
        [--model M] [--token-budget N] [--transcripts DIR]
    python3 -I -B tools/variants/render.py prompt --case K --variant V<nnn> [--show]
    python3 -I -B tools/variants/render.py status

A rendering is a Python transliteration of one accepted variant's `cert` (and, for Tier P, its
`fallback`). The model is asked to transliterate, not to design. It is outside the trusted base:
only the fixed checks accept a rendering, and nothing the model says about its module is read.

One attempt is one conversation about one variant: the first reply, then at most ROUNDS repair
messages. A reply must hold exactly one module between `<<<PYTHON>>>` and `<<<END PYTHON>>>`. The
module is judged by tools/variants/render_check.py: admitted on its parsed syntax
(tools/variants/pyadmit.py), then run in a child process and compared with Lean at every point of
the case's rendering grid. A refusal goes back as the next message, with the stage and, for a
disagreement, each class with its count and one point as an example. A rendering is accepted
only if every point agrees. Then its file (tools/variants/renderings/<case>/v<nnn>.py) and its
receipt (tools/variants/render_receipts/<case>/V<nnn>.json) are written. The accepted variant's
own receipt is not touched: a rendering has a record of its own.

The prompt holds the system prompt (the Python subset and the reply's form), the case's legacy
Lean module and the variant's module, both verbatim, and the contract. It holds no rendering: not
the reference's, not another variant's, not a fixture. `prompt` prints the parts and their sha256
and calls nothing.

Every attempt is one line of tools/variants/render_attempts.jsonl
(formal-variants-render-attempt/1), appended and never rewritten. It holds no prompt text and no
reply text; the transcript goes outside the repository, and the line carries its sha256.

Tokens. Every call counts toward the whole log's ceiling (common.TOKEN_CEILING, the variants' log
and this one together), toward the case's ceiling (Case.token_ceiling, both logs' lines of the
case), and toward the budget of this run (RUN_TOKEN_BUDGET; `--token-budget` can lower it and
cannot raise it). Before each call the loop reserves the reply cap plus an estimate of the call's
input, and makes the call only if that fits under all three. The estimate is not a bound, so
this does not guarantee that no ceiling or budget is passed: a call whose real input exceeds
the estimate can pass one. The variants' loop, which reserved nothing, could pass one by a
single call. A call that does not fit ends the attempt
with the reason `token_cap` and stops the run. The reply cap is REPLY_CAP for both cases.

A run stops, besides, on an API error (a request that fails or times out is not retried, and
its tokens are not in the log), on a failure of the exporters, on a failure of the judging itself
after a call was made (`pipeline_error`: the call is logged with its tokens all the same), and
when the case's last two
attempts both ended with a reply cut off at the reply cap now in force. That rule is read from
the log, so a run started after two such attempts makes no call; it lifts only when the cap is
changed. A variant gets at most ATTEMPTS_PER_VARIANT attempts.

The key is read by llm.api_key and never printed, logged or written. Needs `lake` on PATH and a
built tree. Stdlib only.
"""
from __future__ import annotations

import argparse
import datetime as dt
import importlib.util
import json
import math
import pathlib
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
emit = common.sibling("emit")
llm = common.sibling("llm")
pyadmit = common.sibling("pyadmit")
render_check = common.sibling("render_check")
ROOT = common.ROOT
PROMPTS = common.VARIANTS / "prompts"

DEFAULT_MODEL = "claude-fable-5-1"
ROUNDS = 2                    # repair messages after the first reply
ATTEMPTS_PER_VARIANT = common.RENDER_ATTEMPTS_PER_VARIANT
REPLY_CAP = common.RENDER_REPLY_CAP  # 16,000 for both cases: the request's max_tokens, thinking and text together
RUN_TOKEN_BUDGET = 400_000
# A token is assumed to be at least this many characters of a prompt, for the estimate of a first
# call's input.
# The variants' prompts measured 2.0; a smaller number makes the estimate err high.
CHARS_PER_TOKEN = 1.5
PY_OPEN, PY_CLOSE = "<<<PYTHON>>>", "<<<END PYTHON>>>"
SYSTEM_PROMPT = "render_system"
TRANSCRIPT_SCHEMA = "formal-variants-render-transcript/1"
STOPPING_REASONS = ("api_error", "token_cap", "pipeline_error")
NOT_SHOWN = (
    "any rendering: the authored reference renderings, the renderings accepted so far, the fixtures",
    "the rendering grid and Lean's answers on it, except through a refusal's examples",
    "the H1 grid, the calibration sets and the thresholds",
)


class RenderError(Exception):
    pass


def now() -> str:
    return dt.datetime.now(dt.timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")


# ---------------------------------------------------------------------------------------------
# The prompt


def legacy_path(c) -> str:
    found = [path for _placeholder, name, path in c.prompt_context if name == "legacy_module"]
    if len(found) != 1:
        raise RenderError(f"{c.key} names no legacy module to show")
    return found[0]


def contract(c, tier: str) -> str:
    """The functions a rendering must define, as the prompt states them."""
    action = "an integer" if len(c.render_action) == 1 else f"a tuple ({', '.join(c.render_action)}) of {len(c.render_action)} integers"
    lines = [f"  def cert({', '.join(pyadmit.parameters(c, 'cert'))})      returns True or False"]
    if tier == "P":
        lines.append(f"  def fallback({', '.join(pyadmit.parameters(c, 'fallback'))})      returns {action}")
    return "\n".join(lines)


def part(name: str, path: pathlib.Path | str | None, text: str) -> dict:
    return {"part": name, "path": None if path is None else common.rel(ROOT / path), "sha256": common.sha256_text(text)}


def build_prompt(c, vid: str, tier: str) -> dict:
    """The system prompt and the first message for a rendering of variant `vid`, with the parts
    shown: {"system", "user", "shown", "sha256", "prompt_id"}."""
    prompt_id = f"render_{c.key}"
    system_path, template_path = PROMPTS / f"{SYSTEM_PROMPT}.txt", PROMPTS / f"{prompt_id}.txt"
    system, template = system_path.read_text(encoding="utf-8"), template_path.read_text(encoding="utf-8")
    legacy = (ROOT / legacy_path(c)).read_text(encoding="utf-8")
    variant = c.path(vid).read_text(encoding="utf-8")
    values = {
        "LEGACY": legacy, "VARIANT": variant, "NAMESPACE": c.module(vid), "TIER": tier, "CONTRACT": contract(c, tier),
        "FALLBACK_NOTE": (" `fallback` must return, at every state, exactly what the Lean `fallback` returns." if tier == "P" else
                          " A Tier E variant has no fallback of its own: define no `fallback`."),
        "AND_FALLBACK": " and `fallback`" if tier == "P" else "",
    }
    pieces = template.split("@@")
    if len(pieces) % 2 == 0 or set(pieces[1::2]) != set(values) or any(pieces[1::2].count(k) != 1 for k in ("LEGACY", "VARIANT", "CONTRACT")):
        raise RenderError(f"the template {prompt_id}.txt does not hold exactly the placeholders {sorted(values)}")
    # one pass: text inserted from a file is never itself read for placeholders
    user = "".join(piece if i % 2 == 0 else values[piece] for i, piece in enumerate(pieces))
    shown = [part("system_prompt", system_path, system), part("template", template_path, template),
             part("legacy_module", legacy_path(c), legacy), part(f"variant:{vid}", c.path(vid), variant)]
    return {"system": system, "user": user, "shown": shown, "sha256": common.sha256_text(system + "\n" + user), "prompt_id": prompt_id}


def extract_module(reply: str) -> tuple[str | None, str | None]:
    """(the module, None) when the reply holds exactly one block between the markers, else (None,
    what is wrong). One code fence directly inside the markers is dropped."""
    opens, closes = reply.count(PY_OPEN), reply.count(PY_CLOSE)
    if opens != 1 or closes != 1:
        return None, f"the reply holds {opens} `{PY_OPEN}` and {closes} `{PY_CLOSE}` markers; exactly one block is required"
    i, j = reply.index(PY_OPEN), reply.index(PY_CLOSE)
    if j < i:
        return None, "the closing marker comes before the opening one"
    lines = reply[i + len(PY_OPEN):j].strip("\n").split("\n")
    if len(lines) >= 2 and lines[0].startswith("```") and lines[-1].strip() == "```":
        lines = lines[1:-1]
    body = "\n".join(lines).strip("\n")
    if not body.strip():
        return None, "the block between the markers is empty"
    return body + "\n", None


SAID = {
    render_check.PY_PASSES: "your `cert` returns True where Lean's returns False",
    render_check.PY_FALLS_BACK: "your `cert` returns False where Lean's returns True",
}


def feedback(c, verdict: dict) -> list[str]:
    """What a refusal says to the model: the stage's reason for an admission refusal, a time-out
    or a crash; for a disagreement, each class with its count and one point."""
    result = verdict.get("result")
    if result is None:
        return [str(verdict["reason"])]
    names = (*c.render_state, *c.render_action)
    lines = [f"Compared at {result['records']} states and actions. Every one must agree; these do not:"]
    for cls, count in result["classes"].items():
        if cls == render_check.AGREE:
            continue
        if cls.startswith(render_check.OUTPUT_MISMATCH):
            what = "the gate decides as Lean's does, but these differ from Lean's: " + cls[len(render_check.OUTPUT_MISMATCH):]
        elif cls.startswith(render_check.PY_ERROR):
            kind = cls[len(render_check.PY_ERROR):]
            what = ("`cert` returned something that is not True or False" if kind == "NonBoolGate" else
                    "`fallback` returned something that is not the action's shape" if kind == "FallbackShape" else f"the module raised {kind}")
        elif cls.startswith(render_check.PY_REJECTS_COVERED):
            what = "the module raised a ValueError"
        else:
            what = SAID[cls]
        _index, point = result["examples"][cls]
        lines.append(f"- {count} point(s): {what}; for example at " + ", ".join(f"{n} = {v}" for n, v in zip(names, point)))
    return lines


def repair_message(stage: str, lines: list[str]) -> str:
    return (f"The module was refused at the stage `{stage}`.\n\n" + "\n".join(lines) +
            f"\n\nReturn the complete corrected module, again as exactly one block between {PY_OPEN} and {PY_CLOSE}.")


# ---------------------------------------------------------------------------------------------
# The log, the receipt and the caps


def read_log() -> list[dict]:
    return common.read_jsonl(common.RENDER_ATTEMPTS)


def attempts_of(log: list[dict], c, vid: str) -> list[dict]:
    return [e for e in log if e.get("case") == c.case_id and e.get("variant_id") == vid]


def next_attempt_id(log: list[dict], c, vid: str) -> str:
    """<case key>-R-<variant>-<nn>: a variant's rendering attempts are numbered from 01, no gap."""
    return f"{c.key}-R-{vid}-{len(attempts_of(log, c, vid)) + 1:02d}"


def pending(c, only: str | None = None) -> list[tuple[str, str]]:
    """(variant id, tier) of the accepted variants that have no rendering and attempts left, in
    acceptance order."""
    log = read_log()
    done = set(common.render_receipt_files(c))
    out = [(vid, tier) for vid, tier in emit.accepted(c)
           if vid not in done and len(attempts_of(log, c, vid)) < ATTEMPTS_PER_VARIANT and (only is None or vid == only)]
    if only is not None and not out:
        raise RenderError(f"{only} is not an accepted variant of {c.case_id} with no rendering and an attempt left")
    return out


def first_call_estimate(system: str, user: str) -> int:
    """An estimate of the input tokens of an attempt's first call, from the prompt's length. It is
    meant to err high and did on every logged call; it is not a bound."""
    return math.ceil((len(system) + len(user)) / CHARS_PER_TOKEN)


def cap_reached(all_total: int, case_total: int, run_used: int, case_ceiling: int, budget: int, reserve: int) -> str | None:
    """Why the next call may not be made, or None. `reserve` is what is set aside for the call, the
    reply cap plus an estimate of its input: it must fit under the whole log's ceiling, the case's
    and the run's budget. No limit is passed as long as the input stays under its estimate."""
    for used, limit, what in ((all_total, common.TOKEN_CEILING, "the whole log's ceiling"), (case_total, case_ceiling, "the case's ceiling"),
                              (run_used, budget, "this run's budget")):
        if used + reserve > limit:
            return f"{used} tokens are used of {what} of {limit}, and the next call may cost up to {reserve}"
    return None


def refuse_if_key(key: str | None, text: str, what: str) -> None:
    """Never write the key: a text that holds it is not written, and the error does not show it."""
    if key and key in text:
        raise RenderError(f"{what} would hold the API key; it was not written")


def cut_off(entry: dict) -> bool:
    """Did the attempt end with a reply stopped at the reply cap?"""
    replies = [r for r in entry.get("rounds", []) if r.get("reply_sha256")]
    return entry.get("outcome") != "accepted" and bool(replies) and replies[-1].get("stop_reason") == "max_tokens"


def two_cut_offs(c) -> bool:
    """Do the case's last two rendering attempts both end with a reply cut off at the reply cap now
    in force? Then no further call is made for the case, in this run or in a later one. The log
    decides, so the rule holds across starts; a line logged under another cap does not count, so
    a cap that is changed lifts the stop by itself."""
    lines = [e for e in read_log() if e.get("case") == c.case_id]
    return len(lines) >= 2 and all(cut_off(e) and e.get("max_output_tokens") == REPLY_CAP for e in lines[-2:])


CUT_OFF_STOP = "STOPPED: the case's last two rendering attempts ended with the reply cut off at the reply cap of {cap} tokens"


def receipt_problems(receipt: object) -> list[str]:
    """How an object departs from a rendering receipt."""
    if not isinstance(receipt, dict):
        return ["not an object"]
    missing, extra = sorted(set(common.RENDER_RECEIPT_KEYS) - set(receipt)), sorted(set(receipt) - set(common.RENDER_RECEIPT_KEYS))
    if missing or extra:
        return [f"keys differ (missing {missing}, unknown {extra})"]
    r = receipt
    out = []

    def is_hash(v: object) -> bool:
        return isinstance(v, str) and len(v) == 64 and all(ch in "0123456789abcdef" for ch in v)

    if r["schema"] != common.RENDER_RECEIPT_SCHEMA:
        out.append(f"schema is not {common.RENDER_RECEIPT_SCHEMA}")
    if not (isinstance(r["variant_id"], str) and common.VARIANT_ID_RE.fullmatch(r["variant_id"])) or r["tier"] not in common.TIERS:
        out.append("variant_id is not V<nnn> or tier is not E or P")
    for key in ("rendering_sha256", "variant_source_sha256", "prompt_sha256", "transcript_sha256", "export_sha256"):
        if not is_hash(r[key]):
            out.append(f"{key} is not a sha256")
    if r["provenance"] not in common.RENDER_PROVENANCE:
        out.append(f"provenance is not one of {list(common.RENDER_PROVENANCE)}")
    grid = r["grid"]
    parts = render_check.GRID_PARTS
    if not (isinstance(grid, dict) and set(grid) == {"points", *parts} and all(type(v) is int and v >= 0 for v in grid.values())
            and sum(grid[k] for k in parts) == grid["points"]):
        out.append(f"grid is not {{points, {', '.join(parts)}}} with the parts adding up")
    elif r["classes"] != {render_check.AGREE: grid["points"]}:
        out.append("classes is not AGREE at every point of the grid")
    if type(r["rounds"]) is not int or r["rounds"] < 0 or not isinstance(r["rendering"], str) or not isinstance(r["attempt_id"], str):
        out.append("rounds, rendering or attempt_id is malformed")
    return out


# ---------------------------------------------------------------------------------------------
# One attempt


def run_attempt(c, vid: str, tier: str, diff: dict, model: str, key: str, transcripts: pathlib.Path, all_total: int,
                case_total: int, run_used: int, budget: int, call_api=None, check=None) -> dict:
    """One conversation about one variant's rendering, judged by render_check; appends and returns
    its log line. `all_total`, `case_total` and `run_used` are the tokens already counted against
    the whole log's ceiling, the case's, and this run's budget."""
    call_api = call_api or llm.call_api
    check = check or render_check.check_rendering
    log = read_log()
    attempt_id = next_attempt_id(log, c, vid)
    prompt = build_prompt(c, vid, tier)
    started, t0 = now(), time.monotonic()
    messages: list[dict] = [{"role": "user", "content": prompt["user"]}]
    responses: list[dict] = []
    rounds: list[dict] = []
    outcome, reason, rendering_sha256, transcript_sha256 = "rejected", None, None, None
    used_model = model
    estimate = first_call_estimate(prompt["system"], prompt["user"])
    export_sha256 = common.sha256_file(c.diff_export)
    variant_source_sha256 = common.sha256_file(c.path(vid))

    def entry(reply, stage, why, errors, usage, stop, seconds) -> dict:
        e = {"reply_sha256": None if reply is None else common.sha256_text(reply), "stage": stage, "reason": why, "errors": errors,
             "input_tokens": usage.get("input_tokens"), "output_tokens": usage.get("output_tokens"), "stop_reason": stop,
             "seconds": round(seconds, 3)}
        assert tuple(e) == common.ROUND_KEYS
        return e

    def write_transcript() -> str:
        text = json.dumps({"schema": TRANSCRIPT_SCHEMA, "attempt_id": attempt_id, "case": c.case_id, "variant_id": vid, "tier": tier,
                           "model_requested": model, "max_output_tokens": REPLY_CAP, "prompt_id": prompt["prompt_id"],
                           "system": prompt["system"], "messages": messages, "responses": responses},
                          indent=1, sort_keys=True, ensure_ascii=False) + "\n"
        refuse_if_key(key, text, "the transcript")
        transcripts.mkdir(parents=True, exist_ok=True)
        (transcripts / f"{attempt_id}.json").write_text(text, encoding="utf-8")
        return common.sha256_text(text)

    for r in range(ROUNDS + 1):
        spent = sum((x["input_tokens"] or 0) + (x["output_tokens"] or 0) for x in rounds)
        said = cap_reached(all_total + spent, case_total + spent, run_used + spent, c.token_ceiling, budget, estimate + REPLY_CAP)
        if said:
            rounds.append(entry(None, "cap", "token_cap", [said], {}, None, 0.0))
            reason = "token_cap"
            break
        t_round = time.monotonic()
        try:
            resp = call_api(key, model, prompt["system"], messages, REPLY_CAP)
        except llm.LlmError as e:
            rounds.append(entry(None, "api", "api_error", [str(e)], {}, None, time.monotonic() - t_round))
            reason = "api_error"
            break
        # A call has been made. Whatever goes wrong from here to the end of the round, the round is
        # logged with the call's tokens (`pipeline_error`, which stops the run): no call is left out
        # of the log.
        responses.append(resp)
        usage, stop, reply, logged = {}, None, None, len(rounds)
        try:
            if not isinstance(resp, dict):
                raise RenderError("the API's reply is not a JSON object")
            usage = resp.get("usage") if isinstance(resp.get("usage"), dict) else {}
            stop = resp.get("stop_reason")
            used_model = resp.get("model") or used_model
            reply = llm.reply_text(resp)
            messages.append({"role": "assistant", "content": resp.get("content") or []})
            transcript_sha256 = write_transcript()
            module, problem = extract_module(reply)
            if module is None:
                rounds.append(entry(reply, "reply", "unparseable_reply", [problem, f"stop_reason: {stop}"], usage, stop, time.monotonic() - t_round))
                reason = "unparseable_reply"
                if stop != "end_turn" or not resp.get("content") or r == ROUNDS:
                    break
                said_lines, stage = [problem], "reply"
            else:
                verdict = check(module, c, tier, vid, diff)
                if verdict["ok"]:
                    accept(c, vid, tier, module, diff, verdict, attempt_id, used_model, prompt, r, transcript_sha256, export_sha256,
                           variant_source_sha256)
                    rounds.append(entry(reply, None, None, [], usage, stop, time.monotonic() - t_round))
                    outcome, reason, rendering_sha256 = "accepted", None, common.sha256_text(module)
                    break
                stage = {"admission": "py_admission"}.get(verdict["stage"], verdict["stage"])
                said_lines = feedback(c, verdict)
                rounds.append(entry(reply, stage, stage, pipeline_clip(said_lines), usage, stop, time.monotonic() - t_round))
                reason = stage
                if stop != "end_turn" or r == ROUNDS:
                    break
            message = repair_message(stage, said_lines)
            messages.append({"role": "user", "content": message})
            # the next call's input: everything sent and received so far, and the new message
            estimate = (usage.get("input_tokens") or estimate) + (usage.get("output_tokens") or 0) + math.ceil(len(message) / CHARS_PER_TOKEN)
        except Exception as e:  # noqa: BLE001 - the judging failed to run; the call is logged all the same
            del rounds[logged:]
            said = f"{type(e).__name__}: {e}"[:400]
            if key and key in said:
                said = f"{type(e).__name__}: the message is withheld, since it holds the API key"
            rounds.append(entry(reply if isinstance(reply, str) else None, "pipeline", "pipeline_error", [said],
                                usage if isinstance(usage, dict) else {}, stop if isinstance(stop, str) else None, time.monotonic() - t_round))
            outcome, reason, rendering_sha256 = "rejected", "pipeline_error", None
            break
    note = None
    if responses:
        try:
            final = write_transcript()
            if outcome == "accepted" and final != transcript_sha256:
                raise RenderError("the transcript changed after the receipt was written")
            transcript_sha256 = final
        except Exception as e:  # noqa: BLE001 - the attempt's calls are logged whatever happens to the transcript
            outcome, reason, rendering_sha256 = "rejected", "pipeline_error", None
            note = f"the transcript could not be written at the end: {type(e).__name__}"
    counted = [x for x in rounds if x["input_tokens"] is not None or x["output_tokens"] is not None]
    line = {
        "schema": common.RENDER_ATTEMPT_SCHEMA, "attempt_id": attempt_id, "case": c.case_id, "variant_id": vid, "tier": tier,
        "source": "api", "started": started, "ended": now(), "seconds": round(time.monotonic() - t0, 3), "model": used_model,
        "prompt_id": prompt["prompt_id"], "prompt_sha256": prompt["sha256"], "shown": prompt["shown"], "export_sha256": export_sha256,
        "variant_source_sha256": variant_source_sha256, "max_output_tokens": REPLY_CAP, "rounds": rounds,
        "rounds_used": max(sum(1 for x in rounds if x["reply_sha256"] is not None) - 1, 0),
        "input_tokens": sum(x["input_tokens"] or 0 for x in counted) if counted else None,
        "output_tokens": sum(x["output_tokens"] or 0 for x in counted) if counted else None,
        "outcome": outcome, "rejection_reason": reason, "rendering_sha256": rendering_sha256, "transcript_sha256": transcript_sha256,
        "note": note,
    }
    assert tuple(line) == common.RENDER_ATTEMPT_KEYS, sorted(set(line) ^ set(common.RENDER_ATTEMPT_KEYS))
    refuse_if_key(key, json.dumps(line, ensure_ascii=False), "the log line")
    common.append_jsonl(common.RENDER_ATTEMPTS, line)
    return line


def pipeline_clip(lines: list[str]) -> list[str]:
    return [line[:400] for line in lines[:12]]


def accept(c, vid: str, tier: str, module: str, diff: dict, verdict: dict, attempt_id: str, model: str, prompt: dict, rounds: int,
           transcript_sha256: str, export_sha256: str, variant_source_sha256: str) -> None:
    """Write an accepted rendering's file and its receipt. The variant's own receipt is not touched."""
    path = c.rendering_path(vid)
    grid = diff["grid"]
    receipt = {
        "schema": common.RENDER_RECEIPT_SCHEMA, "variant_id": vid, "case": c.case_id, "tier": tier, "rendering": common.rel(path),
        "rendering_sha256": common.sha256_text(module), "variant_source_sha256": variant_source_sha256, "provenance": "llm",
        "attempt_id": attempt_id, "model": model, "prompt_id": prompt["prompt_id"], "prompt_sha256": prompt["sha256"], "rounds": rounds,
        "transcript_sha256": transcript_sha256, "export_sha256": export_sha256,
        "grid": {"points": grid["points"], **{k: grid[k] for k in render_check.GRID_PARTS}},
        "classes": verdict["result"]["classes"], "accepted_at": now(),
    }
    problems = receipt_problems(receipt)
    if problems:
        raise RenderError("the rendering receipt is malformed: " + "; ".join(problems))
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(module, encoding="utf-8")
    common.write_json(c.render_receipts / f"{vid}.json", receipt)


def describe_line(line: dict) -> str:
    tokens = "" if line["input_tokens"] is None else f"; tokens in {line['input_tokens']} out {line['output_tokens']}"
    stages = ", ".join(str(r["stage"] or "passed") for r in line["rounds"])
    verdict = "accepted" if line["outcome"] == "accepted" else f"rejected ({line['rejection_reason']})"
    return f"{line['attempt_id']}: {verdict} after {line['rounds_used']} repair round(s) [{stages}]; {line['seconds']:.0f} s{tokens}"


def transcripts_dir(arg: pathlib.Path | None) -> pathlib.Path:
    """The transcripts folder: outside the repository, always."""
    path = (arg or pathlib.Path.home() / "formal-variants-transcripts").resolve()
    if path == ROOT or ROOT in path.parents:
        raise RenderError("transcripts are not kept in the repository; give a folder outside it")
    return path


def load_export(c) -> dict:
    return render_check.parse_diff(render_check.run_exports(c), c)


def after_run() -> None:
    """Bring metrics.json up to date with the log."""
    common.sibling("metrics").write_metrics()


def cmd_run(args: argparse.Namespace, call_api=None, check=None, export=None) -> int:
    line_out = common.log_line()
    c = common.case(args.case)
    if not 0 < args.token_budget <= RUN_TOKEN_BUDGET:
        raise RenderError(f"--token-budget {args.token_budget} is not between 1 and {RUN_TOKEN_BUDGET}: a run's budget may be "
                          "lowered here, and is raised only in the code, by the project's owner")
    transcripts = transcripts_dir(args.transcripts)
    found = render_check.bytecode()
    if found:
        raise RenderError("bytecode on disk; nothing is run: " + ", ".join(found[:5]))
    if two_cut_offs(c):
        print(CUT_OFF_STOP.format(cap=REPLY_CAP) + "; no call is made")
        return 3
    todo = pending(c, args.variant)
    key = llm.api_key()
    try:
        diff = (export or load_export)(c)
    except render_check.CheckError as e:
        raise RenderError(f"the exports could not be made: {e}") from None
    all_total, case_total = common.tokens_logged(), common.tokens_logged(c.case_id)
    run_used = 0
    status = 0
    try:
        for vid, tier in todo[: args.attempts]:
            line = run_attempt(c, vid, tier, diff, args.model, key, transcripts, all_total + run_used, case_total + run_used, run_used,
                               args.token_budget, call_api=call_api, check=check)
            run_used += (line["input_tokens"] or 0) + (line["output_tokens"] or 0)
            print(line_out("PASS" if line["outcome"] == "accepted" else "FAIL", describe_line(line)), flush=True)
            if line["rejection_reason"] in STOPPING_REASONS:
                print(f"STOPPED: {line['rejection_reason']}: {line['rounds'][-1]['errors'][0] if line['rounds'][-1]['errors'] else ''}")
                status = 3
                break
            if two_cut_offs(c):
                print(CUT_OFF_STOP.format(cap=REPLY_CAP))
                status = 3
                break
    finally:
        del key
        if not args.no_metrics:
            after_run()
    print(f"RUN: {run_used} tokens used by this run; the case's lines of both logs now hold {case_total + run_used} of "
          f"{c.token_ceiling}, all calls {all_total + run_used} of {common.TOKEN_CEILING}")
    return status


def cmd_prompt(args: argparse.Namespace) -> int:
    c = common.case(args.case)
    tiers = dict(emit.accepted(c))
    if args.variant not in tiers:
        raise RenderError(f"{args.variant} is not an accepted variant of {c.case_id}")
    prompt = build_prompt(c, args.variant, tiers[args.variant])
    if args.show:
        print(prompt["system"])
        print("=" * 100)
        print(prompt["user"])
        return 0
    print(f"prompt {prompt['prompt_id']} for a rendering of {c.case_id} {args.variant} (Tier {tiers[args.variant]})")
    print(f"  sha256 {prompt['sha256']}   system {len(prompt['system'])} characters, first message {len(prompt['user'])} characters; "
          f"first call estimated at no more than {first_call_estimate(prompt['system'], prompt['user'])} input tokens")
    for p in prompt["shown"]:
        print(f"  shown: {p['part']:<16} {p['sha256']}  {p['path']}")
    for item in NOT_SHOWN:
        print(f"  not shown: {item}")
    return 0


def status_lines() -> list[str]:
    out = []
    log = read_log()
    for key in common.case_keys():
        c = common.CASES[key]
        lines = [e for e in log if e.get("case") == c.case_id]
        tokens = sum((e.get("input_tokens") or 0) + (e.get("output_tokens") or 0) for e in lines)
        accepted = len(emit.accepted(c))
        out.append(f"RENDERINGS {c.case_id}: {len(common.render_receipt_files(c))} of {accepted} accepted variants have a rendering; "
                   f"{len(lines)} attempt(s), {tokens} tokens; the case's calls, variants' and renderings', hold "
                   f"{common.tokens_logged(c.case_id)} of {c.token_ceiling}")
    out.append(f"ALL CALLS: {common.tokens_logged()} tokens of the ceiling {common.TOKEN_CEILING}")
    return out


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Ask the model for Python renderings of accepted variants.")
    sub = parser.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("run", help="ask for renderings and have the fixed checks judge them")
    p.add_argument("--case", choices=sorted(common.CASES), required=True)
    p.add_argument("--variant", help="one variant (default: every accepted variant with no rendering, in order)")
    p.add_argument("--attempts", type=int, default=1, help="attempts this run may make (default 1)")
    p.add_argument("--model", default=DEFAULT_MODEL)
    p.add_argument("--token-budget", type=int, default=RUN_TOKEN_BUDGET,
                   help=f"tokens this run may use: at most {RUN_TOKEN_BUDGET}, which is the default; a lower number lowers it")
    p.add_argument("--transcripts", type=pathlib.Path, help="a folder outside the repository")
    p.add_argument("--no-metrics", action="store_true", help="do not rewrite metrics.json afterwards")
    p.set_defaults(func=cmd_run)
    p = sub.add_parser("prompt", help="print a prompt's parts and sha256; calls nothing")
    p.add_argument("--case", choices=sorted(common.CASES), required=True)
    p.add_argument("--variant", required=True)
    p.add_argument("--show", action="store_true")
    p.set_defaults(func=cmd_prompt)
    p = sub.add_parser("status", help="renderings so far and tokens against each ceiling, from the logs")
    p.set_defaults(func=lambda args: print("\n".join(status_lines())) or 0)
    args = parser.parse_args(argv)
    try:
        return args.func(args)
    except (RenderError, llm.LlmError, render_check.CheckError, emit.EmitError, OSError, ValueError) as e:
        print(common.log_line()("FAIL", f"render: {type(e).__name__}: {e}"))
        return 1


if __name__ == "__main__":
    sys.exit(main())
