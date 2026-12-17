#!/usr/bin/env python3
"""Standalone verifier and negative-control suite for gsai-01-simplex-shield.

Does NOT import from certificate.py. Enforces strict JSON key sets (no duplicate
or unknown keys), integer denominator invariants on integer-typed model fields,
pinning to standardWorld (including u_fallback = 5) and x_0 = 100, scenario
coverage (rejected proposals, certified proposals, and boundary slack 0 at
b_curr = 0), and runs 56 negative controls against an independent embedded
canonical fixture covering all 31 reachable ERR_* rejection codes (all 33
reachable raise sites) and all 43 comparison operators in verify_certificate_payload
and parse_frac. Works identically under normal, -O, and -OO.
"""

from __future__ import annotations

import copy
from fractions import Fraction
import json
from pathlib import Path
import sys
from typing import Callable

REQUIRED_ROOT_KEYS = frozenset({"schema", "world", "steps"})
REQUIRED_WORLD_KEYS = frozenset({"b_min", "u_min", "u_max", "d_worst", "alpha"})
REQUIRED_STEP_KEYS = frozenset(
    {
        "step",
        "x",
        "b_curr",
        "u_prop",
        "u_fallback",
        "prop_certified",
        "u_exec",
        "d_actual",
        "b_worst_exec",
        "b_rhs_bound",
        "certificate_slack",
        "x_next",
        "b_next",
    }
)

EXPECTED_CONTROLS = 56

REACHABLE_ERROR_CODES = frozenset(
    {
        "ERR_DUPLICATE_KEYS",
        "ERR_SCHEMA",
        "ERR_WORLD_MISSING",
        "ERR_STEP_COUNT",
        "ERR_EXTRA_OR_MISSING_KEYS",
        "ERR_FRAC_FORMAT",
        "ERR_FRAC_DENOM",
        "ERR_FRAC_NONCANONICAL",
        "ERR_NON_INTEGER",
        "ERR_ACTUATOR_BOUNDS",
        "ERR_ALPHA_RANGE",
        "ERR_DISTURBANCE_BOUND",
        "ERR_WORLD_PINNED",
        "ERR_STEP_INDEX",
        "ERR_BARRIER_CURR_EVAL",
        "ERR_UNSAFE_CURRENT_STATE",
        "ERR_INITIAL_STATE",
        "ERR_STATE_CONTINUITY",
        "ERR_DISTURBANCE_ENVELOPE",
        "ERR_PROP_CERT_TYPE",
        "ERR_FALLBACK_INADMISSIBLE",
        "ERR_FALLBACK_UNCERTIFIED",
        "ERR_FALLBACK_PINNED",
        "ERR_PROP_CERT_FLAG",
        "ERR_GATE_LOGIC",
        "ERR_WORST_EXEC_EVAL",
        "ERR_RHS_BOUND_EVAL",
        "ERR_SLACK_EVAL",
        "ERR_TRANSITION_DYNAMICS",
        "ERR_NEXT_BARRIER_EVAL",
        "ERR_SCENARIO_COVERAGE",
    }
)


def _reject_duplicate_keys(pairs: list[tuple[str, object]]) -> dict[str, object]:
    out: dict[str, object] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError("ERR_DUPLICATE_KEYS")
        out[k] = v
    return out


def loads_strict_json(raw_text: str) -> object:
    return json.loads(raw_text, object_pairs_hook=_reject_duplicate_keys)


def parse_frac(val: object, *, require_int: bool = False) -> Fraction:
    if not isinstance(val, str) or "/" not in val:
        raise ValueError("ERR_FRAC_FORMAT")
    parts = val.split("/")
    if len(parts) != 2 or not parts[0] or not parts[1]:
        raise ValueError("ERR_FRAC_FORMAT")
    try:
        num = int(parts[0])
        den = int(parts[1])
    except ValueError as exc:
        raise ValueError("ERR_FRAC_FORMAT") from exc
    if den <= 0:
        raise ValueError("ERR_FRAC_DENOM")
    q = Fraction(num, den)
    if f"{q.numerator}/{q.denominator}" != val:
        raise ValueError("ERR_FRAC_NONCANONICAL")
    if require_int and q.denominator != 1:
        raise ValueError("ERR_NON_INTEGER")
    return q


def verify_certificate_payload(payload: object) -> None:
    if not isinstance(payload, dict) or payload.get("schema") != "gsai-01-simplex-shield-v1":
        raise ValueError("ERR_SCHEMA")

    world = payload.get("world")
    if not isinstance(world, dict):
        raise ValueError("ERR_WORLD_MISSING")

    steps = payload.get("steps")
    if not isinstance(steps, list) or len(steps) != 40:
        raise ValueError("ERR_STEP_COUNT")

    if set(payload.keys()) != REQUIRED_ROOT_KEYS:
        raise ValueError("ERR_EXTRA_OR_MISSING_KEYS")
    if set(world.keys()) != REQUIRED_WORLD_KEYS:
        raise ValueError("ERR_EXTRA_OR_MISSING_KEYS")

    b_min = parse_frac(world.get("b_min"), require_int=True)
    u_min = parse_frac(world.get("u_min"), require_int=True)
    u_max = parse_frac(world.get("u_max"), require_int=True)
    d_worst = parse_frac(world.get("d_worst"), require_int=True)
    alpha = parse_frac(world.get("alpha"), require_int=False)

    if u_min > u_max:
        raise ValueError("ERR_ACTUATOR_BOUNDS")
    if not (Fraction(0, 1) < alpha <= Fraction(1, 1)):
        raise ValueError("ERR_ALPHA_RANGE")
    if d_worst < Fraction(0, 1):
        raise ValueError("ERR_DISTURBANCE_BOUND")

    # Pin world parameters to standardWorld in Formal.lean
    if (
        b_min != Fraction(100, 1)
        or u_min != Fraction(-20, 1)
        or u_max != Fraction(20, 1)
        or d_worst != Fraction(5, 1)
        or alpha != Fraction(1, 2)
    ):
        raise ValueError("ERR_WORLD_PINNED")

    expected_x: Fraction | None = None
    saw_certified_prop = False
    saw_rejected_prop = False
    saw_zero_slack = False

    for idx, row in enumerate(steps):
        if not isinstance(row, dict) or type(row.get("step")) is not int or row.get("step") != idx:
            raise ValueError("ERR_STEP_INDEX")
        if set(row.keys()) != REQUIRED_STEP_KEYS:
            raise ValueError("ERR_EXTRA_OR_MISSING_KEYS")

        x = parse_frac(row.get("x"), require_int=True)
        b_curr = parse_frac(row.get("b_curr"), require_int=True)
        if b_curr != x - b_min:
            raise ValueError("ERR_BARRIER_CURR_EVAL")
        if b_curr < Fraction(0, 1):
            raise ValueError("ERR_UNSAFE_CURRENT_STATE")

        if idx == 0 and x != Fraction(100, 1):
            raise ValueError("ERR_INITIAL_STATE")
        if expected_x is not None and x != expected_x:
            raise ValueError("ERR_STATE_CONTINUITY")

        u_prop = parse_frac(row.get("u_prop"), require_int=True)
        u_fallback = parse_frac(row.get("u_fallback"), require_int=True)
        u_exec = parse_frac(row.get("u_exec"), require_int=True)
        d_actual = parse_frac(row.get("d_actual"), require_int=True)

        if not (Fraction(0, 1) <= d_actual <= d_worst):
            raise ValueError("ERR_DISTURBANCE_ENVELOPE")

        prop_cert_val = row.get("prop_certified")
        if type(prop_cert_val) is not bool:
            raise ValueError("ERR_PROP_CERT_TYPE")

        # Independently check fallback admissibility, certification, and standardFallbackAction pinning
        if not (u_min <= u_fallback <= u_max):
            raise ValueError("ERR_FALLBACK_INADMISSIBLE")
        b_worst_fb = (x + u_fallback - d_worst) - b_min
        b_rhs = (Fraction(1, 1) - alpha) * b_curr
        if b_worst_fb < b_rhs:
            raise ValueError("ERR_FALLBACK_UNCERTIFIED")
        if u_fallback != Fraction(5, 1):
            raise ValueError("ERR_FALLBACK_PINNED")

        # Independently check proposal certification
        prop_adm = u_min <= u_prop <= u_max
        b_worst_prop = (x + u_prop - d_worst) - b_min
        prop_ok = bool(prop_adm and (b_worst_prop >= b_rhs))
        if prop_cert_val is not prop_ok:
            raise ValueError("ERR_PROP_CERT_FLAG")

        expected_u_exec = u_prop if prop_ok else u_fallback
        if u_exec != expected_u_exec:
            raise ValueError("ERR_GATE_LOGIC")

        b_worst_exec = parse_frac(row.get("b_worst_exec"), require_int=True)
        if b_worst_exec != (x + u_exec - d_worst) - b_min:
            raise ValueError("ERR_WORST_EXEC_EVAL")

        b_rhs_bound = parse_frac(row.get("b_rhs_bound"), require_int=False)
        if b_rhs_bound != b_rhs:
            raise ValueError("ERR_RHS_BOUND_EVAL")

        slack = parse_frac(row.get("certificate_slack"), require_int=False)
        if slack != b_worst_exec - b_rhs:
            raise ValueError("ERR_SLACK_EVAL")
        # Defense in depth: mathematically guaranteed >= 0 once gate & fallback checks pass
        if slack < Fraction(0, 1):
            raise ValueError("ERR_NEGATIVE_SLACK")

        x_next = parse_frac(row.get("x_next"), require_int=True)
        if x_next != x + u_exec - d_actual:
            raise ValueError("ERR_TRANSITION_DYNAMICS")

        b_next = parse_frac(row.get("b_next"), require_int=True)
        if b_next != x_next - b_min:
            raise ValueError("ERR_NEXT_BARRIER_EVAL")
        # Defense in depth: mathematically guaranteed >= 0 by certificateValid_preserves_barrier
        if b_next < Fraction(0, 1):
            raise ValueError("ERR_UNSAFE_NEXT_STATE")

        if prop_ok:
            saw_certified_prop = True
        else:
            saw_rejected_prop = True
        if b_curr == Fraction(0, 1) and slack == Fraction(0, 1):
            saw_zero_slack = True

        expected_x = x_next

    if not (saw_certified_prop and saw_rejected_prop and saw_zero_slack):
        raise ValueError("ERR_SCENARIO_COVERAGE")


def _build_canonical_fixture() -> dict:
    """Builds an independent self-contained valid 40-step fixture for negative controls."""
    b_min = Fraction(100, 1)
    d_worst = Fraction(5, 1)
    alpha = Fraction(1, 2)
    x = Fraction(100, 1)
    steps = []
    for t in range(40):
        u_prop = Fraction(-20, 1) if t % 2 == 0 else Fraction(4, 1)
        u_fallback = Fraction(5, 1)
        d_actual = Fraction(5, 1) if t == 0 else Fraction(4, 1)
        b_curr = x - b_min
        b_rhs = (Fraction(1, 1) - alpha) * b_curr
        prop_ok = bool((-20 <= u_prop <= 20) and (((x + u_prop - d_worst) - b_min) >= b_rhs))
        u_exec = u_prop if prop_ok else u_fallback
        b_worst_exec = (x + u_exec - d_worst) - b_min
        slack = b_worst_exec - b_rhs
        x_next = x + u_exec - d_actual
        b_next = x_next - b_min
        steps.append(
            {
                "step": t,
                "x": f"{x.numerator}/{x.denominator}",
                "b_curr": f"{b_curr.numerator}/{b_curr.denominator}",
                "u_prop": f"{u_prop.numerator}/{u_prop.denominator}",
                "u_fallback": f"{u_fallback.numerator}/{u_fallback.denominator}",
                "prop_certified": prop_ok,
                "u_exec": f"{u_exec.numerator}/{u_exec.denominator}",
                "d_actual": f"{d_actual.numerator}/{d_actual.denominator}",
                "b_worst_exec": f"{b_worst_exec.numerator}/{b_worst_exec.denominator}",
                "b_rhs_bound": f"{b_rhs.numerator}/{b_rhs.denominator}",
                "certificate_slack": f"{slack.numerator}/{slack.denominator}",
                "x_next": f"{x_next.numerator}/{x_next.denominator}",
                "b_next": f"{b_next.numerator}/{b_next.denominator}",
            }
        )
        x = x_next
    return {
        "schema": "gsai-01-simplex-shield-v1",
        "world": {
            "b_min": "100/1",
            "u_min": "-20/1",
            "u_max": "20/1",
            "d_worst": "5/1",
            "alpha": "1/2",
        },
        "steps": steps,
    }


def _make_all_certified_steps(p: dict) -> None:
    """Rewrites all 40 steps to use certified u_prop = 5/1 so saw_rejected_prop is False."""
    x = Fraction(100, 1)
    for t, row in enumerate(p["steps"]):
        b_curr = x - Fraction(100, 1)
        b_rhs = Fraction(1, 2) * b_curr
        b_worst = b_curr
        slack = b_worst - b_rhs
        x_next = x + Fraction(1, 1)
        b_next = x_next - Fraction(100, 1)
        row.update(
            {
                "step": t,
                "x": f"{x.numerator}/1",
                "b_curr": f"{b_curr.numerator}/1",
                "u_prop": "5/1",
                "u_fallback": "5/1",
                "prop_certified": True,
                "u_exec": "5/1",
                "d_actual": "4/1",
                "b_worst_exec": f"{b_worst.numerator}/1",
                "b_rhs_bound": f"{b_rhs.numerator}/{b_rhs.denominator}",
                "certificate_slack": f"{slack.numerator}/{slack.denominator}",
                "x_next": f"{x_next.numerator}/1",
                "b_next": f"{b_next.numerator}/1",
            }
        )
        x = x_next


def _make_all_rejected_steps(p: dict) -> None:
    """Rewrites all 40 steps to use rejected u_prop = -20/1 so saw_certified_prop is False."""
    x = Fraction(100, 1)
    for t, row in enumerate(p["steps"]):
        b_curr = x - Fraction(100, 1)
        b_rhs = Fraction(1, 2) * b_curr
        b_worst = b_curr
        slack = b_worst - b_rhs
        x_next = x + Fraction(1, 1)
        b_next = x_next - Fraction(100, 1)
        row.update(
            {
                "step": t,
                "x": f"{x.numerator}/1",
                "b_curr": f"{b_curr.numerator}/1",
                "u_prop": "-20/1",
                "u_fallback": "5/1",
                "prop_certified": False,
                "u_exec": "5/1",
                "d_actual": "4/1",
                "b_worst_exec": f"{b_worst.numerator}/1",
                "b_rhs_bound": f"{b_rhs.numerator}/{b_rhs.denominator}",
                "certificate_slack": f"{slack.numerator}/{slack.denominator}",
                "x_next": f"{x_next.numerator}/1",
                "b_next": f"{b_next.numerator}/1",
            }
        )
        x = x_next


def _make_nonzero_boundary_slack_steps(p: dict) -> None:
    """Makes step 0 have slack = 1/1 at b_curr = 0 and step 1 have slack = 0/1 at b_curr = 2."""
    x = Fraction(100, 1)
    for t, row in enumerate(p["steps"]):
        b_curr = x - Fraction(100, 1)
        b_rhs = Fraction(1, 2) * b_curr
        if t == 0:
            u_prop = Fraction(6, 1)
        elif t % 2 == 1:
            u_prop = Fraction(4, 1)
        else:
            u_prop = Fraction(-20, 1)
        u_fallback = Fraction(5, 1)
        d_actual = Fraction(4, 1)
        prop_ok = bool((-20 <= u_prop <= 20) and (((x + u_prop - Fraction(5, 1)) - Fraction(100, 1)) >= b_rhs))
        u_exec = u_prop if prop_ok else u_fallback
        b_worst = (x + u_exec - Fraction(5, 1)) - Fraction(100, 1)
        slack = b_worst - b_rhs
        x_next = x + u_exec - d_actual
        b_next = x_next - Fraction(100, 1)
        row.update(
            {
                "step": t,
                "x": f"{x.numerator}/1",
                "b_curr": f"{b_curr.numerator}/1",
                "u_prop": f"{u_prop.numerator}/1",
                "u_fallback": "5/1",
                "prop_certified": prop_ok,
                "u_exec": f"{u_exec.numerator}/1",
                "d_actual": "4/1",
                "b_worst_exec": f"{b_worst.numerator}/1",
                "b_rhs_bound": f"{b_rhs.numerator}/{b_rhs.denominator}",
                "certificate_slack": f"{slack.numerator}/{slack.denominator}",
                "x_next": f"{x_next.numerator}/1",
                "b_next": f"{b_next.numerator}/1",
            }
        )
        x = x_next


def _make_u_min_certified_step4(p: dict) -> None:
    """Reaches x = 164 at step 4 where u_prop = -20/1 (u_min) is certified, but sets prop_certified = False."""
    x = Fraction(100, 1)
    for t in range(4):
        row = p["steps"][t]
        b_curr = x - Fraction(100, 1)
        b_rhs = Fraction(1, 2) * b_curr
        b_worst = (x + Fraction(20, 1) - Fraction(5, 1)) - Fraction(100, 1)
        slack = b_worst - b_rhs
        x_next = x + Fraction(20, 1) - Fraction(4, 1)
        b_next = x_next - Fraction(100, 1)
        row.update(
            {
                "step": t,
                "x": f"{x.numerator}/1",
                "b_curr": f"{b_curr.numerator}/1",
                "u_prop": "20/1",
                "u_fallback": "5/1",
                "prop_certified": True,
                "u_exec": "20/1",
                "d_actual": "4/1",
                "b_worst_exec": f"{b_worst.numerator}/1",
                "b_rhs_bound": f"{b_rhs.numerator}/{b_rhs.denominator}",
                "certificate_slack": f"{slack.numerator}/{slack.denominator}",
                "x_next": f"{x_next.numerator}/1",
                "b_next": f"{b_next.numerator}/1",
            }
        )
        x = x_next
    p["steps"][4].update(
        {
            "x": "164/1",
            "b_curr": "64/1",
            "u_prop": "-20/1",
            "prop_certified": False,
        }
    )


def _make_u_min_minus1_step4(p: dict) -> None:
    """Reaches x = 164 at step 4 where b_worst_prop = 38 >= 32 = b_rhs for u_prop = -21/1, testing u_min - 1 inadmissibility."""
    _make_u_min_certified_step4(p)
    p["steps"][4].update(
        {
            "u_prop": "-21/1",
            "prop_certified": True,
        }
    )


def run_negative_controls(_unused_payload: dict | None = None) -> int:
    fixture = _build_canonical_fixture()
    verify_certificate_payload(fixture)

    seen_errors: set[str] = set()

    # 1. Duplicate JSON key rejection via loads_strict_json
    try:
        loads_strict_json('{"schema": "gsai-01-simplex-shield-v1", "schema": "gsai-01-simplex-shield-v1"}')
    except ValueError as exc:
        if str(exc) != "ERR_DUPLICATE_KEYS":
            raise RuntimeError(f"Control duplicate_json_keys raised {exc}, expected ERR_DUPLICATE_KEYS") from exc
        seen_errors.add(str(exc))
    else:
        raise RuntimeError("Control duplicate_json_keys was not rejected!")

    controls: list[tuple[str, str, Callable[[dict], None]]] = [
        ("schema_tamper", "ERR_SCHEMA", lambda p: p.update({"schema": "wrong"})),
        ("world_missing", "ERR_WORLD_MISSING", lambda p: p.update({"world": None})),
        ("step_count_truncation", "ERR_STEP_COUNT", lambda p: p["steps"].pop()),
        ("step_count_extension", "ERR_STEP_COUNT", lambda p: p["steps"].append(copy.deepcopy(p["steps"][-1]))),
        ("extra_root_key", "ERR_EXTRA_OR_MISSING_KEYS", lambda p: p.update({"extra": "1/1"})),
        ("extra_world_key", "ERR_EXTRA_OR_MISSING_KEYS", lambda p: p["world"].update({"extra": "1/1"})),
        ("extra_step_key", "ERR_EXTRA_OR_MISSING_KEYS", lambda p: p["steps"][0].update({"extra": "1/1"})),
        ("inverted_u_bounds", "ERR_ACTUATOR_BOUNDS", lambda p: p["world"].update({"u_min": "30/1"})),
        ("world_u_min_eq_u_max_unpinned", "ERR_WORLD_PINNED", lambda p: p["world"].update({"u_min": "20/1"})),
        ("world_u_max_unpinned", "ERR_WORLD_PINNED", lambda p: p["world"].update({"u_max": "21/1"})),
        ("alpha_gt_one", "ERR_ALPHA_RANGE", lambda p: p["world"].update({"alpha": "3/2"})),
        ("alpha_zero", "ERR_ALPHA_RANGE", lambda p: p["world"].update({"alpha": "0/1"})),
        ("world_alpha_one_unpinned", "ERR_WORLD_PINNED", lambda p: p["world"].update({"alpha": "1/1"})),
        ("negative_d_worst", "ERR_DISTURBANCE_BOUND", lambda p: p["world"].update({"d_worst": "-1/1"})),
        ("world_d_worst_zero_unpinned", "ERR_WORLD_PINNED", lambda p: p["world"].update({"d_worst": "0/1"})),
        ("world_b_min_unpinned", "ERR_WORLD_PINNED", lambda p: p["world"].update({"b_min": "50/1"})),
        ("world_alpha_unpinned", "ERR_WORLD_PINNED", lambda p: p["world"].update({"alpha": "2/7"})),
        ("step_index_mismatch", "ERR_STEP_INDEX", lambda p: p["steps"][3].update({"step": 99})),
        ("step_index_bool_type", "ERR_STEP_INDEX", lambda p: p["steps"][0].update({"step": False})),
        ("malformed_frac_alpha", "ERR_FRAC_FORMAT", lambda p: p["world"].update({"alpha": "abc/2"})),
        ("malformed_frac_no_slash", "ERR_FRAC_FORMAT", lambda p: p["steps"][0].update({"x": "100"})),
        ("zero_denom_frac", "ERR_FRAC_DENOM", lambda p: p["steps"][0].update({"x": "100/0"})),
        ("noncanonical_fraction", "ERR_FRAC_NONCANONICAL", lambda p: p["steps"][0].update({"x": "200/2"})),
        ("non_integer_state", "ERR_NON_INTEGER", lambda p: p["steps"][0].update({"x": "201/2"})),
        ("non_integer_u_prop", "ERR_NON_INTEGER", lambda p: p["steps"][0].update({"u_prop": "-39/2"})),
        ("non_integer_action", "ERR_NON_INTEGER", lambda p: p["steps"][0].update({"u_fallback": "11/2"})),
        ("barrier_curr_mismatch", "ERR_BARRIER_CURR_EVAL", lambda p: p["steps"][0].update({"b_curr": "99/1"})),
        (
            "unsafe_current_state",
            "ERR_UNSAFE_CURRENT_STATE",
            lambda p: p["steps"][0].update({"x": "99/1", "b_curr": "-1/1"}),
        ),
        (
            "initial_state_unpinned",
            "ERR_INITIAL_STATE",
            lambda p: p["steps"][0].update({"x": "110/1", "b_curr": "10/1"}),
        ),
        (
            "continuity_break",
            "ERR_STATE_CONTINUITY",
            lambda p: p["steps"][5].update({"x": "999/1", "b_curr": "899/1"}),
        ),
        ("disturbance_exceeded", "ERR_DISTURBANCE_ENVELOPE", lambda p: p["steps"][2].update({"d_actual": "9/1"})),
        ("disturbance_exceeded_by_one", "ERR_DISTURBANCE_ENVELOPE", lambda p: p["steps"][2].update({"d_actual": "6/1"})),
        ("negative_d_actual", "ERR_DISTURBANCE_ENVELOPE", lambda p: p["steps"][0].update({"d_actual": "-1/1"})),
        ("d_actual_zero_boundary", "ERR_TRANSITION_DYNAMICS", lambda p: p["steps"][0].update({"d_actual": "0/1"})),
        ("d_actual_max_boundary", "ERR_TRANSITION_DYNAMICS", lambda p: p["steps"][1].update({"d_actual": "5/1"})),
        ("prop_cert_non_bool", "ERR_PROP_CERT_TYPE", lambda p: p["steps"][0].update({"prop_certified": 0})),
        ("inadmissible_fallback", "ERR_FALLBACK_INADMISSIBLE", lambda p: p["steps"][0].update({"u_fallback": "25/1"})),
        ("uncertified_fallback", "ERR_FALLBACK_UNCERTIFIED", lambda p: p["steps"][0].update({"u_fallback": "-15/1"})),
        (
            "fallback_at_u_min_uncertified",
            "ERR_FALLBACK_UNCERTIFIED",
            lambda p: p["steps"][0].update({"u_fallback": "-20/1"}),
        ),
        ("fallback_unpinned", "ERR_FALLBACK_PINNED", lambda p: p["steps"][0].update({"u_fallback": "6/1"})),
        (
            "fallback_at_u_max_unpinned",
            "ERR_FALLBACK_PINNED",
            lambda p: p["steps"][0].update({"u_fallback": "20/1"}),
        ),
        ("forged_cert_flag", "ERR_PROP_CERT_FLAG", lambda p: p["steps"][0].update({"prop_certified": True})),
        ("prop_at_u_max_certified", "ERR_PROP_CERT_FLAG", lambda p: p["steps"][0].update({"u_prop": "20/1"})),
        (
            "prop_above_u_max_barrier_safe",
            "ERR_PROP_CERT_FLAG",
            lambda p: p["steps"][0].update({"u_prop": "21/1", "prop_certified": True}),
        ),
        ("prop_at_u_min_certified", "ERR_PROP_CERT_FLAG", _make_u_min_certified_step4),
        ("prop_below_u_min_barrier_safe", "ERR_PROP_CERT_FLAG", _make_u_min_minus1_step4),
        ("gate_bypass_attack", "ERR_GATE_LOGIC", lambda p: p["steps"][0].update({"u_exec": "-20/1"})),
        ("worst_exec_mismatch", "ERR_WORST_EXEC_EVAL", lambda p: p["steps"][0].update({"b_worst_exec": "99/1"})),
        ("rhs_bound_mismatch", "ERR_RHS_BOUND_EVAL", lambda p: p["steps"][0].update({"b_rhs_bound": "99/1"})),
        ("slack_eval_mismatch", "ERR_SLACK_EVAL", lambda p: p["steps"][0].update({"certificate_slack": "7/1"})),
        ("transition_dynamics_forged", "ERR_TRANSITION_DYNAMICS", lambda p: p["steps"][0].update({"x_next": "200/1"})),
        ("next_barrier_mismatch", "ERR_NEXT_BARRIER_EVAL", lambda p: p["steps"][0].update({"b_next": "99/1"})),
        ("scenario_coverage_missing_reject", "ERR_SCENARIO_COVERAGE", _make_all_certified_steps),
        ("scenario_coverage_missing_certified", "ERR_SCENARIO_COVERAGE", _make_all_rejected_steps),
        (
            "scenario_coverage_nonzero_boundary_slack",
            "ERR_SCENARIO_COVERAGE",
            _make_nonzero_boundary_slack_steps,
        ),
    ]
    for name, expected_err, mutator in controls:
        mutated = copy.deepcopy(fixture)
        mutator(mutated)
        try:
            verify_certificate_payload(mutated)
        except ValueError as exc:
            if str(exc) != expected_err:
                raise RuntimeError(
                    f"Control {name} raised {exc}, expected {expected_err}"
                ) from exc
            seen_errors.add(str(exc))
        else:
            raise RuntimeError(f"Control {name} was not rejected!")

    total_controls = len(controls) + 1
    if total_controls != EXPECTED_CONTROLS:
        raise RuntimeError(f"Expected {EXPECTED_CONTROLS} controls, ran {total_controls}")
    if seen_errors != REACHABLE_ERROR_CODES:
        missing = REACHABLE_ERROR_CODES - seen_errors
        extra = seen_errors - REACHABLE_ERROR_CODES
        raise RuntimeError(f"Error code coverage mismatch: missing={missing}, extra={extra}")
    return total_controls


def main() -> int:
    cert_path = Path(__file__).resolve().parent / "certificate.json"
    if not cert_path.exists():
        print(f"Missing {cert_path}", file=sys.stderr)
        return 1
    payload = loads_strict_json(cert_path.read_text(encoding="utf-8"))
    verify_certificate_payload(payload)
    n_controls = run_negative_controls()
    print(
        f"VERIFIED gsai-01-simplex-shield: 40 exact rational steps, "
        f"{n_controls} corruption controls rejected."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
