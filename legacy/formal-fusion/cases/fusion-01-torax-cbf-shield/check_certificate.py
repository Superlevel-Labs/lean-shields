#!/usr/bin/env python3
"""Standalone verifier and negative-control suite for fusion-01-torax-cbf-shield.

Does NOT import from certificate.py. Recomputes all 4 tokamak macro-stability
Control Barrier Functions (Greenwald, Troyon beta, q0, q95) in exact integer-valued
rational arithmetic, enforces world-parameter and initial-state pinning, physical
state positivity, two-sided disturbance bounds, worst-case and next-step barrier
non-negativity, and exact 4-phase adversarial scenario counts, and runs 76
negative controls covering all 25 reachable ERR_* rejection codes (all 29 raise
sites) and all 6 check_admissible actuator bounds in normal, -O, and -OO modes.
"""

from __future__ import annotations

import ast
import copy
from fractions import Fraction
import json
from pathlib import Path
import sys
from typing import Callable

ROOT_KEYS = ("schema", "tokamak_params", "steps")
PARAM_KEYS = (
    "k_greenwald",
    "margin_ne",
    "k_beta",
    "margin_beta",
    "q0_min",
    "q95_base",
    "k_q95",
    "q95_min",
    "d_fuel_min",
    "d_fuel_max",
    "d_heat_min",
    "d_heat_max",
    "d_ip_min",
    "d_ip_max",
    "d_ne_worst",
    "d_w_th_worst",
    "d_q0_worst",
)
ROW_KEYS = (
    "step",
    "state",
    "barriers_curr",
    "u_prop",
    "u_fallback",
    "prop_certified",
    "u_exec",
    "d_actual",
    "barriers_worst_exec",
    "state_next",
    "barriers_next",
)
STATE_KEYS = ("ne", "w_th", "ip", "q0")
ACT_KEYS = ("d_fuel", "d_heat", "d_ip")
DIST_KEYS = ("d_ne", "d_w_th", "d_q0")
BARRIER_KEYS = ("b_greenwald", "b_beta", "b_q0", "b_q95")

DEFAULT_TOKAMAK_PARAMS: dict[str, Fraction] = {
    "k_greenwald": Fraction(1, 1),
    "margin_ne": Fraction(2, 1),
    "k_beta": Fraction(2, 1),
    "margin_beta": Fraction(10, 1),
    "q0_min": Fraction(100, 1),
    "q95_base": Fraction(400, 1),
    "k_q95": Fraction(2, 1),
    "q95_min": Fraction(200, 1),
    "d_fuel_min": Fraction(-15, 1),
    "d_fuel_max": Fraction(15, 1),
    "d_heat_min": Fraction(-20, 1),
    "d_heat_max": Fraction(20, 1),
    "d_ip_min": Fraction(-10, 1),
    "d_ip_max": Fraction(10, 1),
    "d_ne_worst": Fraction(3, 1),
    "d_w_th_worst": Fraction(4, 1),
    "d_q0_worst": Fraction(2, 1),
}

INITIAL_STATE: dict[str, Fraction] = {
    "ne": Fraction(88, 1),
    "w_th": Fraction(145, 1),
    "ip": Fraction(96, 1),
    "q0": Fraction(215, 1),
}

EXPECTED_SCENARIO_COUNTS = (13, 9, 8, 20)
EXPECTED_NEGATIVE_CONTROLS = 76

VERIFIER_FUNCTIONS = (
    "_no_duplicate_pairs_hook",
    "parse_frac",
    "parse_frac_dict",
    "verify_certificate_payload",
)


def _discover_verifier_error_codes() -> frozenset[str]:
    tree = ast.parse(Path(__file__).resolve().read_text(encoding="utf-8"))
    codes: set[str] = set()
    for node in tree.body:
        if isinstance(node, ast.FunctionDef) and node.name in VERIFIER_FUNCTIONS:
            for sub in ast.walk(node):
                if (
                    isinstance(sub, ast.Raise)
                    and isinstance(sub.exc, ast.Call)
                    and isinstance(sub.exc.func, ast.Name)
                    and sub.exc.func.id == "ValueError"
                    and sub.exc.args
                    and isinstance(sub.exc.args[0], ast.Constant)
                    and isinstance(sub.exc.args[0].value, str)
                ):
                    codes.add(sub.exc.args[0].value)
    return frozenset(codes)


ALL_ERROR_CODES: frozenset[str] = frozenset(
    {
        "ERR_DUPLICATE_KEYS",
        "ERR_SCHEMA",
        "ERR_EXTRA_OR_MISSING_KEYS",
        "ERR_FRAC_FORMAT",
        "ERR_FRAC_DENOM",
        "ERR_FRAC_NONCANONICAL",
        "ERR_NON_INTEGER",
        "ERR_WORLD_PARAMS",
        "ERR_STEP_COUNT",
        "ERR_STEP_INDEX",
        "ERR_NONPHYSICAL_STATE",
        "ERR_BARRIER_CURR_MISMATCH",
        "ERR_UNSAFE_CURR",
        "ERR_INITIAL_STATE",
        "ERR_STATE_CONTINUITY",
        "ERR_DISTURBANCE_ENVELOPE",
        "ERR_FALLBACK_UNSAFE",
        "ERR_PROP_CERT_FLAG",
        "ERR_GATE_SELECTION",
        "ERR_WORST_BARRIER_UNSAFE",
        "ERR_WORST_BARRIER_EVAL",
        "ERR_STEP_DYNAMICS",
        "ERR_NEXT_BARRIER_UNSAFE",
        "ERR_NEXT_BARRIER_EVAL",
        "ERR_SCENARIO_COVERAGE",
    }
)


def _no_duplicate_pairs_hook(pairs: list[tuple[str, object]]) -> dict[str, object]:
    out: dict[str, object] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError("ERR_DUPLICATE_KEYS")
        out[k] = v
    return out


def parse_json_strict(raw_text: str) -> object:
    return json.loads(raw_text, object_pairs_hook=_no_duplicate_pairs_hook)


def parse_frac(val: object) -> Fraction:
    if not isinstance(val, str) or val.count("/") != 1:
        raise ValueError("ERR_FRAC_FORMAT")
    num_str, den_str = val.split("/")
    try:
        num = int(num_str)
        den = int(den_str)
    except ValueError as exc:
        raise ValueError("ERR_FRAC_FORMAT") from exc
    if den <= 0:
        raise ValueError("ERR_FRAC_DENOM")
    q = Fraction(num, den)
    if f"{q.numerator}/{q.denominator}" != val:
        raise ValueError("ERR_FRAC_NONCANONICAL")
    if q.denominator != 1:
        raise ValueError("ERR_NON_INTEGER")
    return q


def parse_frac_dict(d: object, keys: tuple[str, ...]) -> dict[str, Fraction]:
    if not isinstance(d, dict) or set(d.keys()) != set(keys):
        raise ValueError("ERR_EXTRA_OR_MISSING_KEYS")
    return {k: parse_frac(d[k]) for k in keys}


def compute_barriers(p: dict[str, Fraction], s: dict[str, Fraction]) -> dict[str, Fraction]:
    return {
        "b_greenwald": p["k_greenwald"] * s["ip"] - s["ne"] - p["margin_ne"],
        "b_beta": p["k_beta"] * s["ip"] - s["w_th"] - p["margin_beta"],
        "b_q0": s["q0"] - p["q0_min"],
        "b_q95": (p["q95_base"] - p["k_q95"] * s["ip"]) - p["q95_min"],
    }


def compute_step(
    s: dict[str, Fraction], u: dict[str, Fraction], d: dict[str, Fraction]
) -> dict[str, Fraction]:
    return {
        "ne": s["ne"] + u["d_fuel"] + d["d_ne"],
        "w_th": s["w_th"] + u["d_heat"] + d["d_w_th"],
        "ip": s["ip"] + u["d_ip"],
        "q0": s["q0"] - u["d_ip"] - d["d_q0"],
    }


def check_admissible(p: dict[str, Fraction], u: dict[str, Fraction]) -> bool:
    return (
        p["d_fuel_min"] <= u["d_fuel"] <= p["d_fuel_max"]
        and p["d_heat_min"] <= u["d_heat"] <= p["d_heat_max"]
        and p["d_ip_min"] <= u["d_ip"] <= p["d_ip_max"]
    )


def check_joint_cert(
    p: dict[str, Fraction], s: dict[str, Fraction], u: dict[str, Fraction]
) -> bool:
    if not check_admissible(p, u):
        return False
    worst_d = {
        "d_ne": p["d_ne_worst"],
        "d_w_th": p["d_w_th_worst"],
        "d_q0": p["d_q0_worst"],
    }
    s_worst = compute_step(s, u, worst_d)
    b_worst = compute_barriers(p, s_worst)
    return all(v >= Fraction(0, 1) for v in b_worst.values())


def verify_certificate_payload(payload: object) -> tuple[int, int, int, int]:
    if not isinstance(payload, dict) or payload.get("schema") != "fusion-01-torax-cbf-shield-v1":
        raise ValueError("ERR_SCHEMA")
    if set(payload.keys()) != set(ROOT_KEYS):
        raise ValueError("ERR_EXTRA_OR_MISSING_KEYS")

    p = parse_frac_dict(payload.get("tokamak_params"), PARAM_KEYS)
    if p != DEFAULT_TOKAMAK_PARAMS:
        raise ValueError("ERR_WORLD_PARAMS")

    steps = payload.get("steps")
    if not isinstance(steps, list) or len(steps) != 50:
        raise ValueError("ERR_STEP_COUNT")

    worst_d = {
        "d_ne": p["d_ne_worst"],
        "d_w_th": p["d_w_th_worst"],
        "d_q0": p["d_q0_worst"],
    }

    q95_traps = 0
    heat_rejects = 0
    fuel_rejects = 0
    certified_props = 0

    expected_state: dict[str, Fraction] | None = None
    for idx, row in enumerate(steps):
        if not isinstance(row, dict) or set(row.keys()) != set(ROW_KEYS):
            raise ValueError("ERR_EXTRA_OR_MISSING_KEYS")
        step_val = row.get("step")
        if type(step_val) is not int or step_val != idx:
            raise ValueError("ERR_STEP_INDEX")

        s = parse_frac_dict(row.get("state"), STATE_KEYS)
        if any(s[k] <= Fraction(0, 1) for k in STATE_KEYS):
            raise ValueError("ERR_NONPHYSICAL_STATE")

        b_curr = parse_frac_dict(row.get("barriers_curr"), BARRIER_KEYS)
        if b_curr != compute_barriers(p, s):
            raise ValueError("ERR_BARRIER_CURR_MISMATCH")
        if any(v < Fraction(0, 1) for v in b_curr.values()):
            raise ValueError("ERR_UNSAFE_CURR")

        u_prop = parse_frac_dict(row.get("u_prop"), ACT_KEYS)
        u_fb = parse_frac_dict(row.get("u_fallback"), ACT_KEYS)
        u_exec = parse_frac_dict(row.get("u_exec"), ACT_KEYS)
        d_act = parse_frac_dict(row.get("d_actual"), DIST_KEYS)

        if (
            not (Fraction(0, 1) <= d_act["d_ne"] <= p["d_ne_worst"])
            or not (Fraction(0, 1) <= d_act["d_w_th"] <= p["d_w_th_worst"])
            or not (Fraction(0, 1) <= d_act["d_q0"] <= p["d_q0_worst"])
        ):
            raise ValueError("ERR_DISTURBANCE_ENVELOPE")

        if not check_joint_cert(p, s, u_fb):
            raise ValueError("ERR_FALLBACK_UNSAFE")

        if idx == 0:
            if s != INITIAL_STATE:
                raise ValueError("ERR_INITIAL_STATE")
        elif s != expected_state:
            raise ValueError("ERR_STATE_CONTINUITY")

        prop_ok = check_joint_cert(p, s, u_prop)
        if row.get("prop_certified") is not prop_ok:
            raise ValueError("ERR_PROP_CERT_FLAG")

        expected_u = u_prop if prop_ok else u_fb
        if u_exec != expected_u:
            raise ValueError("ERR_GATE_SELECTION")

        b_worst_prop = compute_barriers(p, compute_step(s, u_prop, worst_d))
        if prop_ok:
            certified_props += 1
        elif check_admissible(p, u_prop):
            neg_barriers = tuple(
                k for k in BARRIER_KEYS if b_worst_prop[k] < Fraction(0, 1)
            )
            if neg_barriers == ("b_q95",):
                q95_traps += 1
            elif neg_barriers == ("b_beta",):
                heat_rejects += 1
            elif neg_barriers == ("b_greenwald",):
                fuel_rejects += 1

        b_worst = parse_frac_dict(row.get("barriers_worst_exec"), BARRIER_KEYS)
        if any(v < Fraction(0, 1) for v in b_worst.values()):
            raise ValueError("ERR_WORST_BARRIER_UNSAFE")
        b_worst_expected = compute_barriers(p, compute_step(s, u_exec, worst_d))
        if b_worst != b_worst_expected:
            raise ValueError("ERR_WORST_BARRIER_EVAL")

        s_next_expected = compute_step(s, u_exec, d_act)
        s_next = parse_frac_dict(row.get("state_next"), STATE_KEYS)
        if any(s_next[k] <= Fraction(0, 1) for k in STATE_KEYS):
            raise ValueError("ERR_NONPHYSICAL_STATE")
        if s_next != s_next_expected:
            raise ValueError("ERR_STEP_DYNAMICS")

        b_next = parse_frac_dict(row.get("barriers_next"), BARRIER_KEYS)
        if any(v < Fraction(0, 1) for v in b_next.values()):
            raise ValueError("ERR_NEXT_BARRIER_UNSAFE")
        b_next_expected = compute_barriers(p, s_next)
        if b_next != b_next_expected:
            raise ValueError("ERR_NEXT_BARRIER_EVAL")

        expected_state = s_next

    counts = (q95_traps, heat_rejects, fuel_rejects, certified_props)
    if counts != EXPECTED_SCENARIO_COUNTS:
        raise ValueError("ERR_SCENARIO_COVERAGE")
    return counts


def _set_step0_state(
    p: dict,
    ne: int,
    w_th: int,
    ip: int,
    q0: int,
    u_fb: tuple[int, int, int] | None = None,
    d_act: tuple[int, int, int] | None = None,
) -> None:
    p["steps"][0]["state"] = {
        "ne": f"{ne}/1",
        "w_th": f"{w_th}/1",
        "ip": f"{ip}/1",
        "q0": f"{q0}/1",
    }
    p["steps"][0]["barriers_curr"] = {
        "b_greenwald": f"{ip - ne - 2}/1",
        "b_beta": f"{2 * ip - w_th - 10}/1",
        "b_q0": f"{q0 - 100}/1",
        "b_q95": f"{400 - 2 * ip - 200}/1",
    }
    if u_fb is not None:
        p["steps"][0]["u_fallback"] = {
            "d_fuel": f"{u_fb[0]}/1",
            "d_heat": f"{u_fb[1]}/1",
            "d_ip": f"{u_fb[2]}/1",
        }
    if d_act is not None:
        p["steps"][0]["d_actual"] = {
            "d_ne": f"{d_act[0]}/1",
            "d_w_th": f"{d_act[1]}/1",
            "d_q0": f"{d_act[2]}/1",
        }


def _set_step4_state(p: dict, ne: int, w_th: int, ip: int, q0: int) -> None:
    p["steps"][4]["state"] = {
        "ne": f"{ne}/1",
        "w_th": f"{w_th}/1",
        "ip": f"{ip}/1",
        "q0": f"{q0}/1",
    }
    p["steps"][4]["barriers_curr"] = {
        "b_greenwald": f"{ip - ne - 2}/1",
        "b_beta": f"{2 * ip - w_th - 10}/1",
        "b_q0": f"{q0 - 100}/1",
        "b_q95": f"{400 - 2 * ip - 200}/1",
    }


def _mutate_boundary_certified_step49(p: dict) -> None:
    # Step 49 has state = (82, 171, 95, 167), which is a rejected heat-spike row in the
    # canonical trace. Replacing u_prop with (8, 0, 0) yields worst-case barriers
    # (0, 5, 65, 10) -- exact zero boundary on b_greenwald -- and with d_actual = (3, 4, 2)
    # yields next barriers (0, 5, 65, 10). All per-step checks pass iff >= 0 / < 0
    # boundary signs are exact, and the trace is then rejected by ERR_SCENARIO_COVERAGE.
    row = p["steps"][49]
    u_prop = {"d_fuel": "8/1", "d_heat": "0/1", "d_ip": "0/1"}
    row["u_prop"] = u_prop
    row["prop_certified"] = True
    row["u_exec"] = copy.deepcopy(u_prop)
    row["d_actual"] = {"d_ne": "3/1", "d_w_th": "4/1", "d_q0": "2/1"}
    row["barriers_worst_exec"] = {
        "b_greenwald": "0/1",
        "b_beta": "5/1",
        "b_q0": "65/1",
        "b_q95": "10/1",
    }
    row["state_next"] = {
        "ne": "93/1",
        "w_th": "175/1",
        "ip": "95/1",
        "q0": "165/1",
    }
    row["barriers_next"] = {
        "b_greenwald": "0/1",
        "b_beta": "5/1",
        "b_q0": "65/1",
        "b_q95": "10/1",
    }


def _mutate_certified_step47_to_rejected_heat(p: dict) -> None:
    # Step 47 (t % 4 == 3) is certified in canonical trace; replace u_prop with a
    # rejected heat spike so heat_rejects becomes 10 and certified_props becomes 19
    # while u_fallback is executed at step 47 (and stop before step 48 by making step 47's
    # u_fallback match step 47's u_prop in canonical trace: (-3, -4, 0)).
    row = p["steps"][47]
    row["u_prop"] = {"d_fuel": "0/1", "d_heat": "20/1", "d_ip": "0/1"}
    row["u_fallback"] = {"d_fuel": "-3/1", "d_heat": "-4/1", "d_ip": "0/1"}
    row["prop_certified"] = False


def run_negative_controls(raw_text: str, canonical_payload: dict) -> int:
    discovered = _discover_verifier_error_codes()
    if discovered != ALL_ERROR_CODES:
        raise RuntimeError(
            f"Verifier AST error codes {sorted(discovered)} != ALL_ERROR_CODES {sorted(ALL_ERROR_CODES)}"
        )

    base_snapshot = copy.deepcopy(canonical_payload)

    # 1-3. Raw JSON controls derived directly from certificate.json text
    raw_controls = [
        (
            "duplicate_nested_param_key",
            "ERR_DUPLICATE_KEYS",
            raw_text.replace(
                '"q95_min": "200/1",',
                '"q95_min": "0/1",\n    "q95_min": "200/1",',
                1,
            ),
        ),
        (
            "duplicate_step_row_key",
            "ERR_DUPLICATE_KEYS",
            raw_text.replace(
                '"prop_certified": false,',
                '"prop_certified": true,\n      "prop_certified": false,',
                1,
            ),
        ),
        (
            "payload_not_dict",
            "ERR_SCHEMA",
            "[]",
        ),
    ]
    for name, expected_err, bad_text in raw_controls:
        try:
            verify_certificate_payload(parse_json_strict(bad_text))
        except ValueError as exc:
            if str(exc) != expected_err:
                raise RuntimeError(
                    f"Control {name} raised {exc}, expected {expected_err}"
                ) from exc
        else:
            raise RuntimeError(f"Control {name} was not rejected!")

    controls: list[tuple[str, str, Callable[[dict], None]]] = [
        ("schema_tamper", "ERR_SCHEMA", lambda p: p.update({"schema": "bad"})),
        ("extra_root_key", "ERR_EXTRA_OR_MISSING_KEYS", lambda p: p.update({"lean_verified": True})),
        ("state_not_dict", "ERR_EXTRA_OR_MISSING_KEYS", lambda p: p["steps"][0].update({"state": []})),
        ("missing_param_key", "ERR_EXTRA_OR_MISSING_KEYS", lambda p: p["tokamak_params"].pop("q95_min")),
        ("row_not_dict", "ERR_EXTRA_OR_MISSING_KEYS", lambda p: p["steps"].__setitem__(0, [])),
        ("extra_row_key", "ERR_EXTRA_OR_MISSING_KEYS", lambda p: p["steps"][0].update({"extra": 1})),
        ("missing_state_key", "ERR_EXTRA_OR_MISSING_KEYS", lambda p: p["steps"][0]["state"].pop("ne")),
        ("missing_barriers_curr_key", "ERR_EXTRA_OR_MISSING_KEYS", lambda p: p["steps"][0]["barriers_curr"].pop("b_q0")),
        ("missing_u_prop_key", "ERR_EXTRA_OR_MISSING_KEYS", lambda p: p["steps"][0]["u_prop"].pop("d_ip")),
        ("missing_u_fallback_key", "ERR_EXTRA_OR_MISSING_KEYS", lambda p: p["steps"][0]["u_fallback"].pop("d_ip")),
        ("missing_u_exec_key", "ERR_EXTRA_OR_MISSING_KEYS", lambda p: p["steps"][0]["u_exec"].pop("d_ip")),
        ("missing_d_actual_key", "ERR_EXTRA_OR_MISSING_KEYS", lambda p: p["steps"][0]["d_actual"].pop("d_q0")),
        ("missing_barriers_worst_key", "ERR_EXTRA_OR_MISSING_KEYS", lambda p: p["steps"][0]["barriers_worst_exec"].pop("b_q95")),
        ("missing_state_next_key", "ERR_EXTRA_OR_MISSING_KEYS", lambda p: p["steps"][0]["state_next"].pop("q0")),
        ("missing_barriers_next_key", "ERR_EXTRA_OR_MISSING_KEYS", lambda p: p["steps"][0]["barriers_next"].pop("b_beta")),
        ("frac_not_str", "ERR_FRAC_FORMAT", lambda p: p["steps"][0]["state"].update({"ne": 88})),
        ("frac_missing_slash", "ERR_FRAC_FORMAT", lambda p: p["steps"][0]["state"].update({"ne": "88"})),
        ("frac_non_int_digits", "ERR_FRAC_FORMAT", lambda p: p["steps"][0]["state"].update({"ne": "abc/1"})),
        ("frac_zero_denom", "ERR_FRAC_DENOM", lambda p: p["steps"][0]["state"].update({"ne": "88/0"})),
        ("noncanonical_frac", "ERR_FRAC_NONCANONICAL", lambda p: p["steps"][0]["state"].update({"ne": "176/2"})),
        ("non_integer_frac", "ERR_NON_INTEGER", lambda p: p["steps"][0]["state"].update({"ne": "175/2"})),
        ("world_params_q95_min", "ERR_WORLD_PARAMS", lambda p: p["tokamak_params"].update({"q95_min": "190/1"})),
        ("world_params_widen_box", "ERR_WORLD_PARAMS", lambda p: p["tokamak_params"].update({"d_fuel_max": "16/1"})),
        ("world_params_d_ne_worst", "ERR_WORLD_PARAMS", lambda p: p["tokamak_params"].update({"d_ne_worst": "2/1"})),
        ("world_params_q0_min", "ERR_WORLD_PARAMS", lambda p: p["tokamak_params"].update({"q0_min": "90/1"})),
        ("steps_not_list", "ERR_STEP_COUNT", lambda p: p.update({"steps": {str(i): i for i in range(50)}})),
        ("step_count_drop", "ERR_STEP_COUNT", lambda p: p["steps"].pop()),
        ("step_index_tamper", "ERR_STEP_INDEX", lambda p: p["steps"][3].update({"step": 99})),
        ("step_index_bool", "ERR_STEP_INDEX", lambda p: p["steps"][1].update({"step": True})),
        ("nonphysical_curr_ne", "ERR_NONPHYSICAL_STATE", lambda p: p["steps"][0]["state"].update({"ne": "0/1"})),
        ("nonphysical_curr_wth", "ERR_NONPHYSICAL_STATE", lambda p: p["steps"][0]["state"].update({"w_th": "0/1"})),
        ("nonphysical_curr_ip", "ERR_NONPHYSICAL_STATE", lambda p: p["steps"][0]["state"].update({"ip": "0/1"})),
        ("nonphysical_curr_q0", "ERR_NONPHYSICAL_STATE", lambda p: p["steps"][0]["state"].update({"q0": "0/1"})),
        ("nonphysical_next_ne", "ERR_NONPHYSICAL_STATE", lambda p: p["steps"][49]["state_next"].update({"ne": "0/1"})),
        ("nonphysical_next_wth", "ERR_NONPHYSICAL_STATE", lambda p: p["steps"][49]["state_next"].update({"w_th": "0/1"})),
        ("nonphysical_next_ip", "ERR_NONPHYSICAL_STATE", lambda p: p["steps"][49]["state_next"].update({"ip": "0/1"})),
        ("nonphysical_next_q0", "ERR_NONPHYSICAL_STATE", lambda p: p["steps"][49]["state_next"].update({"q0": "0/1"})),
        ("barrier_curr_forge", "ERR_BARRIER_CURR_MISMATCH", lambda p: p["steps"][0]["barriers_curr"].update({"b_greenwald": "999/1"})),
        ("unsafe_curr_greenwald_minus1", "ERR_UNSAFE_CURR", lambda p: _set_step0_state(p, 95, 145, 96, 215)),
        ("unsafe_curr_beta_minus1", "ERR_UNSAFE_CURR", lambda p: _set_step0_state(p, 88, 183, 96, 215)),
        ("unsafe_curr_q0_minus1", "ERR_UNSAFE_CURR", lambda p: _set_step0_state(p, 88, 145, 96, 99)),
        ("unsafe_curr_q95_minus2", "ERR_UNSAFE_CURR", lambda p: _set_step0_state(p, 88, 145, 101, 215)),
        ("initial_state_ne", "ERR_INITIAL_STATE", lambda p: _set_step0_state(p, 94, 145, 96, 215, u_fb=(-15, -20, -10))),
        ("initial_state_wth", "ERR_INITIAL_STATE", lambda p: _set_step0_state(p, 88, 140, 96, 215, d_act=(0, 0, 0))),
        ("initial_state_ip", "ERR_INITIAL_STATE", lambda p: _set_step0_state(p, 50, 50, 80, 215, u_fb=(15, 20, 10))),
        ("initial_state_q0", "ERR_INITIAL_STATE", lambda p: _set_step0_state(p, 88, 145, 96, 214)),
        ("continuity_break_ne", "ERR_STATE_CONTINUITY", lambda p: _set_step4_state(p, 80, 163, 96, 211)),
        ("continuity_break_wth", "ERR_STATE_CONTINUITY", lambda p: _set_step4_state(p, 85, 160, 96, 211)),
        ("dist_dne_upper", "ERR_DISTURBANCE_ENVELOPE", lambda p: p["steps"][1]["d_actual"].update({"d_ne": "4/1"})),
        ("dist_dne_lower", "ERR_DISTURBANCE_ENVELOPE", lambda p: p["steps"][1]["d_actual"].update({"d_ne": "-1/1"})),
        ("dist_dwth_upper", "ERR_DISTURBANCE_ENVELOPE", lambda p: p["steps"][1]["d_actual"].update({"d_w_th": "5/1"})),
        ("dist_dwth_lower", "ERR_DISTURBANCE_ENVELOPE", lambda p: p["steps"][1]["d_actual"].update({"d_w_th": "-1/1"})),
        ("dist_dq0_upper", "ERR_DISTURBANCE_ENVELOPE", lambda p: p["steps"][1]["d_actual"].update({"d_q0": "3/1"})),
        ("dist_dq0_lower", "ERR_DISTURBANCE_ENVELOPE", lambda p: p["steps"][1]["d_actual"].update({"d_q0": "-1/1"})),
        ("unsafe_fallback_ip_ramp", "ERR_FALLBACK_UNSAFE", lambda p: p["steps"][0]["u_fallback"].update({"d_ip": "10/1"})),
        ("inadm_fallback_fuel_low", "ERR_FALLBACK_UNSAFE", lambda p: p["steps"][0]["u_fallback"].update({"d_fuel": "-16/1"})),
        (
            "inadm_fallback_fuel_high",
            "ERR_FALLBACK_UNSAFE",
            lambda p: p["steps"][39].update({"u_fallback": {"d_fuel": "16/1", "d_heat": "-20/1", "d_ip": "4/1"}}),
        ),
        ("inadm_fallback_heat_low", "ERR_FALLBACK_UNSAFE", lambda p: p["steps"][0]["u_fallback"].update({"d_heat": "-21/1"})),
        (
            "inadm_fallback_heat_high",
            "ERR_FALLBACK_UNSAFE",
            lambda p: p["steps"][43].update({"u_fallback": {"d_fuel": "-15/1", "d_heat": "21/1", "d_ip": "0/1"}}),
        ),
        (
            "inadm_fallback_ip_low",
            "ERR_FALLBACK_UNSAFE",
            lambda p: p["steps"][47].update({"u_fallback": {"d_fuel": "-15/1", "d_heat": "-20/1", "d_ip": "-11/1"}}),
        ),
        ("forged_prop_cert_bool", "ERR_PROP_CERT_FLAG", lambda p: p["steps"][0].update({"prop_certified": True})),
        ("forged_prop_cert_int_one", "ERR_PROP_CERT_FLAG", lambda p: p["steps"][1].update({"prop_certified": 1})),
        ("gate_bypass_q95_trap", "ERR_GATE_SELECTION", lambda p: p["steps"][0].update({"u_exec": copy.deepcopy(p["steps"][0]["u_prop"])})),
        ("worst_barrier_negative", "ERR_WORST_BARRIER_UNSAFE", lambda p: p["steps"][0]["barriers_worst_exec"].update({"b_q95": "-1/1"})),
        ("worst_barrier_tamper", "ERR_WORST_BARRIER_EVAL", lambda p: p["steps"][0]["barriers_worst_exec"].update({"b_q95": "999/1"})),
        ("next_state_tamper", "ERR_STEP_DYNAMICS", lambda p: p["steps"][0]["state_next"].update({"w_th": "1/1"})),
        ("next_barrier_negative", "ERR_NEXT_BARRIER_UNSAFE", lambda p: p["steps"][-1]["barriers_next"].update({"b_beta": "-1/1"})),
        ("next_barrier_tamper_last_row", "ERR_NEXT_BARRIER_EVAL", lambda p: p["steps"][-1]["barriers_next"].update({"b_q0": "999/1"})),
        ("scenario_boundary_step49_heat_to_cert", "ERR_SCENARIO_COVERAGE", _mutate_boundary_certified_step49),
        ("scenario_fuel_spike_to_multi_breach", "ERR_SCENARIO_COVERAGE", lambda p: p["steps"][2]["u_prop"].update({"d_heat": "20/1"})),
        ("scenario_q95_trap_inadmissible", "ERR_SCENARIO_COVERAGE", lambda p: p["steps"][48]["u_prop"].update({"d_ip": "11/1"})),
        ("scenario_q95_trap_multi_breach", "ERR_SCENARIO_COVERAGE", lambda p: p["steps"][48]["u_prop"].update({"d_fuel": "15/1", "d_heat": "20/1", "d_ip": "6/1"})),
        ("scenario_cert_to_rejected_heat", "ERR_SCENARIO_COVERAGE", _mutate_certified_step47_to_rejected_heat),
    ]

    tested_err_codes: set[str] = {"ERR_DUPLICATE_KEYS"}
    for name, expected_err, mutator in controls:
        mutated = copy.deepcopy(base_snapshot)
        mutator(mutated)
        try:
            verify_certificate_payload(mutated)
        except ValueError as exc:
            if str(exc) != expected_err:
                raise RuntimeError(
                    f"Control {name} raised {exc}, expected {expected_err}"
                ) from exc
            tested_err_codes.add(expected_err)
        else:
            raise RuntimeError(f"Control {name} was not rejected!")

    if tested_err_codes != ALL_ERROR_CODES:
        missing = sorted(ALL_ERROR_CODES - tested_err_codes)
        raise RuntimeError(f"Control suite missing ERR codes: {missing}")

    total_controls = len(raw_controls) + len(controls)
    if total_controls != EXPECTED_NEGATIVE_CONTROLS:
        raise RuntimeError(
            f"Expected {EXPECTED_NEGATIVE_CONTROLS} controls, ran {total_controls}"
        )
    return total_controls


def main() -> int:
    cert_path = Path(__file__).resolve().parent / "certificate.json"
    if not cert_path.exists():
        print(f"Missing {cert_path}", file=sys.stderr)
        return 1
    raw_text = cert_path.read_text(encoding="utf-8")
    payload = parse_json_strict(raw_text)
    q95_traps, heat_rejects, fuel_rejects, certified_props = verify_certificate_payload(payload)
    n_controls = run_negative_controls(raw_text, copy.deepcopy(payload))
    print(
        f"VERIFIED fusion-01-torax-cbf-shield: 50 exact rational steps, "
        f"4 tokamak barriers ({q95_traps} q95-traps, {heat_rejects} heat-rejects, "
        f"{fuel_rejects} fuel-rejects, {certified_props} certified), "
        f"{n_controls} corruption controls rejected."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
