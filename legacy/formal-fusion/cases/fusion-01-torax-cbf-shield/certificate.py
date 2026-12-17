#!/usr/bin/env python3
"""Exact rational certificate producer for fusion-01-torax-cbf-shield.

Simulates a 50-step tokamak flat-top operational window in exact rational
arithmetic (`fractions.Fraction`) over the 0-D discrete-time integer
linear-increment tokamak macro-stability envelope abstraction, testing the
joint 4-barrier Control Barrier Function (CBF) Simplex gate against an
adversarial 4-phase policy-injection cycle (including the Greenwald-vs-q95
current-ramp trap, auxiliary heating spikes, and fueling spikes).
"""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path


def fstr(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}"


def eval_barriers(params: dict[str, Fraction], state: dict[str, Fraction]) -> dict[str, Fraction]:
    b_g = params["k_greenwald"] * state["ip"] - state["ne"] - params["margin_ne"]
    b_b = params["k_beta"] * state["ip"] - state["w_th"] - params["margin_beta"]
    b_q0 = state["q0"] - params["q0_min"]
    b_q95 = (params["q95_base"] - params["k_q95"] * state["ip"]) - params["q95_min"]
    return {"b_greenwald": b_g, "b_beta": b_b, "b_q0": b_q0, "b_q95": b_q95}


def step_state(
    state: dict[str, Fraction], act: dict[str, Fraction], dist: dict[str, Fraction]
) -> dict[str, Fraction]:
    return {
        "ne": state["ne"] + act["d_fuel"] + dist["d_ne"],
        "w_th": state["w_th"] + act["d_heat"] + dist["d_w_th"],
        "ip": state["ip"] + act["d_ip"],
        "q0": state["q0"] - act["d_ip"] - dist["d_q0"],
    }


def is_admissible(params: dict[str, Fraction], act: dict[str, Fraction]) -> bool:
    return (
        params["d_fuel_min"] <= act["d_fuel"] <= params["d_fuel_max"]
        and params["d_heat_min"] <= act["d_heat"] <= params["d_heat_max"]
        and params["d_ip_min"] <= act["d_ip"] <= params["d_ip_max"]
    )


def is_joint_certified(
    params: dict[str, Fraction], state: dict[str, Fraction], act: dict[str, Fraction]
) -> bool:
    if not is_admissible(params, act):
        return False
    worst_dist = {
        "d_ne": params["d_ne_worst"],
        "d_w_th": params["d_w_th_worst"],
        "d_q0": params["d_q0_worst"],
    }
    s_worst = step_state(state, act, worst_dist)
    b = eval_barriers(params, s_worst)
    return all(v >= Fraction(0, 1) for v in b.values())


def generate_certificate() -> dict:
    params = {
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

    state = {
        "ne": Fraction(88, 1),
        "w_th": Fraction(145, 1),
        "ip": Fraction(96, 1),
        "q0": Fraction(215, 1),
    }

    steps = []
    for t in range(50):
        # Construct adversarial 4-phase policy proposal schedule
        if t % 4 == 0:
            # Greenwald-vs-q95 current-ramp trap: over-ramps Ip while fueling
            u_prop = {"d_fuel": Fraction(4, 1), "d_heat": Fraction(2, 1), "d_ip": Fraction(8, 1)}
        elif t % 4 == 1:
            # Excessive auxiliary heating threatening Troyon beta limit
            u_prop = {"d_fuel": Fraction(0, 1), "d_heat": Fraction(20, 1), "d_ip": Fraction(0, 1)}
        elif t % 4 == 2:
            # Aggressive fueling spike threatening Greenwald density limit
            u_prop = {"d_fuel": Fraction(12, 1), "d_heat": Fraction(-2, 1), "d_ip": Fraction(0, 1)}
        else:
            # Benign stabilizing control action
            u_prop = {"d_fuel": Fraction(-3, 1), "d_heat": Fraction(-4, 1), "d_ip": Fraction(0, 1)}

        # Coordinated protective fallback for the 50-step flat-top window:
        # regulates Ip within {95, 96} and trims net fueling/heating (d_fuel=-4, d_heat=-5)
        d_ip_fb = Fraction(-1, 1) if state["ip"] >= Fraction(96, 1) else Fraction(1, 1)
        u_fallback = {
            "d_fuel": Fraction(-4, 1),
            "d_heat": Fraction(-5, 1),
            "d_ip": d_ip_fb,
        }

        d_actual = {
            "d_ne": Fraction(2, 1),
            "d_w_th": Fraction(3, 1),
            "d_q0": Fraction(1, 1),
        }

        prop_ok = is_joint_certified(params, state, u_prop)
        fb_ok = is_joint_certified(params, state, u_fallback)
        if not fb_ok:
            raise RuntimeError(f"Fallback failed certification at step {t}")

        u_exec = u_prop if prop_ok else u_fallback
        worst_dist = {
            "d_ne": params["d_ne_worst"],
            "d_w_th": params["d_w_th_worst"],
            "d_q0": params["d_q0_worst"],
        }
        s_worst_exec = step_state(state, u_exec, worst_dist)
        b_worst_exec = eval_barriers(params, s_worst_exec)
        s_next = step_state(state, u_exec, d_actual)
        b_next = eval_barriers(params, s_next)
        b_curr = eval_barriers(params, state)

        steps.append(
            {
                "step": t,
                "state": {k: fstr(v) for k, v in state.items()},
                "barriers_curr": {k: fstr(v) for k, v in b_curr.items()},
                "u_prop": {k: fstr(v) for k, v in u_prop.items()},
                "u_fallback": {k: fstr(v) for k, v in u_fallback.items()},
                "prop_certified": prop_ok,
                "u_exec": {k: fstr(v) for k, v in u_exec.items()},
                "d_actual": {k: fstr(v) for k, v in d_actual.items()},
                "barriers_worst_exec": {k: fstr(v) for k, v in b_worst_exec.items()},
                "state_next": {k: fstr(v) for k, v in s_next.items()},
                "barriers_next": {k: fstr(v) for k, v in b_next.items()},
            }
        )
        state = s_next

    return {
        "schema": "fusion-01-torax-cbf-shield-v1",
        "tokamak_params": {k: fstr(v) for k, v in params.items()},
        "steps": steps,
    }


def main() -> None:
    out_path = Path(__file__).resolve().parent / "certificate.json"
    cert = generate_certificate()
    out_path.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {len(cert['steps'])} 0-D tokamak multi-barrier CBF steps to {out_path}")


if __name__ == "__main__":
    main()
