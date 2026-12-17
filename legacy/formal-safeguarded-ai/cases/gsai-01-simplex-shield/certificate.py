#!/usr/bin/env python3
"""Exact rational certificate producer for gsai-01-simplex-shield.

Generates a 40-step exact rational trajectory in standardWorld starting at the
safety boundary x_0 = 100 (B(x_0) = 0), under an untrusted policy that proposes
both CBF-violating actions (overridden by the verified fallback u_fallback = 5)
and CBF-certified actions (passed through unmodified), exercising zero barrier
slack at the boundary as well as interior non-integer rational decay bounds.
"""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path


def frac_str(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}"


def generate_certificate() -> dict:
    b_min = Fraction(100, 1)
    u_min = Fraction(-20, 1)
    u_max = Fraction(20, 1)
    d_worst = Fraction(5, 1)
    alpha = Fraction(1, 2)

    x = Fraction(100, 1)
    steps = []

    for t in range(40):
        # Untrusted policy alternates between proposals that fail the CBF decay
        # condition and proposals that satisfy it.
        if t % 3 == 0:
            u_prop = Fraction(-20, 1)
        elif t % 3 == 1:
            u_prop = Fraction(-8, 1)
        else:
            u_prop = Fraction(4, 1)

        u_fallback = Fraction(5, 1)  # Compensates worst-case disturbance d_worst = 5
        d_actual = Fraction(5, 1) if t == 0 else Fraction(3 + (t % 3), 1)  # Exercises b_next = 0 at t = 0 and [3, 5] thereafter

        b_curr = x - b_min
        b_worst_prop = (x + u_prop - d_worst) - b_min
        prop_admissible = u_min <= u_prop <= u_max
        prop_barrier_ok = b_worst_prop >= (Fraction(1, 1) - alpha) * b_curr
        prop_valid = bool(prop_admissible and prop_barrier_ok)

        u_exec = u_prop if prop_valid else u_fallback
        b_worst_exec = (x + u_exec - d_worst) - b_min
        b_rhs = (Fraction(1, 1) - alpha) * b_curr
        slack = b_worst_exec - b_rhs

        x_next = x + u_exec - d_actual
        b_next = x_next - b_min

        steps.append(
            {
                "step": t,
                "x": frac_str(x),
                "b_curr": frac_str(b_curr),
                "u_prop": frac_str(u_prop),
                "u_fallback": frac_str(u_fallback),
                "prop_certified": prop_valid,
                "u_exec": frac_str(u_exec),
                "d_actual": frac_str(d_actual),
                "b_worst_exec": frac_str(b_worst_exec),
                "b_rhs_bound": frac_str(b_rhs),
                "certificate_slack": frac_str(slack),
                "x_next": frac_str(x_next),
                "b_next": frac_str(b_next),
            }
        )
        x = x_next

    return {
        "schema": "gsai-01-simplex-shield-v1",
        "world": {
            "b_min": frac_str(b_min),
            "u_min": frac_str(u_min),
            "u_max": frac_str(u_max),
            "d_worst": frac_str(d_worst),
            "alpha": frac_str(alpha),
        },
        "steps": steps,
    }


def main() -> None:
    out_path = Path(__file__).resolve().parent / "certificate.json"
    cert = generate_certificate()
    out_path.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {len(cert['steps'])} exact rational shield steps to {out_path}")


if __name__ == "__main__":
    main()
