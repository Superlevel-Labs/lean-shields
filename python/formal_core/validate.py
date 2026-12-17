#!/usr/bin/env python3
# Public subset: cut down from the private repository's file of the same path.
# Kept: the names this tree's tools and tests use.
"""What this tree uses of the private case validator: the pinned toolchain, the repository root,
the decided axioms and the trajectory-order probes."""

from __future__ import annotations

import copy
import json
from pathlib import Path

MONOREPO_ROOT = Path(__file__).resolve().parents[2]

PINNED_LEAN_TOOLCHAIN = "leanprover/lean4:v4.34.1"

PINNED_LEAN_COMMIT = "5045d0056413266e57c625dcd7c365b10e377c52"

DECIDED_AXIOMS = frozenset({"propext", "Quot.sound"})

ORDER_CODES: dict[str, tuple[str, ...]] = {
    "reorder_rows": ("ERR_INITIAL_STATE",),
    "reorder_keep_init": ("ERR_STATE_CONTINUITY",),
    "reorder_mid": ("ERR_STATE_CONTINUITY",),
    "reorder_last": ("ERR_STATE_CONTINUITY",),
    "initial_state_tamper": ("ERR_INITIAL_STATE",),
}

# No harness is pinned in this tree; LeanLint reads this table.
FROZEN_HARNESS_SHA256: dict[str, str] = {}


def row_list_key(cert: dict) -> str | None:
    """Where a trajectory certificate keeps its rows: `trajectory` or `steps`, or None."""
    return next((key for key in ("trajectory", "steps") if isinstance(cert.get(key), list)), None)


def next_pairs(row: dict) -> list[tuple[str, str]]:
    """A trajectory row's (current key, next key) pairs: `k` and `k_next`, `k` and `next_k`, and `k_curr` and `k_next`."""
    pairs: set[tuple[str, str]] = set()
    for key in row:
        stem = key[: -len("_next")] if key.endswith("_next") else None
        for cur in (stem, f"{stem}_curr" if stem else None, key[len("next_") :] if key.startswith("next_") else None):
            if cur and cur in row:
                pairs.add((cur, key))
    return sorted(pairs)


def order_probes(base: dict) -> list[tuple[str, str | None, str]]:
    """The trajectory-order probes: (probe, payload, the untampered certificate in the
    payload's format). The payload is None where the certificate has no row list of at least 3
    rows. reorder_rows reverses the rows, reorder_keep_init keeps row 0 and reverses the rest,
    reorder_mid reverses the second half, reorder_last swaps the last two (each renumbered), and
    initial_state_tamper gives row 0 the current values of the first later row that differs."""
    untampered = json.dumps(base, indent=2) + "\n"
    key = row_list_key(base)
    rows: list = base[key] if key else []
    if len(rows) < 3 or not all(isinstance(row, dict) for row in rows):
        return [(name, None, untampered) for name in ORDER_CODES]

    def payload(new_rows: list[dict]) -> str:
        p = copy.deepcopy(base)
        p[key] = new_rows
        return json.dumps(p, indent=2) + "\n"

    def renumbered(order: list[dict]) -> list[dict]:
        out = copy.deepcopy(order)
        for i, row in enumerate(out):
            row["step"] = i
        return out

    current = [cur for cur, _ in next_pairs(rows[0])]
    source = next((row for row in rows[1:] if all(c in row for c in current) and any(row[c] != rows[0][c] for c in current)), None)
    moved = copy.deepcopy(rows)
    if source is not None:
        for c in current:
            moved[0][c] = copy.deepcopy(source[c])
    half = len(rows) // 2
    return [
        ("reorder_rows", payload(renumbered(rows[::-1])), untampered),
        ("reorder_keep_init", payload(renumbered(rows[:1] + rows[:0:-1])), untampered),
        ("reorder_mid", payload(renumbered(rows[:half] + rows[half:][::-1])), untampered),
        ("reorder_last", payload(renumbered([*rows[:-2], rows[-1], rows[-2]])), untampered),
        ("initial_state_tamper", payload(moved), untampered),
    ]
