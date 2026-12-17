# ADR 0002: `FormalCore.Shield` is the one shield theorem; cases supply obligations

> Public subset: cut down from the private repository's file of the same path. Its amendments are left out.
> Most are about the private repository's cases; the first of them also records
> two changes to the core that this tree holds: `CertSound` asks for a safe next state only from
> a safe state, and the induction is stated for any controller that outputs certified actions at
> safe states. Two record additions to the core: finite traces (`FormalCore/Trace.lean`) and the
> sensor-reading extension (`FormalCore/Bridge.lean`). So two sentences below predate the core
> as it is here: the Decision's line on `CertSound`, and the remark that sensor bias would need
> an observation map. `FormalCore/Shield.lean` has the current statements. The Consequences
> section keeps only what holds of this tree's CI.

**Status:** accepted 2026-10-29

## Context

The shield cases restate the same Simplex argument. The safety they prove holds by induction, given three things:
- the gate checks the worst corner;
- the fallback is certified everywhere safe;
- the dynamics move barriers monotonically in the disturbance.

Each case re-proves that induction under its own names. The 2026-10-28 review found two consequences:
- **Inflated theorem counts.** The re-proved induction is counted again in every case.
- **Weaknesses go unseen.** Nothing rules out a shield that certifies only its fallback, such as an always-halt gate. No shared statement covers a plant that differs from its model.

## Decision

`FormalCore/Shield.lean` uses `Init` only. It states the argument once, over an abstract `Spec`: `step`, `Safe`, `Admissible`, `ValidDist`, and `cert : σ → α → Bool`.

**Obligations a case discharges** (`Certified`):
- `CertSound`: a certified action is admissible, and safe for every valid disturbance.
- `Viable`: the fallback is certified at every safe state.
- `Permissive`: some safe state certifies an action that differs from the fallback **in effect**: under some valid disturbance it leads to a different next state. This is a non-vacuity check on the certificate. It rules out a `cert` that accepts only the fallback, or only no-ops equivalent to it. It does **not** guarantee that a given run executes a non-fallback action, because the witness may be unreachable. For a run-level statement, `PermissiveAt s0` pins the witness to the run's initial state. `first_step_passes` then shows that the closed loop's first transition is the witness's, and differs from the fallback's.
- `DistNonempty`: the disturbance envelope is inhabited. Without it, `CertSound` and the trajectory theorems hold vacuously. Review found an empty-envelope `Spec` that met the first three obligations as they then stood. `Permissive` was then changed to ask for a valid disturbance, so it now implies this one; `DistNonempty` is kept as its own obligation.

`Admissible` may be trivial (`fun _ => True`) when a case builds its actuator bounds into the action type. `Certified` does not require a non-trivial `Admissible`.

**What follows generically:**
- `trajectory_safe`: every step of the closed loop is safe and executes an admissible action.
- `Certified.passes_witness`: the gate actually passes the permissive witness through.

**Model mismatch:** `MismatchAbsorbed` plus `trueTrajectory_safe` cover a true plant that differs from the model. The hypothesis is about the transitions the gate can actually produce: from a safe state, under a certified action. Each such true transition must equal a model transition under some certified disturbance. Then the true closed loop is safe, and every executed action is admissible. This is how a margin enters the proofs. The gate reads the true state, so this covers dynamics mismatch, not sensor bias, which would need an observation map.

**Where instances live:** cases are re-expressed in `FormalInstances/<case>.lean`, outside `legacy/`, so the Lean modules under `legacy/` do not change. The first instance is fusion-01, `FormalInstances/Fusion01.lean`:
- It proves soundness from the case's existing lemma, and viability from `defaultTokamak_viable`.
- It supplies a permissive witness (holding the actuators at zero in a safe state is certified), the same witness as `PermissiveAt`, and a valid disturbance (zero).
- It shows the generic trajectory equals `toraxShieldedTrajectory`, and recovers the case's trajectory theorem from the generic one.
- `densitySource_absorbed`: certifying with margin `m` absorbs an unmodeled density source `c ≤ m`.
- `defaultFallback_not_viable_with_margin`: the default fallback has **zero** density margin. It stops being viable once the envelope widens by 1.
- `marginFallback_viable`: a fallback that sheds `m` extra fuel is viable for every `0 ≤ m ≤ 10`.
- `densitySource_closed_loop_safe` combines these end to end. The true plant with an unmodeled density source `c ≤ m`, under margin `m` and `marginFallback m`, is safe at every step and executes only admissible actions.
- Caveats: the envelope is one-sided, so negative sources are absorbed even if they drive `ne` below zero. This is a density-source result only: it says nothing about gain error or sensor bias.

## Metrics

For each library, `tools/AxiomReport.lean` reports:
- authored theorems split into **general** (they quantify over something) and **closed** (statements about fixed values), using the structural classifier described below;
- how many authored theorems depend on `Classical.choice`.

**Soundness gate.** It checks every constant in the package's modules, private and compiler-internal ones included. It fails on:
- a declared `axiom`, including `native_decide`'s generated axioms;
- `sorryAx`, `Lean.ofReduceBool` / `Lean.ofReduceNat`, or any non-standard axiom;
- an `unsafe`, `partial` or `opaque` declaration;
- an `@[implemented_by]` or `@[extern]` attribute. These cannot affect kernel proofs on their own. They are rejected because a later step runs compiled definitions.

The compiler's own `_unsafe_rec` helpers for ordinary recursive definitions are exempt. Negative tests rejected all of these: a private axiom, a private theorem using it, a private `native_decide`, `implemented_by`, a user `partial def`, and a non-`Formal*` library declaring `axiom falseProof : False`.

**Counts.** Only authored theorems are counted, including private ones. Auto-generated lemmas and projections are excluded. "General" is classified structurally: a binder whose variable is used, possibly under hypotheses, inside `∧`, `∨`, `↔` or `∃`, or in a structure field such as `Certified`'s. Negations such as `¬ cert s a` count as closed.

**Inventory.** The import list and library list are generated from `lakefile.toml` (via `tomllib`). The generator uses Lake 4.34.1's glob semantics exactly: `X.*` is `X` plus its submodules, and `X.+` is the submodules only. `--check` also fails in two cases:
- `defaultTargets` differs from the declared libraries;
- any `.lean` file in the repository is built by no library. This is a filesystem scan, independent of the enumeration. It excludes only `tools/`, `.lake/`, and the `cases/` and `validation/` trees directly under a library's `srcDir`.

The report itself also fails if any imported module falls outside `Init`, `Std`, `Lean` and the covered libraries.

Only genuine compiler `_unsafe_rec` helpers are exempt from the `partial` check: the parent must be a safe `def`. `unsafe` is never exempt. Auto-generated lemmas are recognized by the kind of their parent declaration, not by name alone, so an authored `theorem Foo.ext` in a plain namespace is counted.

Not checked: `@[csimp]`. Each replacement it makes is backed by a proved equation, so it cannot make compiled code differ from what was proved.

The counts are generated: [`docs/metrics.md`](../metrics.md) gives the split per library and per module, and CI checks it against the report it runs (ADR 0004, which is not in this tree).

## Consequences

- CI (`.github/workflows/ci.yml`) builds every library with `--wfail` and runs the axiom report and `leanchecker`.

