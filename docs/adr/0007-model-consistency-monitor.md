# ADR 0007: A runtime monitor checks the model's disturbance assumption

> Public subset: the private repository's file, with passages about cases that are not in this
> tree left out or reworded (`PROVENANCE.md`).

**Status:** accepted 2026-11-02; proposed 2026-10-31. The change added `FormalCore/Monitor.lean`, a pilot for gsai-01, and this ADR.

## Context

The core's safety theorems assume that every disturbance is valid (`hDist`), or that the true plant's mismatch is absorbed by the envelope (`MismatchAbsorbed`). These are assumptions, and nothing checks them at runtime. A `Safe` check on observed states sees a violation only once a state is already unsafe.

## Decision

**Add a monitor.** For one observed transition `(s, a, s')`, the state, the executed action and the next state, `Explained S s a s'` says that some valid disturbance explains it: `∃ d, S.ValidDist d ∧ S.step s a d = s'`. A `Bool` decider for `Explained` is the monitor. It fires when the decider returns `false`. `FormalCore/Monitor.lean` adds:
- `Explained`, with `ExplainSound` and `ExplainComplete` for deciders;
- two decider constructors, each with a soundness and a completeness theorem. `explainOfRecover` inverts the step with a `recover` function; its completeness theorem assumes `recover` is a left inverse of the step on valid disturbances. `explainOfList` tries every disturbance in a list; its completeness theorem assumes the list holds every valid one. Both conditions are sufficient, not necessary;
- logs: rows of `(proposal, fallback, observed next state)`, with `ExplainedLog`, its `Bool` form `explainedLogB`, and the gate's columns;
- log certificates, `LogCertificate`, which mirror `TraceCertificate`.

**What the monitor adds beyond a `Safe` check.**
1. **No false alarms, no missed failures.** With a complete decider, the monitor never fires on a step the model explains. With a sound decider, on a gated step from a safe state under a certified action, it fires whenever the next state is unsafe (`explainB_false_of_unsafe`, the contrapositive of `CertSound`). A plant that satisfies `MismatchAbsorbed` makes only explained transitions on a gated step (`explained_of_mismatchAbsorbed`), so a complete decider never fires on them (`explainB_true_of_mismatchAbsorbed`).
2. **Early warning.** It can fire while every state is still safe: a disturbance outside the envelope that the margin absorbed, or plant dynamics that depart from the model step. `EarlyWarning S` is a per-case witness that this can happen, and a sound decider fires there (`EarlyWarning.fires`). Like `Permissive`, it is a non-vacuity check, and its witness state may be unreachable. It separates the monitor from a `Safe` check; it does not imply `DistNonempty`. Conversely, if `¬ EarlyWarning S`, a complete decider fires on a gated step only at an unsafe next state (`not_safe_of_fires_of_not_earlyWarning`). A sound and complete decider's one-step verdict on a gated step is then exactly a `Safe` check on the next state. That concerns one-step verdicts only: item 3 holds either way.
3. **Certificates from logs.** A log records proposals, fallbacks and observed states, but no disturbances. An explained log is a model run: `ExplainedLog.exists_trace` gives a valid triple trace with the same proposals, fallbacks, states and columns. `LogCertificate.Holds.toTrace` turns a log certificate that holds into a `TraceCertificate` that holds, so ADR 0006's payoff applies, including `Holds.states_safe`.

**A `false` verdict on a log has two causes.** Like `ValidListTrace`, `explainedLogB` also fails on a row whose fallback is not certified. So `false` means a model violation or a gate fault, and the verdict does not say which. gsai-01's `gateFaultLog_fires` pins this: the row's transition is explained, but its fallback is outside the actuator box. As for trace certificates, a `false` verdict means `¬ ExplainedLog` or `¬ HoldsAt` only for complete deciders (`not_explainedLog_of_explainedLogB_eq_false`, `LogCertificate.not_holdsAt_of_checkAtB_eq_false`).

**Everything is stated over lists.** From `∀ t, ∃ d, …`, a `Nat`-indexed disturbance sequence `d : Nat → δ` needs `Classical.choice`. Over a finite list, the same existence follows by list induction with no axiom. `ExplainedLog.exists_trace` depends on no axioms, and every constant of the module on `propext` and `Quot.sound` at most. As in `Trace` and `CertCheck`, the module proves no safety by an induction of its own: `ExplainedLog.states_safe` goes through `listTrajectory_safe_along`.

## Pilots

- **gsai-01, by recovery.** The step is `x + u - d`, so `recover x u x' = x + u - x'`. The monitor is sound and complete for every `WorldParams`. At `standardWorld`, `early_warning` holds: from `200` under the fallback `5`, the safe state `199` needs `d = 6`, outside the envelope `d ≤ 5`. On a run: a 10-row log certificate checks by `decide`. Its disturbances lie in `[0, 5]`, so it also checks with the case's Python envelope `0 ≤ d ≤ dWorst`. A log whose third row needs `d = 6` stays safe while the monitor fires on it; its first two rows are explained and the third row's fallback is certified, so the verdict is the model violation, not a gate fault. The same log certificate with its rows and columns reversed fails `checkAtB` (ADR 0006's R2 attack). That rejection comes from the first reversed row, which is not explained, so two further tests change only one gate flag or one executed action, and both fail `checkAtB`. In a scratch copy with `recover x u x' = x + u + x'`, which is not a left inverse, soundness still builds and completeness does not: the left-inverse lemma fails, and the mutant monitor rejects explained transitions.

## Limits

- The monitor reads the true state exactly, as the core gate does. It does not cover sensor error. Combining it with `FormalCore.Bridge`'s pessimistic readings is future work.
- It detects the violating step after the step happens. It cannot prevent that step. It warns before any state is unsafe only when the margin absorbs the violation.
- It checks one step at a time. It says nothing about whether the sequence of recovered disturbances is plausible over time.
- Where `ValidDist` is one-sided (gsai-01, fusion-01), `Explained` accepts disturbances the Python checkers reject, as ADR 0006 notes for certificates. gsai-01's monitor explains a jump from `200` to `1000` under `5`, because `d = -795` satisfies `d ≤ 5` (`one_sided_accepts`).
- There is no mode switch. A conservative fallback mode needs a recoverability margin: the state must still be inside the new mode's viable region when the switch happens.
- There is no Python monitor. A runtime copy must come from Lean export (the DiffExport route), not hand transcription.

## Rollout

1. Another additive case needs only a `recover` function and its left-inverse lemma.
2. An emitter that turns real run logs into `LogCertificate` literals follows the trajectory emitter.
