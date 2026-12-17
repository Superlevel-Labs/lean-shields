import FormalCore.Monitor
import FormalInstances.Gsai01

/-!
gsai-01 monitor pilot: the decider by recovery.

The step is `x + u - d`, so the one disturbance that takes `x` to `x'` under `u` is
`x + u - x'`. `explainB` recovers it and checks it against the envelope `d ≤ dWorst`. It is
sound and complete for every `WorldParams`: completeness is the left-inverse lemma
`recover_step`.

* `early_warning`: at `standardWorld`, from `200` under the fallback `5`, the safe state `199`
  needs `d = 6`, outside the envelope. The monitor fires while every state is safe.
* `explainedLog_checks`: a 10-row log certificate, every row produced by a disturbance in
  `[0, 5]`, checks from the pinned `s0`. `explainedLog_checks_two_sided`: it also checks with
  the case's Python envelope `0 ≤ d ≤ dWorst`.
* `earlyLog_states_safe` and `earlyLog_fires`: a log whose third row needs `d = 6` stays safe
  throughout, and the monitor fires on it. `earlyLog_prefix_explained` and
  `earlyLog_row3_unexplained` pin why: the first two rows are explained, and at the third row
  the fallback is certified and the transition is not explained. So the verdict is the model
  violation, not a gate fault. `earlyLog_not_explained` is the same verdict as a `Prop`. That is
  early warning on a run, not only on one transition.

The remaining theorems pin the edge cases:
* `boundary_explained` and `boundary_unexplained`: `d = dWorst` is explained, `d = dWorst + 1`
  is not.
* `one_sided_accepts`: the envelope is one-sided, so `d = -795` is valid and the monitor
  explains a jump from `200` to `1000`. That is correct for the `Spec`, whose envelope bounds
  the disturbance from above only; the case's Python checker also asks `0 ≤ d`.
* `empty_log_checks`: the empty log checks from a safe pinned `s0`.
* `gateFaultLog_fires`: a row whose transition is explained (`d = 5`) but whose fallback `30` is
  not certified fails the log check. A `false` verdict means a model violation or a gate fault.
* `reversedLog_rejected`: the explained log with its rows and columns reversed fails the check
  (ADR 0006's R2 attack, on logs). Its first reversed row is not explained, so this does not
  exercise the columns. `flippedGateLog_rejected` and `wrongExecLog_rejected` do: the rows are
  the explained log's, with one wrong gate flag or one wrong executed action.
-/

namespace FormalInstances.Gsai01Monitor

open FormalCore.Shield
open FormalInstances.Gsai01 (spec)
open FormalSafeguardedAI.SimplexShield (WorldParams Safe certificateValid standardWorld)

/-- The one disturbance that takes `x` to `x'` under `u`. -/
def recover (x u x' : Int) : Int := x + u - x'

/-- The gsai-01 monitor at world `w`. -/
def explainB (w : WorldParams) : Int → Int → Int → Bool :=
  explainOfRecover (spec w) (fun d => decide (d ≤ w.dWorst)) recover

def safeB (x : Int) : Bool := decide (Safe standardWorld x)

/-- The pilot logs' initial state, pinned outside the literals. These logs are not the committed
    certificate, so the pin is local to this pilot; the committed certificate's is
    `Gsai01.certS0`, `100`. -/
def s0 : Int := 200

/-- `recover` is a left inverse of the step, at every disturbance. -/
theorem recover_step (x u d : Int) : recover x u (x + u - d) = d := by
  show x + u - (x + u - d) = d
  omega

theorem explain_sound (w : WorldParams) : ExplainSound (spec w) (explainB w) :=
  explainOfRecover_sound (spec w) _ recover (fun d h => (of_decide_eq_true h : d ≤ w.dWorst))

theorem explain_complete (w : WorldParams) : ExplainComplete (spec w) (explainB w) :=
  explainOfRecover_complete (spec w) _ recover (fun d (h : d ≤ w.dWorst) => decide_eq_true h)
    (fun x u d _ => recover_step x u d)

/-- At `200`, the fallback `5` is certified and `199` is safe, but only `d = 6` takes `200` to
    `199` under `5`, and `6` is outside the envelope. -/
theorem early_warning : EarlyWarning (spec standardWorld) := by
  refine ⟨200, 5, 199, (by decide : Safe standardWorld 200),
    (by decide : certificateValid standardWorld 200 5 = true),
    (by decide : Safe standardWorld 199), fun he => ?_⟩
  obtain ⟨d, hd, heq⟩ := he
  have hd' : d ≤ 5 := hd
  have heq' : 200 + 5 - d = 199 := heq
  omega

/-! ## Logs -/

/-- A 10-row log from `200` with fallback `5`. Each row is produced by a disturbance in
    `[0, 5]`: `3, 2, 5, 2, 0, 3, 4, 1, 0, 5`. The third proposal, `30`, is outside the actuator
    box, so the gate falls back. -/
def explainedLog : LogCertificate Int Int where
  s0 := 200
  rows := [(10, 5, 207), (-20, 5, 185), (30, 5, 185), (0, 5, 183), (-15, 5, 168),
    (20, 5, 185), (-10, 5, 171), (5, 5, 175), (-5, 5, 170), (15, 5, 180)]
  passed := [true, true, false, true, true, true, true, true, true, true]
  executed := [10, -20, 5, 0, -15, 20, -10, 5, -5, 15]

theorem explainedLog_checks :
    explainedLog.checkAtB (spec standardWorld) (explainB standardWorld) safeB s0 = true := by
  decide

/-- The explained log also checks with the case's Python envelope `0 ≤ d ≤ dWorst`, a stricter
    decider than the `Spec`'s one-sided one. This file states no soundness theorem for it; it is
    `explainOfRecover_sound` with `0 ≤ d ∧ d ≤ dWorst → ValidDist d`. -/
theorem explainedLog_checks_two_sided :
    explainedLog.checkAtB (spec standardWorld)
      (explainOfRecover (spec standardWorld)
        (fun d => decide (0 ≤ d ∧ d ≤ standardWorld.dWorst)) recover)
      safeB s0 = true := by
  decide

/-- A log from `200` whose third row needs `d = 6`; the others need `3, 2, 1, 3`. -/
def earlyLog : List (Int × Int × Int) :=
  [(10, 5, 207), (-20, 5, 185), (0, 5, 179), (5, 5, 183), (-10, 5, 170)]

theorem earlyLog_states_safe : (logStates s0 earlyLog).all safeB = true := by
  decide

theorem earlyLog_fires :
    explainedLogB (spec standardWorld) (explainB standardWorld) s0 earlyLog = false := by
  decide

/-- The log's first two rows are explained. -/
theorem earlyLog_prefix_explained :
    explainedLogB (spec standardWorld) (explainB standardWorld) s0 (earlyLog.take 2) = true := by
  decide

/-- At the third row, from `185`, the fallback `5` and the proposal `0` are certified, so the
    gate executes `0`, and `185 → 179` under `0` is not explained (it needs `d = 6`). -/
theorem earlyLog_row3_unexplained :
    certificateValid standardWorld 185 5 = true ∧ certificateValid standardWorld 185 0 = true ∧
      explainB standardWorld 185 0 179 = false := by
  decide

/-- `earlyLog_fires` as a `Prop`: the log is not explained. -/
theorem earlyLog_not_explained : ¬ ExplainedLog (spec standardWorld) s0 earlyLog :=
  not_explainedLog_of_explainedLogB_eq_false _ _ (explain_complete standardWorld) s0 earlyLog
    earlyLog_fires

/-! ## Edge cases -/

/-- `d = 5 = dWorst` is explained. -/
theorem boundary_explained : explainB standardWorld 200 5 200 = true := by
  decide

/-- `d = 6 = dWorst + 1` is not. -/
theorem boundary_unexplained : explainB standardWorld 200 5 199 = false := by
  decide

/-- The envelope is one-sided: `d = -795` is valid, so a jump from `200` to `1000` is
    explained. -/
theorem one_sided_accepts : explainB standardWorld 200 5 1000 = true := by
  decide

theorem empty_log_checks :
    (⟨s0, [], [], []⟩ : LogCertificate Int Int).checkAtB (spec standardWorld)
      (explainB standardWorld) safeB s0 = true := by
  decide

/-- The transition is explained (`d = 5`), but the fallback `30` is outside the actuator box,
    so it is not certified and the log check fails. -/
theorem gateFaultLog_fires :
    explainedLogB (spec standardWorld) (explainB standardWorld) s0 [(5, 30, 200)] = false := by
  decide

/-- The explained log, with its rows, gate column and executed column reversed, fails the
    check from the same pinned `s0`. -/
theorem reversedLog_rejected :
    (⟨s0, explainedLog.rows.reverse, explainedLog.passed.reverse,
      explainedLog.executed.reverse⟩ : LogCertificate Int Int).checkAtB (spec standardWorld)
      (explainB standardWorld) safeB s0 = false := by
  decide

/-- The explained log with the third gate flag flipped to `true`, though the gate rejected
    `30`, fails the check. -/
theorem flippedGateLog_rejected :
    (⟨s0, explainedLog.rows, [true, true, true, true, true, true, true, true, true, true],
      explainedLog.executed⟩ : LogCertificate Int Int).checkAtB (spec standardWorld)
      (explainB standardWorld) safeB s0 = false := by
  decide

/-- The explained log with the third executed action changed to the rejected proposal `30`
    fails the check. -/
theorem wrongExecLog_rejected :
    (⟨s0, explainedLog.rows, explainedLog.passed, [10, -20, 30, 0, -15, 20, -10, 5, -5, 15]⟩ :
      LogCertificate Int Int).checkAtB (spec standardWorld) (explainB standardWorld) safeB s0 =
      false := by
  decide

end FormalInstances.Gsai01Monitor
