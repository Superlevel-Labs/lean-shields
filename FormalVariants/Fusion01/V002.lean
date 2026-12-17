import FormalFusion.ToraxCbfShield
import FormalInstances.Fusion01

/-!
FormalVariants.Fusion01.V002: a per-channel interval decomposition of the fusion-01
certificate at `defaultTokamak`.

Instead of checking the actuator box and then the four barriers at the worst-case next
state, each actuator channel is given an admissible interval: a fixed floor and a ceiling
that is the minimum of the box limit and the barrier-derived limit. The fuel channel's
ceiling comes from the Greenwald barrier, the heat channel's from the Troyon barrier, and
the current channel's from the `q0` and `q95` barriers. The certificate accepts exactly
when every channel lies in its interval.
-/

namespace FormalVariants.Fusion01.V002

open FormalFusion.ToraxCbfShield (ToraxState ToraxActuator defaultTokamak jointCertValid
  AdmissibleActuator WorstCaseSafeNext bGreenwald bBeta bQ0 bQ95)

/-- Interval membership test `lo ≤ x ≤ hi`. -/
def inRange (lo hi x : Int) : Bool :=
  decide (lo ≤ x) && decide (x ≤ hi)

/-- Fuel ceiling: the box limit, tightened by the Greenwald barrier at the worst-case
    next state. -/
def fuelCeiling (s : ToraxState) (u : ToraxActuator) : Int :=
  min 15 (s.ip + u.dIp - s.ne - 5)

/-- Heat ceiling: the box limit, tightened by the Troyon beta barrier at the worst-case
    next state. -/
def heatCeiling (s : ToraxState) (u : ToraxActuator) : Int :=
  min 20 (2 * (s.ip + u.dIp) - s.wTh - 14)

/-- Current ceiling: the box limit, tightened by the `q0` and `q95` barriers at the
    worst-case next state. -/
def ipCeiling (s : ToraxState) : Int :=
  min 10 (min (s.q0 - 102) (100 - s.ip))

/-- Accept exactly when each actuator channel lies in its admissible interval. -/
def cert (s : ToraxState) (u : ToraxActuator) : Bool :=
  inRange (-15) (fuelCeiling s u) u.dFuel &&
  inRange (-20) (heatCeiling s u) u.dHeat &&
  inRange (-10) (ipCeiling s) u.dIp

theorem bool_eq_of_iff (a b : Bool) (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd (h.mpr rfl) Bool.false_ne_true
  · exact absurd (h.mp rfl) Bool.false_ne_true
  · rfl

theorem cert_true_iff (s : ToraxState) (u : ToraxActuator) :
    cert s u = true ↔ jointCertValid defaultTokamak s u = true := by
  unfold cert inRange jointCertValid AdmissibleActuator WorstCaseSafeNext
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  simp only [fuelCeiling, heatCeiling, ipCeiling, bGreenwald, bBeta, bQ0, bQ95,
    FormalFusion.ToraxCbfShield.step, FormalFusion.ToraxCbfShield.worstDisturbance,
    defaultTokamak]
  constructor
  · intro hc
    repeat' apply And.intro
    all_goals omega
  · intro hc
    repeat' apply And.intro
    all_goals omega

theorem cert_eq : ∀ s a, cert s a = (FormalInstances.Fusion01.spec defaultTokamak).cert s a :=
  fun s a => bool_eq_of_iff _ _ (cert_true_iff s a)

end FormalVariants.Fusion01.V002
