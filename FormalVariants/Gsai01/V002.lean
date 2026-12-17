import FormalCore.Shield
import FormalSafeguardedAI.SimplexShield
import FormalInstances.Gsai01

/-!
FormalVariants.Gsai01.V002: a Tier E variant of the gsai-01 runtime check.

Admissibility is tested through the absolute value of the action, `|u| ≤ 20`, and the
barrier condition is written as a slack test: the worst-case drop `2 · (5 - u)` must not
exceed the current barrier value `x - 100`.
-/

namespace FormalVariants.Gsai01.V002

open FormalSafeguardedAI.SimplexShield (standardWorld certificateValid)

/-- Absolute-value admissibility and slack-form barrier test. -/
def cert (x u : Int) : Bool :=
  decide (u.natAbs ≤ 20) && decide (2 * (5 - u) ≤ x - 100)

theorem cert_eq : ∀ s a, cert s a = (FormalInstances.Gsai01.spec standardWorld).cert s a := by
  intro x u
  show (decide (u.natAbs ≤ 20) && decide (2 * (5 - u) ≤ x - 100)) =
    (decide ((-20 : Int) ≤ u ∧ u ≤ 20) &&
      decide ((x + u - 5 - 100) * 2 ≥ (2 - 1) * (x - 100)))
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact ⟨by omega, by omega⟩

end FormalVariants.Gsai01.V002
