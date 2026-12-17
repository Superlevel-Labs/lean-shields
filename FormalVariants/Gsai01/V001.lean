import FormalCore.Shield
import FormalSafeguardedAI.SimplexShield
import FormalInstances.Gsai01

/-!
Tier E variant V001 of the gsai-01 runtime check at `standardWorld`.

The reference certificate is `AdmissibleAction && BarrierCertCondition`, where the barrier
condition is `B(x + u - dWorst) * den ≥ (den - num) * B(x)`. At the default parameters
(`bMin = 100`, `uMin = -20`, `uMax = 20`, `dWorst = 5`, `num = 1`, `den = 2`) that
inequality is `(x + u - 105) * 2 ≥ x - 100`, i.e. `x + 2u ≥ 110`. This variant checks the
actuator bounds as two early-exit guards and then the collapsed linear condition.
-/

namespace FormalVariants.Gsai01.V001

open FormalSafeguardedAI.SimplexShield (standardWorld certificateValid AdmissibleAction
  BarrierCertCondition barrier step)

/-- Guard-style check: reject below `uMin`, reject above `uMax`, else test the collapsed
    barrier inequality `x + 2u ≥ 110`. -/
def cert (x u : Int) : Bool :=
  if u < -20 then false
  else if 20 < u then false
  else decide (x + 2 * u ≥ 110)

theorem cert_eq : ∀ s a, cert s a = (FormalInstances.Gsai01.spec standardWorld).cert s a := by
  intro x u
  show cert x u = certificateValid standardWorld x u
  have hmin : standardWorld.uMin = -20 := rfl
  have hmax : standardWorld.uMax = 20 := rfl
  have hd : standardWorld.dWorst = 5 := rfl
  have hb : standardWorld.bMin = 100 := rfl
  have hn : standardWorld.alphaNum = 1 := rfl
  have hden : standardWorld.alphaDen = 2 := rfl
  unfold cert certificateValid AdmissibleAction BarrierCertCondition barrier step
  rw [hmin, hmax, hd, hb, hn, hden]
  by_cases h1 : u < -20
  · simp only [h1, ↓reduceIte]
    have hA : decide (-20 ≤ u ∧ u ≤ 20) = false :=
      decide_eq_false (fun h => by
        obtain ⟨ha, _⟩ := h
        omega)
    rw [hA, Bool.false_and]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : 20 < u
    · simp only [h2, ↓reduceIte]
      have hA : decide (-20 ≤ u ∧ u ≤ 20) = false :=
        decide_eq_false (fun h => by
          obtain ⟨_, hb'⟩ := h
          omega)
      rw [hA, Bool.false_and]
    · simp only [h2, ↓reduceIte]
      have hA : decide (-20 ≤ u ∧ u ≤ 20) = true :=
        decide_eq_true (by
          refine ⟨?_, ?_⟩
          · omega
          · omega)
      rw [hA, Bool.true_and]
      by_cases h3 : x + 2 * u ≥ 110
      · have h4 : (x + u - 5 - 100) * 2 ≥ (2 - 1) * (x - 100) := by omega
        exact (decide_eq_true h3).trans (decide_eq_true h4).symm
      · have h4 : ¬ ((x + u - 5 - 100) * 2 ≥ (2 - 1) * (x - 100)) := fun hh => by omega
        exact (decide_eq_false h3).trans (decide_eq_false h4).symm

end FormalVariants.Gsai01.V001
