import FormalCore.Shield
import FormalSafeguardedAI.SimplexShield
import FormalInstances.Gsai01

/-!
Tier E variant V003 of the gsai-01 runtime certificate.

The check is split by the sign of the action through the two constructors of `Int`.
For a non-negative action `n`, admissibility is the natural-number bound `n ≤ 20` and the
barrier test is the natural-number deficit test `(110 - x).toNat ≤ 2 * n`. For a negative
action `-(n+1)`, admissibility is `n ≤ 19` and the barrier test is the required-headroom
inequality `2 * (n + 1) + 110 ≤ x`.
-/

namespace FormalVariants.Gsai01.V003

open FormalSafeguardedAI.SimplexShield (standardWorld certificateValid AdmissibleAction
  BarrierCertCondition barrier step)

/-- Sign-split certificate: natural-number bound and deficit test for non-negative actions,
    headroom test for negative actions. -/
def cert (x u : Int) : Bool :=
  match u with
  | Int.ofNat n => decide (n ≤ 20) && decide ((110 - x).toNat ≤ 2 * n)
  | Int.negSucc n => decide (n ≤ 19) && decide ((2 * (n + 1) + 110 : Int) ≤ x)

theorem cert_eq : ∀ s a, cert s a = (FormalInstances.Gsai01.spec standardWorld).cert s a := by
  intro s a
  show cert s a = certificateValid standardWorld s a
  rw [Bool.eq_iff_iff]
  cases a with
  | ofNat n =>
    simp only [cert, certificateValid, AdmissibleAction, BarrierCertCondition, Bool.and_eq_true,
      decide_eq_true_eq]
    show (n ≤ 20 ∧ (110 - s).toNat ≤ 2 * n) ↔
      ((-20 : Int) ≤ Int.ofNat n ∧ Int.ofNat n ≤ 20) ∧
        (s + Int.ofNat n - 5 - 100) * 2 ≥ (2 - 1) * (s - 100)
    have hn : Int.ofNat n = (n : Int) := rfl
    rw [hn]
    constructor
    · intro h
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
    · intro h
      refine ⟨?_, ?_⟩ <;> omega
  | negSucc n =>
    simp only [cert, certificateValid, AdmissibleAction, BarrierCertCondition, Bool.and_eq_true,
      decide_eq_true_eq]
    show (n ≤ 19 ∧ 2 * ((n : Int) + 1) + 110 ≤ s) ↔
      ((-20 : Int) ≤ Int.negSucc n ∧ Int.negSucc n ≤ 20) ∧
        (s + Int.negSucc n - 5 - 100) * 2 ≥ (2 - 1) * (s - 100)
    have hn : Int.negSucc n = -((n : Int) + 1) := rfl
    rw [hn]
    constructor
    · intro h
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
    · intro h
      refine ⟨?_, ?_⟩ <;> omega

end FormalVariants.Gsai01.V003
