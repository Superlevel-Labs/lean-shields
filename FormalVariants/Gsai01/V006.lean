import FormalCore.Shield
import FormalSafeguardedAI.SimplexShield
import FormalInstances.Gsai01

/-!
FormalVariants.Gsai01.V006: a Tier P variant of the gsai-01 shield.

Slack-credited certificate, decided by a three-way table lookup: the three boolean
sub-checks (upper actuator bound, lower actuator bound, slack-credited drift
`115 ≤ x + 3·u`) are evaluated first and the verdict is read off a `match` table that
accepts only the all-true row. Far from the boundary the drift check relaxes gradually
(one unit of drift per three units of barrier slack); at the boundary it demands `u ≥ 5`.
-/

namespace FormalVariants.Gsai01.V006

open FormalCore.Shield
open FormalSafeguardedAI.SimplexShield (standardWorld)

/-- Table-lookup certificate: evaluate the three sub-checks, accept only the all-true row. -/
def cert (x u : Int) : Bool :=
  match decide (u ≤ 20), decide (-20 ≤ u), decide (115 ≤ x + 3 * u) with
  | true, true, true => true
  | _, _, _ => false

def fallback : Int → Int := fun _ => 5

def spec : Spec Int Int Int := { FormalInstances.Gsai01.spec standardWorld with cert := cert }

theorem cert_iff (x u : Int) :
    cert x u = true ↔ (-20 ≤ u ∧ u ≤ 20) ∧ 115 ≤ x + 3 * u := by
  unfold cert
  by_cases h1 : u ≤ 20 <;> by_cases h2 : -20 ≤ u <;> by_cases h3 : 115 ≤ x + 3 * u <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
    first
      | exact ⟨fun _ => ⟨⟨h2, h1⟩, h3⟩, fun _ => rfl⟩
      | exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h.1.2 h1⟩
      | exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h.1.1 h2⟩
      | exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h.2 h3⟩

theorem sound : CertSound spec := by
  intro x u hc
  have h := (cert_iff x u).mp hc
  refine ⟨?_, fun hx d hd => ?_⟩
  · show FormalSafeguardedAI.SimplexShield.AdmissibleAction standardWorld u = true
    have hA : standardWorld.uMin ≤ u ∧ u ≤ standardWorld.uMax := by
      show (-20 : Int) ≤ u ∧ u ≤ 20
      exact h.1
    unfold FormalSafeguardedAI.SimplexShield.AdmissibleAction
    exact decide_eq_true hA
  · have hx' : (0 : Int) ≤ x - 100 := hx
    have hd' : d ≤ 5 := hd
    have h2 := h.2
    show (0 : Int) ≤ x + u - d - 100
    omega

theorem viable : Viable spec fallback := by
  intro x hx
  have hx' : (0 : Int) ≤ x - 100 := hx
  show cert x 5 = true
  rw [cert_iff]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  omega

theorem permissive : Permissive spec fallback := by
  refine ⟨110, 2, ?_, ?_, 0, ?_, ?_⟩
  · show (0 : Int) ≤ 110 - 100
    omega
  · show cert 110 2 = true
    rw [cert_iff]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    omega
  · show (0 : Int) ≤ 5
    omega
  · show (110 : Int) + 2 - 0 ≠ 110 + 5 - 0
    omega

theorem dist_nonempty : DistNonempty spec :=
  ⟨0, by
    show (0 : Int) ≤ 5
    omega⟩

theorem certified : Certified spec fallback :=
  ⟨sound, viable, permissive, dist_nonempty⟩

end FormalVariants.Gsai01.V006
