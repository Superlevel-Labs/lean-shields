import FormalCore.Shield
import FormalSafeguardedAI.SimplexShield
import FormalInstances.Gsai01

/-!
FormalVariants.Gsai01.V004: a Tier P variant of the gsai-01 shield.

The certificate here is a worst-case next-state check: an action is certified when it is
within the actuator bounds and the state reached under the worst-case disturbance
`d = dWorst = 5` is itself safe, `105 ≤ x + u`. This is sound from every state (not only
safe ones), and it is more permissive than the reference's rate-based CBF check near the
boundary: at `x = 110` it accepts `u = -3`, which the reference rejects.
-/

namespace FormalVariants.Gsai01.V004

open FormalCore.Shield
open FormalSafeguardedAI.SimplexShield (standardWorld Safe AdmissibleAction)

/-- Worst-case next-state certificate: admissible, and the worst-case successor is safe. -/
def cert (x u : Int) : Bool :=
  decide (-20 ≤ u) && decide (u ≤ 20) && decide (105 ≤ x + u)

def fallback : Int → Int := fun _ => 5

def spec : Spec Int Int Int := { FormalInstances.Gsai01.spec standardWorld with cert := cert }

theorem cert_eq_true (x u : Int) :
    cert x u = true ↔ (-20 ≤ u ∧ u ≤ 20 ∧ 105 ≤ x + u) := by
  unfold cert
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

theorem cert_sound : CertSound spec := by
  intro x u hc
  have h := (cert_eq_true x u).mp hc
  refine ⟨?_, fun _ d hd => ?_⟩
  · show AdmissibleAction standardWorld u = true
    unfold AdmissibleAction
    exact decide_eq_true ⟨h.1, h.2.1⟩
  · have hd' : d ≤ 5 := hd
    have h3 := h.2.2
    show (0 : Int) ≤ x + u - d - 100
    omega

theorem viable : Viable spec fallback := by
  intro x hx
  have hx' : (0 : Int) ≤ x - 100 := hx
  show cert x 5 = true
  rw [cert_eq_true]
  refine ⟨by omega, by omega, by omega⟩

theorem permissive : Permissive spec fallback :=
  ⟨110, 0, (by decide : Safe standardWorld 110),
    (by decide : cert 110 0 = true),
    0, (by decide : (0 : Int) ≤ standardWorld.dWorst),
    (by decide : FormalSafeguardedAI.SimplexShield.step 110 0 0 ≠
      FormalSafeguardedAI.SimplexShield.step 110 5 0)⟩

theorem dist_nonempty : DistNonempty spec :=
  ⟨0, (by decide : (0 : Int) ≤ standardWorld.dWorst)⟩

theorem certified : Certified spec fallback :=
  ⟨cert_sound, viable, permissive, dist_nonempty⟩

end FormalVariants.Gsai01.V004
