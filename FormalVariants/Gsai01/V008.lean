import FormalCore.Shield
import FormalSafeguardedAI.SimplexShield
import FormalInstances.Gsai01

/-!
V008, Tier P: a quantized, division-rated certificate for the gsai-01 plant.

The proposal must be a multiple of `5`, lie in the actuator range, and respect a drift
budget that grows with the distance from the boundary at rate one unit per four units of
margin, computed with integer division. The worst-case successor is then safe.
-/

namespace FormalVariants.Gsai01.V008

open FormalCore.Shield
open FormalSafeguardedAI.SimplexShield (WorldParams Safe AdmissibleAction standardWorld)

/-- Quantized budget certificate: a multiple of five, within the actuator range, whose
    downward drift is covered by a quarter of the current margin. -/
def cert (x u : Int) : Bool :=
  decide (u % 5 = 0) && decide (-20 ≤ u) && decide (u ≤ 20) && decide (5 ≤ u + (x - 100) / 4)

def fallback : Int → Int := fun _ => 5

def spec : Spec Int Int Int := { FormalInstances.Gsai01.spec standardWorld with cert := cert }

theorem cert_spec (x u : Int) (h : cert x u = true) :
    u % 5 = 0 ∧ -20 ≤ u ∧ u ≤ 20 ∧ 5 ≤ u + (x - 100) / 4 := by
  unfold cert at h
  have h1 := (Bool.and_eq_true _ _).mp h
  have h2 := (Bool.and_eq_true _ _).mp h1.1
  have h3 := (Bool.and_eq_true _ _).mp h2.1
  exact ⟨of_decide_eq_true h3.1, of_decide_eq_true h3.2, of_decide_eq_true h2.2,
    of_decide_eq_true h1.2⟩

theorem sound : CertSound spec := by
  intro x u hc
  obtain ⟨_, h1, h2, h3⟩ := cert_spec x u hc
  refine ⟨?_, fun hx d hd => ?_⟩
  · show AdmissibleAction standardWorld u = true
    unfold AdmissibleAction
    exact decide_eq_true ⟨h1, h2⟩
  · have hx' : 0 ≤ x - 100 := hx
    have hd' : d ≤ 5 := hd
    show 0 ≤ x + u - d - 100
    omega

theorem viable : Viable spec fallback := by
  intro x hx
  have hx' : 0 ≤ x - 100 := hx
  show cert x 5 = true
  unfold cert
  exact (Bool.and_eq_true _ _).mpr
    ⟨(Bool.and_eq_true _ _).mpr
      ⟨(Bool.and_eq_true _ _).mpr
        ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩,
        decide_eq_true (by omega)⟩,
      decide_eq_true (by omega)⟩

theorem permissive : Permissive spec fallback :=
  ⟨120, 0, (by decide : Safe standardWorld 120),
    (by decide : cert 120 0 = true),
    0, (by decide : (0 : Int) ≤ standardWorld.dWorst),
    (by decide : FormalSafeguardedAI.SimplexShield.step 120 0 0 ≠
      FormalSafeguardedAI.SimplexShield.step 120 5 0)⟩

theorem dist_nonempty : DistNonempty spec :=
  ⟨0, (by decide : (0 : Int) ≤ standardWorld.dWorst)⟩

theorem certified : Certified spec fallback :=
  ⟨sound, viable, permissive, dist_nonempty⟩

end FormalVariants.Gsai01.V008
