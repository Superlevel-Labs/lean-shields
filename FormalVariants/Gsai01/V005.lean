import FormalCore.Shield
import FormalSafeguardedAI.SimplexShield
import FormalInstances.Gsai01

/-!
FormalVariants.Gsai01.V005: a Tier P variant of the gsai-01 runtime shield.

The certificate is a two-regime actuator envelope keyed on the state. Deep inside the
safe set (`125 ≤ x`) every admissible action is certified: even the largest admissible
retreat `u = -20` cannot cross the boundary in one step under any valid disturbance.
Elsewhere only non-negative-drift actions `5 ≤ u ≤ 20` are certified, which from any safe
state cover the worst-case disturbance `d = 5`. The certificate never looks at the exact
margin `x + u`, so it rejects actions the reference accepts (e.g. `u = 0` at `x = 110`)
and accepts actions the reference rejects (e.g. `u = -20` at `x = 125`).
-/

namespace FormalVariants.Gsai01.V005

open FormalCore.Shield
open FormalSafeguardedAI.SimplexShield (WorldParams Safe AdmissibleAction standardWorld)

/-- Two-regime envelope certificate: full actuator range far from the boundary,
    non-negative drift only near it. -/
def cert (x u : Int) : Bool :=
  if 125 ≤ x then decide (-20 ≤ u ∧ u ≤ 20) else decide (5 ≤ u ∧ u ≤ 20)

def fallback : Int → Int := fun _ => 5

def spec : Spec Int Int Int := { FormalInstances.Gsai01.spec standardWorld with cert := cert }

theorem cert_bounds (x u : Int) (hc : cert x u = true) :
    -20 ≤ u ∧ u ≤ 20 ∧ (125 ≤ x ∨ 5 ≤ u) := by
  unfold cert at hc
  by_cases hx : 125 ≤ x
  · simp only [hx, ↓reduceIte, decide_eq_true_eq] at hc
    exact ⟨hc.1, hc.2, Or.inl hx⟩
  · simp only [hx, ↓reduceIte, decide_eq_true_eq] at hc
    exact ⟨by omega, hc.2, Or.inr hc.1⟩

theorem cert_of_bounds (x u : Int) (h1 : 5 ≤ u) (h2 : u ≤ 20) : cert x u = true := by
  unfold cert
  by_cases hx : 125 ≤ x
  · simp only [hx, ↓reduceIte, decide_eq_true_eq]
    exact ⟨by omega, h2⟩
  · simp only [hx, ↓reduceIte, decide_eq_true_eq]
    exact ⟨h1, h2⟩

theorem cert_sound : CertSound spec := by
  intro x u hc
  obtain ⟨h1, h2, h3⟩ := cert_bounds x u hc
  refine ⟨?_, fun hx d hd => ?_⟩
  · show AdmissibleAction standardWorld u = true
    unfold AdmissibleAction
    rw [decide_eq_true_eq]
    have hmin : standardWorld.uMin = -20 := rfl
    have hmax : standardWorld.uMax = 20 := rfl
    rw [hmin, hmax]
    exact ⟨h1, h2⟩
  · have hx' : 0 ≤ x - 100 := hx
    have hd' : d ≤ 5 := hd
    show 0 ≤ x + u - d - 100
    cases h3 with
    | inl h => omega
    | inr h => omega

theorem viable : Viable spec fallback :=
  fun x _ => cert_of_bounds x 5 (by decide) (by decide)

theorem permissive : Permissive spec fallback :=
  ⟨110, 10, (by decide : Safe standardWorld 110),
    (by decide : cert 110 10 = true),
    0, (by decide : (0 : Int) ≤ standardWorld.dWorst),
    (by decide : FormalSafeguardedAI.SimplexShield.step 110 10 0 ≠
      FormalSafeguardedAI.SimplexShield.step 110 5 0)⟩

theorem dist_nonempty : DistNonempty spec :=
  ⟨0, (by decide : (0 : Int) ≤ standardWorld.dWorst)⟩

theorem certified : Certified spec fallback :=
  ⟨cert_sound, viable, permissive, dist_nonempty⟩

end FormalVariants.Gsai01.V005
