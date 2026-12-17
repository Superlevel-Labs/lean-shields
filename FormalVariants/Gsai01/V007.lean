import FormalCore.Shield
import FormalSafeguardedAI.SimplexShield
import FormalInstances.Gsai01

/-!
FormalVariants.Gsai01.V007: a table-driven menu certificate for the gsai-01 shield.

The certificate carries a finite table of rows `(action, threshold)`. A proposal passes
exactly when some row names it and the current state is at or above that row's threshold.
Every row is admissible and its threshold leaves at least `5` of slack for the worst-case
disturbance, so every table hit is sound. The nominal fallback `5` has threshold `100`,
the safe boundary, so it is certified on the whole safe set.
-/

namespace FormalVariants.Gsai01.V007

open FormalCore.Shield
open FormalSafeguardedAI.SimplexShield (Safe AdmissibleAction standardWorld)

/-- Rows `(action, threshold)`: the action is certified at states at or above the threshold. -/
def table : List (Int × Int) := [(5, 100), (0, 110), (10, 100), (-5, 120), (20, 100)]

/-- Menu certificate: some table row names the action and admits the state. -/
def cert (x u : Int) : Bool :=
  table.any (fun p => decide (p.1 = u) && decide (p.2 ≤ x))

def fallback : Int → Int := fun _ => 5

def spec : Spec Int Int Int := { FormalInstances.Gsai01.spec standardWorld with cert := cert }

theorem table_rows : ∀ p ∈ table, -20 ≤ p.1 ∧ p.1 ≤ 20 ∧ 105 ≤ p.2 + p.1 := by
  decide

theorem cert_sound : CertSound spec := by
  intro x u hc
  have hc' : table.any (fun p => decide (p.1 = u) && decide (p.2 ≤ x)) = true := hc
  obtain ⟨p, hp, hpx⟩ := List.any_eq_true.mp hc'
  have hpx' : (decide (p.1 = u) && decide (p.2 ≤ x)) = true := hpx
  have hpx'' := (Bool.and_eq_true _ _).mp hpx'
  have h1 : p.1 = u := of_decide_eq_true hpx''.1
  have h2 : p.2 ≤ x := of_decide_eq_true hpx''.2
  obtain ⟨ha, hb, hm⟩ := table_rows p hp
  refine ⟨?_, fun _ d hd => ?_⟩
  · show AdmissibleAction standardWorld u = true
    unfold AdmissibleAction
    exact decide_eq_true (show (-20 : Int) ≤ u ∧ u ≤ 20 from ⟨by omega, by omega⟩)
  · have hd' : d ≤ 5 := hd
    show (0 : Int) ≤ x + u - d - 100
    omega

theorem fallback_viable : Viable spec fallback := by
  intro x hx
  have hx' : (0 : Int) ≤ x - 100 := hx
  show table.any (fun p => decide (p.1 = 5) && decide (p.2 ≤ x)) = true
  refine List.any_eq_true.mpr ⟨(5, 100), List.Mem.head _, ?_⟩
  show (decide ((5 : Int) = 5) && decide ((100 : Int) ≤ x)) = true
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true rfl, decide_eq_true (by omega)⟩

theorem permissive : Permissive spec fallback :=
  ⟨140, 0, (by decide : Safe standardWorld 140),
    (by decide : cert 140 0 = true),
    0, (by decide : (0 : Int) ≤ standardWorld.dWorst),
    (by decide : FormalSafeguardedAI.SimplexShield.step 140 0 0 ≠
      FormalSafeguardedAI.SimplexShield.step 140 5 0)⟩

theorem dist_nonempty : DistNonempty spec :=
  ⟨0, (by decide : (0 : Int) ≤ standardWorld.dWorst)⟩

theorem certified : Certified spec fallback :=
  ⟨cert_sound, fallback_viable, permissive, dist_nonempty⟩

end FormalVariants.Gsai01.V007
