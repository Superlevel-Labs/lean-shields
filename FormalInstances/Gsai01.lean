import FormalCore.Shield
import FormalSafeguardedAI.SimplexShield

/-!
gsai-01 (1-D discrete control-barrier Simplex shield) as an instance of `FormalCore.Shield`.

The certificate is a discrete CBF condition, `B(x + u - dWorst) · den ≥ (den - num) · B(x)`.
It guarantees a safe next state only from a safe current state, which is exactly what
`CertSound` requires. Soundness also needs the case's own side conditions on the CBF rate,
`num ≤ den` and `0 < den`, so `spec_sound` takes them as hypotheses.

`shielded_trajectory_safe` recovers the case's `shield_preserves_safe_set` and
`shield_executes_admissible` from the generic theorem.
-/

namespace FormalInstances.Gsai01

open FormalCore.Shield
open FormalSafeguardedAI.SimplexShield (WorldParams Safe AdmissibleAction certificateValid
  simplexGate shieldedTrajectory standardWorld standardWorld_viable
  certificateValid_preserves_barrier)

/-- The gsai-01 shield as a generic `Spec`. -/
def spec (w : WorldParams) : Spec Int Int Int where
  step := FormalSafeguardedAI.SimplexShield.step
  Safe := Safe w
  Admissible := fun u => AdmissibleAction w u = true
  ValidDist := fun d => d ≤ w.dWorst
  cert := certificateValid w

theorem spec_sound (w : WorldParams) (hHigh : w.alphaNum ≤ w.alphaDen)
    (hPos : 0 < w.alphaDen) : CertSound (spec w) := by
  intro x u hc
  have hc' : certificateValid w x u = true := hc
  refine ⟨?_, fun hx d hd => certificateValid_preserves_barrier w x u d hx hHigh hPos hd hc'⟩
  unfold certificateValid at hc'
  exact ((Bool.and_eq_true _ _).mp hc').1

theorem standard_viable : Viable (spec standardWorld) (fun _ => 5) :=
  fun x hx => standardWorld_viable x hx

/-- At `x = 110`, zero action is certified and, under zero disturbance, ends at a different
    state than the fallback `5`. -/
theorem standard_permissiveAt : PermissiveAt (spec standardWorld) (fun _ => 5) 110 :=
  ⟨(by decide : Safe standardWorld 110), 0,
    (by decide : certificateValid standardWorld 110 0 = true),
    0, (by decide : (0 : Int) ≤ standardWorld.dWorst),
    (by decide : FormalSafeguardedAI.SimplexShield.step 110 0 0 ≠
      FormalSafeguardedAI.SimplexShield.step 110 5 0)⟩

theorem standard_permissive : Permissive (spec standardWorld) (fun _ => 5) := by
  obtain ⟨hs, a, ha⟩ := standard_permissiveAt
  exact ⟨_, a, hs, ha⟩

theorem standard_dist_nonempty : DistNonempty (spec standardWorld) :=
  ⟨0, (by decide : (0 : Int) ≤ standardWorld.dWorst)⟩

theorem certified_standard : Certified (spec standardWorld) (fun _ => 5) :=
  ⟨spec_sound standardWorld (by decide) (by decide), standard_viable, standard_permissive,
    standard_dist_nonempty⟩

/-- The generic closed loop is exactly the case's own closed loop. -/
theorem trajectory_eq (w : WorldParams) (uProp : Nat → Int) (uFallback : Int → Int)
    (d : Nat → Int) (x0 : Int) :
    ∀ t, trajectory (spec w) uProp uFallback d x0 t = shieldedTrajectory w uProp uFallback d x0 t := by
  intro t
  induction t with
  | zero => rfl
  | succ k ih =>
    simp only [trajectory, controlledTrajectory, shieldedTrajectory] at ih ⊢
    rw [ih]
    rfl

/-- `shield_preserves_safe_set` and `shield_executes_admissible`, recovered from the generic
    theorem. -/
theorem shielded_trajectory_safe (w : WorldParams) (uProp : Nat → Int) (uFallback : Int → Int)
    (d : Nat → Int) (x0 : Int) (hSafe0 : Safe w x0)
    (hHigh : w.alphaNum ≤ w.alphaDen) (hPos : 0 < w.alphaDen)
    (hDist : ∀ t, d t ≤ w.dWorst)
    (hViable : ∀ x, Safe w x → certificateValid w x (uFallback x) = true) :
    ∀ t, Safe w (shieldedTrajectory w uProp uFallback d x0 t) ∧
      AdmissibleAction w (simplexGate w (shieldedTrajectory w uProp uFallback d x0 t) (uProp t)
        (uFallback (shieldedTrajectory w uProp uFallback d x0 t))) = true := by
  intro t
  have h := trajectory_safe (spec w) (spec_sound w hHigh hPos) uProp uFallback hViable d hDist
    x0 hSafe0 t
  rw [trajectory_eq] at h
  exact h

/-! ## The committed certificate's pin and deciders (ADR 0006) -/

/-- gsai-01's pinned initial state, the boundary `x0 = 100` its certificate starts from and its
    checker pins. Never read from the certificate. -/
def certS0 : Int := 100

/-- `ValidDist` of `spec standardWorld`, as a `Bool`. -/
def certVd (d : Int) : Bool := decide (d ≤ standardWorld.dWorst)

/-- `Safe standardWorld`, as a `Bool`. -/
def certSafeB (x : Int) : Bool := decide (Safe standardWorld x)

theorem certVd_iff (d : Int) : certVd d = true ↔ (spec standardWorld).ValidDist d :=
  ⟨fun h => (of_decide_eq_true h : d ≤ standardWorld.dWorst),
    fun h => decide_eq_true (show d ≤ standardWorld.dWorst from h)⟩

theorem certSafeB_iff (x : Int) : certSafeB x = true ↔ (spec standardWorld).Safe x :=
  ⟨fun h => (of_decide_eq_true h : Safe standardWorld x),
    fun h => decide_eq_true (show Safe standardWorld x from h)⟩

end FormalInstances.Gsai01
