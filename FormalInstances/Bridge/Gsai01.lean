import FormalCore.Bridge
import FormalInstances.Gsai01

/-!
gsai-01 on a reading: a `MonotoneBarriers` discharge for `FormalInstances.Gsai01.spec`.

The state is one integer `x`, and the safe set is one barrier, `x - bMin`, which rises with `x`.
So a reading is pessimistic when it is at most the true `x`, and the bridge must floor `x`
(`roles`: `x` is `lowerSafe`). The discharge is `mono`; its `Pess` is built from `roles`.

**The side condition.** The certificate is
`(x + u - dWorst - bMin) · alphaDen ≥ (alphaDen - alphaNum) · (x - bMin)`. Its two sides differ by
`alphaNum · x` plus terms without `x`, so it rises with `x` only when `0 ≤ alphaNum`, and `mono`
assumes that. `spec_sound` does not, and it is needed: `negWorld` has `alphaNum = -1` and a sound
`Spec`, yet its certificate passes at `x = 0` and fails at `x = 1`, so no discharge for it can have
the floored reading `0` pessimistic for `1` (`negWorld_floor_not_pessimistic`). The condition holds
* at the pinned `standardWorld` (`monoStandard`);
* whenever some fallback is viable and `0 < alphaDen` (`mono_of_viable`, from the case's
  `viable_forces_alpha_nonneg`), so for every `Certified` gsai-01 spec with `0 < alphaDen`,
  which `spec_sound` assumes.

**The opposite rounding.** Rounding `x` up is unsound for every discharge. At `standardWorld`, a
reading 110 of the boundary state 100 certifies the action 0, and the worst disturbance 5 then
takes the true state to 95, outside the safe set (`ceil_x_not_pessimistic`).

**The run.** `observed_trajectory_safe`: the Simplex gate deciding on readings of `x` that are at
most `x`, at `standardWorld` with the constant fallback 5, keeps every true state safe up to the
horizon. It assumes nothing about the readings' own safety; the fallback hypothesis comes from
`standard_viable`.

**Not covered.** A bridge may also round the parameters `b_min` and `d_worst`.
`MonotoneBarriers` orders states only, so this discharge says nothing about those roundings.
-/

namespace FormalInstances.Bridge.Gsai01

open FormalCore.Shield
open FormalInstances.Gsai01 (spec spec_sound standard_viable)
open FormalSafeguardedAI.SimplexShield (WorldParams Safe barrier AdmissibleAction
  BarrierCertCondition certificateValid standardWorld viable_forces_alpha_nonneg)

/-- gsai-01's role table: the reading of `x` is at most the true `x`. `mono`'s `Pess` is this
    table's order, so this is the order the discharge proves. -/
def roles : List (RoleField Int) := [⟨"x", .lowerSafe, id⟩]

/-- With `0 ≤ alphaNum`, the certificate rises with `x`: an action certified at a reading `r` at
    most `x` is certified at `x`. -/
theorem cert_mono (w : WorldParams) (hNum : 0 ≤ w.alphaNum) (r x u : Int) (hrx : r ≤ x)
    (h : certificateValid w r u = true) : certificateValid w x u = true := by
  simp only [certificateValid, AdmissibleAction, BarrierCertCondition, barrier,
    FormalSafeguardedAI.SimplexShield.step, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  refine ⟨h.1, decide_eq_true ?_⟩
  have hN : 0 ≤ w.alphaNum * (x - r) := Int.mul_nonneg hNum (by omega)
  have e1 : (x + u - w.dWorst - w.bMin) * w.alphaDen =
      (r + u - w.dWorst - w.bMin) * w.alphaDen + (x - r) * w.alphaDen := by
    rw [← Int.add_mul]; congr 1; omega
  have e2 : (w.alphaDen - w.alphaNum) * (x - w.bMin) =
      (w.alphaDen - w.alphaNum) * (r - w.bMin) + (w.alphaDen - w.alphaNum) * (x - r) := by
    rw [← Int.mul_add]; congr 1; omega
  have e3 : (x - r) * w.alphaDen = (w.alphaDen - w.alphaNum) * (x - r) + w.alphaNum * (x - r) := by
    rw [Int.mul_comm (x - r) w.alphaDen, ← Int.add_mul]; congr 1; omega
  have h2 := of_decide_eq_true h.2
  clear h
  -- The products are opaque to `omega`; name them so the goal is linear in the names.
  generalize (x + u - w.dWorst - w.bMin) * w.alphaDen = P1 at *
  generalize (r + u - w.dWorst - w.bMin) * w.alphaDen = Q1 at *
  generalize (w.alphaDen - w.alphaNum) * (x - w.bMin) = P2 at *
  generalize (w.alphaDen - w.alphaNum) * (r - w.bMin) = Q2 at *
  generalize (x - r) * w.alphaDen = Z at *
  generalize (w.alphaDen - w.alphaNum) * (x - r) = Y at *
  generalize w.alphaNum * (x - r) = N at *
  omega

/-- gsai-01's barrier is monotone along the floor order of `roles`, given `0 ≤ alphaNum`. One
    barrier, so `ι = Unit`. -/
def mono (w : WorldParams) (hNum : 0 ≤ w.alphaNum) : MonotoneBarriers (spec w) Unit where
  SafeI := fun _ x => Safe w x
  certI := fun _ x u => certificateValid w x u
  safe_iff := fun _ => ⟨fun h _ => h, fun h => h ()⟩
  cert_iff := fun _ _ => ⟨fun h _ => h, fun h => h ()⟩
  Pess := fun _ => RoleField.PessAll roles
  pess_refl := fun _ => RoleField.pessAll_refl roles
  safe_mono := fun _ r x h hr => by
    have hrx : r ≤ x := h _ (List.Mem.head _)
    show 0 ≤ x - w.bMin
    have : 0 ≤ r - w.bMin := hr
    omega
  cert_mono := fun _ r x u h hc => cert_mono w hNum r x u (h _ (List.Mem.head _)) hc

/-- The table's order, unfolded: the reading of `x` is at most the true `x`. -/
theorem roles_iff (r x : Int) : RoleField.PessAll roles r x ↔ r ≤ x :=
  ⟨fun h => h _ (List.Mem.head _), fun h f hf => by
    cases hf with
    | head => exact h
    | tail _ h' => cases h'⟩

/-- `mono`'s order is the table's, by definition. A tool that prints `roles` prints this order. -/
theorem mono_pess (w : WorldParams) (hNum : 0 ≤ w.alphaNum) (i : Unit) (r x : Int) :
    (mono w hNum).Pess i r x ↔ RoleField.PessAll roles r x := Iff.rfl

/-- The side condition from viability. With `0 < alphaDen`, a fallback certified at every safe
    state forces `0 ≤ alphaNum`, so every `Certified` gsai-01 spec with `0 < alphaDen` (as
    `spec_sound` assumes) has this discharge. -/
def mono_of_viable (w : WorldParams) (hPos : 0 < w.alphaDen) (uFb : Int → Int)
    (hViable : ∀ x, Safe w x → certificateValid w x (uFb x) = true) :
    MonotoneBarriers (spec w) Unit :=
  mono w (viable_forces_alpha_nonneg w uFb hPos hViable)

/-- The pinned parameters meet the side condition (`alphaNum = 1`). -/
theorem standard_alphaNum_nonneg : 0 ≤ standardWorld.alphaNum := by decide

/-- The discharge at the pinned parameters. -/
def monoStandard : MonotoneBarriers (spec standardWorld) Unit :=
  mono standardWorld standard_alphaNum_nonneg

/-- Rounding `x` up instead: the true state 100 is on the boundary, the reading 110 certifies the
    action 0, and the worst disturbance 5 takes the true state to 95. -/
theorem ceil_x_unsafe_step :
    Safe standardWorld 100 ∧ certificateValid standardWorld 110 0 = true ∧
      (5 : Int) ≤ standardWorld.dWorst ∧
      ¬ Safe standardWorld (FormalSafeguardedAI.SimplexShield.step 100 0 5) := by
  decide

/-- No discharge at `standardWorld`, whatever its barriers and orders, has the reading 110
    pessimistic for the true state 100. So rounding `x` up is unsound. -/
theorem ceil_x_not_pessimistic {ι : Type} (M : MonotoneBarriers (spec standardWorld) ι) :
    ¬ ∀ i, M.Pess i 110 100 :=
  M.not_pess_of_unsafe_step (spec_sound standardWorld (by decide) (by decide)) 110 100 0 5
    ceil_x_unsafe_step.1 ceil_x_unsafe_step.2.1 ceil_x_unsafe_step.2.2.1 ceil_x_unsafe_step.2.2.2

/-- Parameters that `spec_sound` accepts (`alphaNum ≤ alphaDen`, `0 < alphaDen`) but that break
    the side condition: `alphaNum = -1`. -/
def negWorld : WorldParams :=
  { bMin := 0, uMin := -10, uMax := 10, dWorst := 0, alphaNum := -1, alphaDen := 1 }

/-- `negWorld`'s `Spec` is sound. -/
theorem negWorld_sound : CertSound (spec negWorld) := spec_sound negWorld (by decide) (by decide)

/-- At `negWorld` the certificate passes the action 0 at `x = 0` and fails it at `x = 1`, so it
    falls as `x` rises. -/
theorem negWorld_cert_not_monotone :
    certificateValid negWorld 0 0 = true ∧ certificateValid negWorld 1 0 = false := by
  decide

/-- At `negWorld`, no discharge has the floored reading 0 pessimistic for the true state 1. So the
    side condition `0 ≤ alphaNum` cannot be dropped from `mono`. -/
theorem negWorld_floor_not_pessimistic {ι : Type} (M : MonotoneBarriers (spec negWorld) ι) :
    ¬ ∀ i, M.Pess i 0 1 :=
  M.not_pess_of_cert 0 1 0 negWorld_cert_not_monotone.1 negWorld_cert_not_monotone.2

/-- The run theorem. The Simplex gate decides on the reading `obs t x`, at `standardWorld` with the
    constant fallback 5. Before the horizon `T`, each reading is at most the true state the run
    visits, and each disturbance is at most `dWorst`. Then every true state up to `T` is safe. -/
theorem observed_trajectory_safe (obs : Nat → Int → Int) (uProp : Nat → Int) (d : Nat → Int)
    (x0 : Int) (hSafe0 : Safe standardWorld x0) (T : Nat)
    (hObs : ∀ t, t < T →
      obs t (observedTrajectory (spec standardWorld) obs uProp (fun _ => 5) d x0 t) ≤
        observedTrajectory (spec standardWorld) obs uProp (fun _ => 5) d x0 t)
    (hDist : ∀ t, t < T → d t ≤ standardWorld.dWorst) :
    ∀ t, t ≤ T →
      Safe standardWorld (observedTrajectory (spec standardWorld) obs uProp (fun _ => 5) d x0 t) :=
  fun t ht => (observedTrajectory_safe_of_viable (spec standardWorld)
    (spec_sound standardWorld (by decide) (by decide)) monoStandard obs uProp (fun _ => 5)
    standard_viable d x0 hSafe0 T (fun t ht _ => (roles_iff _ _).2 (hObs t ht))
    (fun _ _ => rfl) hDist t ht).1

end FormalInstances.Bridge.Gsai01
