import Std

/-!
# Certificate-Checked Simplex Action Shield (`gsai-01-simplex-shield`)

Formalizes a discrete-time 1-D integer Simplex safety gate for a lower-bound
affine Control Barrier Function (`B(x) = x - bMin`, slope `+1`), bounded
actuator space `[uMin, uMax]`, additive bounded disturbance (`d ≤ dWorst`), and
exact rational-scaled discrete barrier condition evaluated at the worst-case
disturbance endpoint `d = dWorst`.

Here "certificate-checked" (referred to in the case identifier as "proof-carrying")
means the runtime gate `simplexGate` checks the decidable boolean certificate
predicate `certificateValid : WorldParams → Int → Int → Bool`, whose soundness is
established in the Lean 4 kernel by `certificateValid_preserves_barrier`.

Key results:
1. `simplexGate_passes_certified`: Certificate-relative non-interference
   (pass-through)—whenever the untrusted proposal `uProp` satisfies
   `certificateValid`, `simplexGate` executes `uProp` unmodified; otherwise
   `simplexGate_uses_fallback_when_invalid` substitutes `uFallback`.
2. `simplexGate_executes_admissible` and `shield_executes_admissible`: Whenever
   the fallback action carries a valid certificate (using only the
   `AdmissibleAction` conjunct of `certificateValid`), the gated action is
   guaranteed admissible in a single step and at every trajectory step `t : Nat`.
3. `certificateValid_preserves_barrier`: Any action passing `certificateValid`
   under `Safe w x`, `alphaNum ≤ alphaDen`, `0 < alphaDen`, and bounded
   disturbance `d ≤ dWorst` preserves the safe set `0 ≤ barrier w (step x u d)`.
4. `simplex_step_safe`: Single-step safety preservation—if `Safe w x` holds and
   `uFallback` carries a valid certificate at `x`, the gated transition remains
   inside `Safe w`.
5. `shield_preserves_safe_set`, `viable_forces_alpha_nonneg`, and
   `standardWorld_viable`: Multi-step trajectory forward invariance across all
   `t : Nat` under a state-dependent fallback policy satisfying the universal
   viability condition `∀ x, Safe w x → certificateValid w x (uFallback x) = true`,
   proof that universal viability on `Safe w` with bounded actuators and
   `0 < alphaDen` forces `0 ≤ alphaNum`, and a constructive (`Classical.choice`-free)
   proof of constant-fallback viability `uFallback = 5` for `standardWorld`.
6. Positive witnesses (`witness_shield_blocks_unsafe_proposal`,
   `witness_boundary_step_safe`, `witness_trajectory_and_zero_slack`) and both
   single-step and trajectory-level premise-removal countermodels
   (`countermodel_alpha_gt_one`, `oversizedAlphaWorld_viable`,
   `countermodel_trajectory_drop_hAlphaHigh`, `countermodel_unmodeled_disturbance`,
   `countermodel_trajectory_drop_hDist`, `countermodel_unverified_fallback`,
   `no_certified_action_at_boundary`, `missing_viability_witness`,
   `countermodel_drop_hSafe`, `countermodel_trajectory_drop_hSafe0`,
   `countermodel_drop_hAlphaDenPos`, `zeroAlphaDenWorld_viable`,
   `countermodel_trajectory_drop_hAlphaDenPos`, and
   `countermodel_nonmonotone_barrier_endpoint_unsound`).
-/

namespace FormalSafeguardedAI.SimplexShield

structure WorldParams where
  bMin : Int
  uMin : Int
  uMax : Int
  dWorst : Int
  alphaNum : Int
  alphaDen : Int
  deriving DecidableEq, Repr

/-- Lower-bound affine safety barrier `B(x) = x - bMin` (slope `+1`).
    Safe states satisfy `0 ≤ barrier w x`. -/
def barrier (w : WorldParams) (x : Int) : Int :=
  x - w.bMin

def Safe (w : WorldParams) (x : Int) : Prop :=
  0 ≤ barrier w x

instance (w : WorldParams) (x : Int) : Decidable (Safe w x) :=
  inferInstanceAs (Decidable (0 ≤ x - w.bMin))

/-- Discrete-time transition with additive control `u` and subtracted disturbance `d`. -/
def step (x u d : Int) : Int :=
  x + u - d

def AdmissibleAction (w : WorldParams) (u : Int) : Bool :=
  decide (w.uMin ≤ u ∧ u ≤ w.uMax)

/-- Exact rational-scaled discrete CBF certificate condition evaluated at the
    worst-case disturbance endpoint `d = dWorst`:
    `B(x + u - dWorst) * alphaDen ≥ (alphaDen - alphaNum) * B(x)`. -/
def BarrierCertCondition (w : WorldParams) (x u : Int) : Bool :=
  decide ((barrier w (step x u w.dWorst)) * w.alphaDen ≥ (w.alphaDen - w.alphaNum) * (barrier w x))

def certificateValid (w : WorldParams) (x u : Int) : Bool :=
  AdmissibleAction w u && BarrierCertCondition w x u

/-- Certificate-checked Simplex gate: executes `uProp` iff its boolean certificate
    `certificateValid w x uProp` evaluates to `true`; otherwise falls back to `uFallback`. -/
def simplexGate (w : WorldParams) (x uProp uFallback : Int) : Int :=
  if certificateValid w x uProp then uProp else uFallback

/-- Certificate-relative non-interference (pass-through): whenever `uProp`
    satisfies `certificateValid`, `simplexGate` executes `uProp` unmodified. -/
theorem simplexGate_passes_certified (w : WorldParams) (x uProp uFallback : Int)
    (hCert : certificateValid w x uProp = true) :
    simplexGate w x uProp uFallback = uProp := by
  simp [simplexGate, hCert]

theorem simplexGate_uses_fallback_when_invalid (w : WorldParams) (x uProp uFallback : Int)
    (hInvalid : certificateValid w x uProp = false) :
    simplexGate w x uProp uFallback = uFallback := by
  simp [simplexGate, hInvalid]

/-- Whenever the fallback action is certified, the executed gated action is
    guaranteed to satisfy actuator admissibility bounds `[uMin, uMax]`.
    Note: this proof uses only the `AdmissibleAction` conjunct of
    `certificateValid w x uFallback = true`, whereas safety preservation uses
    the `BarrierCertCondition` conjunct. -/
theorem simplexGate_executes_admissible (w : WorldParams) (x uProp uFallback : Int)
    (hFallbackCert : certificateValid w x uFallback = true) :
    AdmissibleAction w (simplexGate w x uProp uFallback) = true := by
  unfold simplexGate
  split
  · rename_i h
    simp only [certificateValid, Bool.and_eq_true] at h
    exact h.1
  · simp only [certificateValid, Bool.and_eq_true] at hFallbackCert
    exact hFallbackCert.1

theorem barrier_monotone_in_disturbance (w : WorldParams) (x u d : Int)
    (hDist : d ≤ w.dWorst) :
    barrier w (step x u w.dWorst) ≤ barrier w (step x u d) := by
  dsimp [barrier, step]
  omega

theorem nonneg_of_mul_nonneg_of_pos_right {a b : Int} (hProd : 0 ≤ a * b) (hb : 0 < b) : 0 ≤ a := by
  by_cases hPos : 0 ≤ a
  · exact hPos
  · have ha : a < 0 := by omega
    have := Int.mul_neg_of_neg_of_pos ha hb
    omega

theorem certificateValid_preserves_barrier (w : WorldParams) (x u d : Int)
    (hSafe : Safe w x)
    (hAlphaHigh : w.alphaNum ≤ w.alphaDen)
    (hAlphaDenPos : 0 < w.alphaDen)
    (hDist : d ≤ w.dWorst)
    (hCert : certificateValid w x u = true) :
    Safe w (step x u d) := by
  unfold Safe at *
  unfold certificateValid AdmissibleAction BarrierCertCondition at hCert
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hCert
  have hB : (barrier w (step x u w.dWorst)) * w.alphaDen ≥
      (w.alphaDen - w.alphaNum) * (barrier w x) := hCert.2
  have hNonNegRhs : 0 ≤ (w.alphaDen - w.alphaNum) * (barrier w x) := by
    have hDiff : 0 ≤ w.alphaDen - w.alphaNum := by omega
    exact Int.mul_nonneg hDiff hSafe
  have hWorstProd : 0 ≤ (barrier w (step x u w.dWorst)) * w.alphaDen := by
    omega
  have hWorstNonNeg : 0 ≤ barrier w (step x u w.dWorst) :=
    nonneg_of_mul_nonneg_of_pos_right hWorstProd hAlphaDenPos
  have hMono := barrier_monotone_in_disturbance w x u d hDist
  omega

theorem simplex_step_safe (w : WorldParams) (x uProp uFallback d : Int)
    (hSafe : Safe w x)
    (hAlphaHigh : w.alphaNum ≤ w.alphaDen)
    (hAlphaDenPos : 0 < w.alphaDen)
    (hDist : d ≤ w.dWorst)
    (hFallbackCert : certificateValid w x uFallback = true) :
    Safe w (step x (simplexGate w x uProp uFallback) d) := by
  by_cases hProp : certificateValid w x uProp = true
  · rw [simplexGate_passes_certified w x uProp uFallback hProp]
    exact certificateValid_preserves_barrier w x uProp d
      hSafe hAlphaHigh hAlphaDenPos hDist hProp
  · have hPropFalse : certificateValid w x uProp = false :=
      Bool.eq_false_iff.mpr hProp
    rw [simplexGate_uses_fallback_when_invalid w x uProp uFallback hPropFalse]
    exact certificateValid_preserves_barrier w x uFallback d
      hSafe hAlphaHigh hAlphaDenPos hDist hFallbackCert

/-- Closed-loop discrete-time trajectory under the Simplex safety gate,
    arbitrary open-loop proposal sequence `uProp`, state-dependent fallback policy
    `uFallback`, and disturbance sequence `d`. -/
def shieldedTrajectory (w : WorldParams) (uProp : Nat → Int) (uFallback : Int → Int)
    (d : Nat → Int) (x0 : Int) : Nat → Int
  | 0 => x0
  | t + 1 =>
    let x := shieldedTrajectory w uProp uFallback d x0 t
    step x (simplexGate w x (uProp t) (uFallback x)) (d t)

/-- Multi-step forward invariance of the safe set `Safe w` across all time steps `t : Nat`
    under state-dependent fallback viability `hViable`. -/
theorem shield_preserves_safe_set (w : WorldParams) (uProp : Nat → Int)
    (uFallback : Int → Int) (d : Nat → Int) (x0 : Int)
    (hSafe0 : Safe w x0)
    (hAlphaHigh : w.alphaNum ≤ w.alphaDen)
    (hAlphaDenPos : 0 < w.alphaDen)
    (hDist : ∀ t, d t ≤ w.dWorst)
    (hViable : ∀ x, Safe w x → certificateValid w x (uFallback x) = true) :
    ∀ t : Nat, Safe w (shieldedTrajectory w uProp uFallback d x0 t) := by
  intro t
  induction t with
  | zero => exact hSafe0
  | succ n ih =>
    exact simplex_step_safe w (shieldedTrajectory w uProp uFallback d x0 n)
      (uProp n) (uFallback (shieldedTrajectory w uProp uFallback d x0 n)) (d n)
      ih hAlphaHigh hAlphaDenPos (hDist n)
      (hViable (shieldedTrajectory w uProp uFallback d x0 n) ih)

/-- Multi-step actuator admissibility across all time steps `t : Nat` along `shieldedTrajectory`. -/
theorem shield_executes_admissible (w : WorldParams) (uProp : Nat → Int)
    (uFallback : Int → Int) (d : Nat → Int) (x0 : Int)
    (hSafe0 : Safe w x0)
    (hAlphaHigh : w.alphaNum ≤ w.alphaDen)
    (hAlphaDenPos : 0 < w.alphaDen)
    (hDist : ∀ t, d t ≤ w.dWorst)
    (hViable : ∀ x, Safe w x → certificateValid w x (uFallback x) = true) :
    ∀ t : Nat, AdmissibleAction w
      (simplexGate w (shieldedTrajectory w uProp uFallback d x0 t) (uProp t)
        (uFallback (shieldedTrajectory w uProp uFallback d x0 t))) = true := by
  intro t
  exact simplexGate_executes_admissible w _ _ _
    (hViable _ (shield_preserves_safe_set w uProp uFallback d x0 hSafe0 hAlphaHigh hAlphaDenPos hDist hViable t))

/-- Universal fallback viability over the unbounded safe set `Safe w` with bounded actuator `uMax`
    and `0 < w.alphaDen` forces `0 ≤ w.alphaNum`. Consequently, the hypotheses of
    `shield_preserves_safe_set` are jointly satisfiable only when `0 ≤ w.alphaNum ≤ w.alphaDen`. -/
theorem viable_forces_alpha_nonneg (w : WorldParams) (uFallback : Int → Int)
    (hAlphaDenPos : 0 < w.alphaDen)
    (hViable : ∀ x, Safe w x → certificateValid w x (uFallback x) = true) :
    0 ≤ w.alphaNum := by
  refine Int.not_lt.mp (fun hn => ?_)
  obtain ⟨B, hB1, hBK⟩ : ∃ B : Int, 1 ≤ B ∧ (w.uMax - w.dWorst) * w.alphaDen < B :=
    ⟨max ((w.uMax - w.dWorst) * w.alphaDen) 0 + 1, by omega, by omega⟩
  have h := hViable (w.bMin + B) (by unfold Safe barrier; omega)
  unfold certificateValid AdmissibleAction BarrierCertCondition at h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨⟨_, hu⟩, hc⟩ := h
  simp only [barrier, step] at hc
  have e1 : w.bMin + B + uFallback (w.bMin + B) - w.dWorst - w.bMin =
      B + (uFallback (w.bMin + B) - w.dWorst) := by omega
  have e2 : w.bMin + B - w.bMin = B := by omega
  rw [e1, e2] at hc
  have r1 : (B + (uFallback (w.bMin + B) - w.dWorst)) * w.alphaDen =
      B * w.alphaDen + (uFallback (w.bMin + B) - w.dWorst) * w.alphaDen := Int.add_mul _ _ _
  have r2 : (w.alphaDen - w.alphaNum) * B = w.alphaDen * B - w.alphaNum * B := Int.sub_mul _ _ _
  have ha : (uFallback (w.bMin + B) - w.dWorst) * w.alphaDen ≤ (w.uMax - w.dWorst) * w.alphaDen :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hb : w.alphaNum * B ≤ (-1) * B := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hc' := Int.mul_comm B w.alphaDen
  omega

/-!
## Concrete Satisfiability Witnesses, Viability & Premise-Removal Countermodels
-/

def standardWorld : WorldParams :=
  { bMin := 100
    uMin := -20
    uMax := 20
    dWorst := 5
    alphaNum := 1
    alphaDen := 2 }

/-- Constant fallback `uFallback = 5` is viable at every safe state in `standardWorld`
    (proved constructively without `Classical.choice`). -/
theorem standardWorld_viable :
    ∀ x : Int, Safe standardWorld x → certificateValid standardWorld x 5 = true := by
  intro x hx
  unfold Safe barrier at hx
  unfold certificateValid AdmissibleAction BarrierCertCondition
  have h1 : standardWorld.uMin ≤ (5 : Int) ∧ (5 : Int) ≤ standardWorld.uMax := by decide
  have h2 : barrier standardWorld (step x 5 standardWorld.dWorst) * standardWorld.alphaDen ≥
      (standardWorld.alphaDen - standardWorld.alphaNum) * barrier standardWorld x := by
    show (x + 5 - 5 - 100) * 2 ≥ (2 - 1) * (x - 100)
    have : x - 100 ≥ 0 := hx
    omega
  simp only [decide_eq_true h1, decide_eq_true h2, Bool.and_self]

/-- Interior single-step satisfiability witness: x = 110 (B = 10 ≥ 0), adversarial uProp = -20
    (rejected), safe fallback uFallback = 0 (accepted), resulting in B(x') = 5 ≥ 0, with all
    single-step theorem premises stated jointly. -/
theorem witness_shield_blocks_unsafe_proposal :
    Safe standardWorld 110 ∧
    standardWorld.alphaNum ≤ standardWorld.alphaDen ∧
    0 < standardWorld.alphaDen ∧
    (5 : Int) ≤ standardWorld.dWorst ∧
    certificateValid standardWorld 110 (-20) = false ∧
    certificateValid standardWorld 110 0 = true ∧
    simplexGate standardWorld 110 (-20) 0 = 0 ∧
    Safe standardWorld (step 110 (simplexGate standardWorld 110 (-20) 0) 5) := by
  decide

/-- Boundary and pass-through satisfiability witness at x = 100 (`B(x) = 0`), where fallback
    `uFallback = 5` matches `dWorst = 5` with exact zero barrier slack and preserves safety,
    and at interior state x = 115 (`B(x) = 15`), where certified proposal `uProp = 4 ≠ uFallback = 5`
    passes through `simplexGate` unmodified. -/
theorem witness_boundary_step_safe :
    Safe standardWorld 100 ∧
    barrier standardWorld 100 = 0 ∧
    standardWorld.alphaNum ≤ standardWorld.alphaDen ∧
    0 < standardWorld.alphaDen ∧
    (5 : Int) ≤ standardWorld.dWorst ∧
    certificateValid standardWorld 100 (-20) = false ∧
    certificateValid standardWorld 100 5 = true ∧
    barrier standardWorld (step 100 5 standardWorld.dWorst) * standardWorld.alphaDen =
      (standardWorld.alphaDen - standardWorld.alphaNum) * barrier standardWorld 100 ∧
    simplexGate standardWorld 100 (-20) 5 = 5 ∧
    Safe standardWorld (step 100 (simplexGate standardWorld 100 (-20) 5) 5) ∧
    certificateValid standardWorld 115 4 = true ∧
    simplexGate standardWorld 115 4 5 = 4 := by
  decide

/-- Joint multi-step trajectory satisfiability and boundary zero-slack witness: instantiates all
    five premises of `shield_preserves_safe_set` simultaneously in `standardWorld` at boundary
    `x0 = 100` (`B(100) = 0`), proves exact zero barrier slack at the boundary, and proves
    all-time trajectory safety `∀ t : Nat, Safe standardWorld (shieldedTrajectory ...)`. -/
theorem witness_trajectory_and_zero_slack :
    Safe standardWorld 100 ∧
    standardWorld.alphaNum ≤ standardWorld.alphaDen ∧
    0 < standardWorld.alphaDen ∧
    (∀ _t : Nat, (5 : Int) ≤ standardWorld.dWorst) ∧
    (∀ x : Int, Safe standardWorld x → certificateValid standardWorld x 5 = true) ∧
    barrier standardWorld (step 100 5 standardWorld.dWorst) * standardWorld.alphaDen =
      (standardWorld.alphaDen - standardWorld.alphaNum) * barrier standardWorld 100 ∧
    (∀ t : Nat, Safe standardWorld
      (shieldedTrajectory standardWorld (fun _ => -20) (fun _ => 5) (fun _ => 5) 100 t)) :=
  ⟨by decide, by decide, by decide, fun _ => by decide, standardWorld_viable, by decide,
    shield_preserves_safe_set standardWorld (fun _ => -20) (fun _ => 5) (fun _ => 5) 100
      (by decide) (by decide) (by decide) (fun _ => by decide) standardWorld_viable⟩

/-- Countermodel 1a (Single-Step Premise Removal: dropping `alphaNum ≤ alphaDen`):
    When alphaNum = 3 > alphaDen = 2 (α = 3/2 > 1), an action u = -10 from x = 110 (B = 10 ≥ 0)
    passes `certificateValid` but steps into B(x') = -5 < 0. -/
def oversizedAlphaWorld : WorldParams :=
  { standardWorld with alphaNum := 3, alphaDen := 2 }

theorem countermodel_alpha_gt_one :
    Safe oversizedAlphaWorld 110 ∧
    ¬ (oversizedAlphaWorld.alphaNum ≤ oversizedAlphaWorld.alphaDen) ∧
    0 < oversizedAlphaWorld.alphaDen ∧
    (5 : Int) ≤ oversizedAlphaWorld.dWorst ∧
    certificateValid oversizedAlphaWorld 110 (-10) = true ∧
    ¬ Safe oversizedAlphaWorld (step 110 (-10) 5) ∧
    ¬ Safe oversizedAlphaWorld
      (step 110 (simplexGate oversizedAlphaWorld 110 (-10) (-10)) 5) := by
  decide

/-- Constant fallback `uFallback = 5` is viable at every safe state in `oversizedAlphaWorld`
    (proved constructively without `Classical.choice`). -/
theorem oversizedAlphaWorld_viable :
    ∀ x : Int, Safe oversizedAlphaWorld x → certificateValid oversizedAlphaWorld x 5 = true := by
  intro x hx
  unfold Safe barrier at hx
  unfold certificateValid AdmissibleAction BarrierCertCondition
  have h1 : oversizedAlphaWorld.uMin ≤ (5 : Int) ∧ (5 : Int) ≤ oversizedAlphaWorld.uMax := by decide
  have h2 : barrier oversizedAlphaWorld (step x 5 oversizedAlphaWorld.dWorst) * oversizedAlphaWorld.alphaDen ≥
      (oversizedAlphaWorld.alphaDen - oversizedAlphaWorld.alphaNum) * barrier oversizedAlphaWorld x := by
    show (x + 5 - 5 - 100) * 2 ≥ (2 - 3) * (x - 100)
    have : x - 100 ≥ 0 := hx
    omega
  simp only [decide_eq_true h1, decide_eq_true h2, Bool.and_self]

/-- Countermodel 1b (Trajectory Premise Removal: dropping `alphaNum ≤ alphaDen` in
    `shield_preserves_safe_set`): all four other premises (including universal fallback viability
    `oversizedAlphaWorld_viable`) hold in `oversizedAlphaWorld`, yet the shielded trajectory from
    `x0 = 110` under `uProp = -10` exits `Safe` at `t = 1`. -/
theorem countermodel_trajectory_drop_hAlphaHigh :
    Safe oversizedAlphaWorld 110 ∧
    ¬ (oversizedAlphaWorld.alphaNum ≤ oversizedAlphaWorld.alphaDen) ∧
    0 < oversizedAlphaWorld.alphaDen ∧
    (∀ t : Nat, (fun _ => (5 : Int)) t ≤ oversizedAlphaWorld.dWorst) ∧
    (∀ x : Int, Safe oversizedAlphaWorld x →
      certificateValid oversizedAlphaWorld x ((fun _ => (5 : Int)) x) = true) ∧
    ¬ Safe oversizedAlphaWorld
      (shieldedTrajectory oversizedAlphaWorld (fun _ => -10) (fun _ => 5) (fun _ => 5) 110 1) :=
  ⟨by decide, by decide, by decide, fun _ => (by decide : (5 : Int) ≤ oversizedAlphaWorld.dWorst),
    oversizedAlphaWorld_viable, by decide⟩

/-- Countermodel 2a (Single-Step Premise Removal: dropping disturbance bound `d ≤ dWorst`):
    When actual disturbance d = 15 exceeds dWorst = 5, a certified action u = 0
    from x = 110 (B = 10 ≥ 0) steps into x' = 95 (B(x') = -5 < 0). -/
theorem countermodel_unmodeled_disturbance :
    Safe standardWorld 110 ∧
    standardWorld.alphaNum ≤ standardWorld.alphaDen ∧
    0 < standardWorld.alphaDen ∧
    ¬ ((15 : Int) ≤ standardWorld.dWorst) ∧
    certificateValid standardWorld 110 0 = true ∧
    ¬ Safe standardWorld (step 110 0 15) ∧
    ¬ Safe standardWorld (step 110 (simplexGate standardWorld 110 (-20) 0) 15) := by
  decide

/-- Countermodel 2b (Trajectory Premise Removal: dropping `∀ t, d t ≤ dWorst` in
    `shield_preserves_safe_set`): all four other premises (including universal fallback viability
    `standardWorld_viable`) hold in `standardWorld` at `x0 = 100`, yet disturbance `d = 10 > 5`
    drives `shieldedTrajectory` out of `Safe` at `t = 1`. -/
theorem countermodel_trajectory_drop_hDist :
    Safe standardWorld 100 ∧
    standardWorld.alphaNum ≤ standardWorld.alphaDen ∧
    0 < standardWorld.alphaDen ∧
    ¬ (∀ t : Nat, (fun _ => (10 : Int)) t ≤ standardWorld.dWorst) ∧
    (∀ x : Int, Safe standardWorld x →
      certificateValid standardWorld x ((fun _ => (5 : Int)) x) = true) ∧
    ¬ Safe standardWorld
      (shieldedTrajectory standardWorld (fun _ => 5) (fun _ => 5) (fun _ => 10) 100 1) :=
  ⟨by decide, by decide, by decide, fun h => absurd (h 0) (by decide),
    standardWorld_viable, by decide⟩

/-- Countermodel 3 (Single-Step Premise Removal: dropping `certificateValid uFallback = true`):
    When both uProp = -20 and uFallback = -15 are uncertified at x = 110, the gate falls back
    to uFallback = -15 and breaches the safety barrier (B(x') = -10 < 0). -/
theorem countermodel_unverified_fallback :
    Safe standardWorld 110 ∧
    standardWorld.alphaNum ≤ standardWorld.alphaDen ∧
    0 < standardWorld.alphaDen ∧
    (5 : Int) ≤ standardWorld.dWorst ∧
    certificateValid standardWorld 110 (-20) = false ∧
    certificateValid standardWorld 110 (-15) = false ∧
    ¬ Safe standardWorld (step 110 (simplexGate standardWorld 110 (-20) (-15)) 5) := by
  decide

/-- Countermodel 4 (Premise Removal: dropping viability at the boundary `B(x) = 0`):
    When actuator authority is restricted to `uMax = 4 < dWorst = 5`, `no_certified_action_at_boundary`
    proves that no integer action `u : Int` satisfies `certificateValid` at the boundary `x = 100`
    (`B(100) = 0`). Consequently, for any admissible fallback (`uFallback ≤ uMax = 4`, exemplified
    in `missing_viability_witness` by `uFallback = 4` clamped to `uMax = 4`) under worst-case
    disturbance `d = dWorst = 5`, the total gate executes the uncertified fallback and exits `Safe`
    (both in a single step and at step `t = 1` of `shieldedTrajectory` by `rfl`). -/
def noViableWorld : WorldParams :=
  { standardWorld with uMax := 4 }

theorem no_certified_action_at_boundary (u : Int) :
    certificateValid noViableWorld 100 u = false := by
  cases h : certificateValid noViableWorld 100 u with
  | false => rfl
  | true =>
    unfold certificateValid AdmissibleAction BarrierCertCondition at h
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [barrier, step, noViableWorld, standardWorld] at h1 h2 h3
    omega

theorem missing_viability_witness :
    Safe noViableWorld 100 ∧
    barrier noViableWorld 100 = 0 ∧
    noViableWorld.alphaNum ≤ noViableWorld.alphaDen ∧
    0 < noViableWorld.alphaDen ∧
    (5 : Int) ≤ noViableWorld.dWorst ∧
    (∀ u : Int, certificateValid noViableWorld 100 u = false) ∧
    simplexGate noViableWorld 100 (-20) 4 = 4 ∧
    ¬ Safe noViableWorld (step 100 (simplexGate noViableWorld 100 (-20) 4) 5) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    no_certified_action_at_boundary, by decide, by decide⟩

/-- Countermodel 5a (Single-Step Premise Removal: dropping `Safe w x`):
    Starting outside the safe set at `x = 90` (`B(90) = -10 < 0`), action `u = 10` passes
    `certificateValid` because `(alphaDen - alphaNum) * B(x) = -10` and
    `barrier standardWorld (step 90 10 5) * alphaDen = -10 ≥ -10`, yet `step 90 10 5 = 95`
    remains unsafe (`B(95) = -5 < 0`). -/
theorem countermodel_drop_hSafe :
    ¬ Safe standardWorld 90 ∧
    standardWorld.alphaNum ≤ standardWorld.alphaDen ∧
    0 < standardWorld.alphaDen ∧
    (5 : Int) ≤ standardWorld.dWorst ∧
    certificateValid standardWorld 90 10 = true ∧
    ¬ Safe standardWorld (step 90 10 5) ∧
    ¬ Safe standardWorld (step 90 (simplexGate standardWorld 90 (-20) 10) 5) := by
  decide

/-- Countermodel 5b (Trajectory Premise Removal: dropping `Safe w x0` in
    `shield_preserves_safe_set`): all four other premises (including universal fallback viability
    `standardWorld_viable`) hold in `standardWorld`, yet starting at `x0 = 90` (`B(90) = -10 < 0`)
    violates `Safe` at `t = 0`. -/
theorem countermodel_trajectory_drop_hSafe0 :
    ¬ Safe standardWorld 90 ∧
    standardWorld.alphaNum ≤ standardWorld.alphaDen ∧
    0 < standardWorld.alphaDen ∧
    (∀ t : Nat, (fun _ => (5 : Int)) t ≤ standardWorld.dWorst) ∧
    (∀ x : Int, Safe standardWorld x →
      certificateValid standardWorld x ((fun _ => (5 : Int)) x) = true) ∧
    ¬ Safe standardWorld
      (shieldedTrajectory standardWorld (fun _ => 5) (fun _ => 5) (fun _ => 5) 90 0) :=
  ⟨by decide, by decide, by decide, fun _ => (by decide : (5 : Int) ≤ standardWorld.dWorst),
    standardWorld_viable, by decide⟩

/-- Countermodel 6a (Single-Step Premise Removal: dropping `0 < alphaDen`):
    When `alphaNum = 0` and `alphaDen = 0`, the scaled barrier inequality collapses to `0 ≥ 0`,
    certifying `u = -20` at `x = 110` and driving the state to `x' = 85` (`B(85) = -15 < 0`). -/
def zeroAlphaDenWorld : WorldParams :=
  { standardWorld with alphaNum := 0, alphaDen := 0 }

theorem countermodel_drop_hAlphaDenPos :
    Safe zeroAlphaDenWorld 110 ∧
    zeroAlphaDenWorld.alphaNum ≤ zeroAlphaDenWorld.alphaDen ∧
    ¬ (0 < zeroAlphaDenWorld.alphaDen) ∧
    (5 : Int) ≤ zeroAlphaDenWorld.dWorst ∧
    certificateValid zeroAlphaDenWorld 110 (-20) = true ∧
    ¬ Safe zeroAlphaDenWorld (step 110 (-20) 5) ∧
    ¬ Safe zeroAlphaDenWorld
      (step 110 (simplexGate zeroAlphaDenWorld 110 (-20) (-20)) 5) := by
  decide

/-- Constant fallback `uFallback = -20` is viable at every safe state in `zeroAlphaDenWorld`
    because `alphaDen = 0` collapses `BarrierCertCondition` to `0 ≥ 0` (proved without
    `Classical.choice`). -/
theorem zeroAlphaDenWorld_viable :
    ∀ x : Int, Safe zeroAlphaDenWorld x → certificateValid zeroAlphaDenWorld x (-20) = true := by
  intro x _
  unfold certificateValid AdmissibleAction BarrierCertCondition
  have h1 : zeroAlphaDenWorld.uMin ≤ (-20 : Int) ∧ (-20 : Int) ≤ zeroAlphaDenWorld.uMax := by decide
  have h2 : barrier zeroAlphaDenWorld (step x (-20) zeroAlphaDenWorld.dWorst) * zeroAlphaDenWorld.alphaDen ≥
      (zeroAlphaDenWorld.alphaDen - zeroAlphaDenWorld.alphaNum) * barrier zeroAlphaDenWorld x := by
    show barrier zeroAlphaDenWorld (step x (-20) 5) * 0 ≥ (0 - 0) * barrier zeroAlphaDenWorld x
    simp
  simp only [decide_eq_true h1, decide_eq_true h2, Bool.and_self]

/-- Countermodel 6b (Trajectory Premise Removal: dropping `0 < alphaDen` in
    `shield_preserves_safe_set`): all four other premises (including universal fallback viability
    `zeroAlphaDenWorld_viable`) hold in `zeroAlphaDenWorld` at `x0 = 100`, yet the shielded
    trajectory exits `Safe` at `t = 1`. -/
theorem countermodel_trajectory_drop_hAlphaDenPos :
    Safe zeroAlphaDenWorld 100 ∧
    zeroAlphaDenWorld.alphaNum ≤ zeroAlphaDenWorld.alphaDen ∧
    ¬ (0 < zeroAlphaDenWorld.alphaDen) ∧
    (∀ t : Nat, (fun _ => (5 : Int)) t ≤ zeroAlphaDenWorld.dWorst) ∧
    (∀ x : Int, Safe zeroAlphaDenWorld x →
      certificateValid zeroAlphaDenWorld x ((fun _ => (-20 : Int)) x) = true) ∧
    ¬ Safe zeroAlphaDenWorld
      (shieldedTrajectory zeroAlphaDenWorld (fun _ => -20) (fun _ => -20) (fun _ => 5) 100 1) :=
  ⟨by decide, by decide, by decide, fun _ => (by decide : (5 : Int) ≤ zeroAlphaDenWorld.dWorst),
    zeroAlphaDenWorld_viable, by decide⟩

/-- Non-monotone tent barrier with safe band `[90, 110]` centered at `100` (standalone function
    without a `WorldParams` parameter `α`). -/
def tentBarrier (x : Int) : Int :=
  10 - (if 100 ≤ x then x - 100 else 100 - x)

def tentEndpointCert (x u : Int) : Bool :=
  decide (tentBarrier (step x u 5) * 2 ≥ (2 - 1) * tentBarrier x)

/-- Countermodel 7 (Structural Scope Restriction: non-monotone barrier):
    `tentBarrier` has no `WorldParams` parameter `α`; `tentEndpointCert` evaluates the fixed
    endpoint inequality `tentBarrier (step x u 5) * 2 ≥ (2 - 1) * tentBarrier x` at `d = dWorst = 5`
    (where `tentBarrier (step 108 5 5) = 2 ≥ 0`), yet fails to imply `∀ d ∈ [0, 5], tentBarrier (step x u d) ≥ 0`
    because `d = 0 ≤ 5` steps to `x' = 113` with `tentBarrier 113 = -3 < 0`. -/
theorem countermodel_nonmonotone_barrier_endpoint_unsound :
    0 ≤ tentBarrier 108 ∧
    tentEndpointCert 108 5 = true ∧
    (0 : Int) ≤ 5 ∧
    ¬ (0 ≤ tentBarrier (step 108 5 0)) := by
  decide

end FormalSafeguardedAI.SimplexShield
