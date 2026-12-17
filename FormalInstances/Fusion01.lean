import FormalCore.Shield
import FormalFusion.ToraxCbfShield

/-!
fusion-01 as an instance of `FormalCore.Shield`.

The case's own `torax_simplex_joint_safety` repeats the generic Simplex induction. Here the
case supplies only the four `Certified` obligations:
* soundness, from `cert_implies_safe_under_valid_disturbance`;
* viability, from `defaultTokamak_viable`;
* a permissive witness, where zero actuation leads to a different state than the fallback;
* a valid disturbance.

Its trajectory theorem, safety and admissibility both, then follows from
`FormalCore.Shield.trajectory_safe`.

## Plant mismatch: an unmodeled density source

`densitySource_absorbed`: certifying with `dNeWorst + m` absorbs an unmodeled density
source `c ≤ m`.

The default fallback has zero density margin. `defaultFallback_not_viable_with_margin`
shows it stops being viable once the envelope is widened by 1. The fallback that sheds
`m` extra units of fuel, `marginFallback m`, is viable for every `0 ≤ m ≤ 10`.

`densitySource_closed_loop_safe` puts this together end to end. Any true plant with an
unmodeled density source `c ≤ m` stays safe at every step, provided the shield certifies
with margin `m` and falls back to `marginFallback m`.

Two caveats:
* The envelope is one-sided, so a large negative `c` (a density sink) is also "absorbed",
  even though it can drive `ne` below zero. `PhysicalDomain` is not part of `SafeEnvelope`.
* This is a statement about a density source only. It is not a formal counterpart of the
  gain-error or sensor-bias experiments of an earlier benchmark.
-/

namespace FormalInstances.Fusion01

open FormalCore.Shield
open FormalFusion.ToraxCbfShield (TokamakParams ToraxState ToraxActuator ToraxDisturbance
  SafeEnvelope AdmissibleActuator ValidDisturbance WorstCaseSafeNext jointCertValid
  toraxSimplexGate toraxShieldedTrajectory bGreenwald bBeta bQ0 bQ95
  defaultTokamak defaultProtectiveFallback defaultTokamak_viable
  cert_implies_safe_under_valid_disturbance tier2InitialState)

/-- The fusion-01 shield as a generic `Spec`. -/
def spec (p : TokamakParams) : Spec ToraxState ToraxActuator ToraxDisturbance where
  step := FormalFusion.ToraxCbfShield.step
  Safe := SafeEnvelope p
  Admissible := fun u => AdmissibleActuator p u = true
  ValidDist := ValidDisturbance p
  cert := jointCertValid p

theorem spec_sound (p : TokamakParams) : CertSound (spec p) := by
  intro s u hc
  have hc' : jointCertValid p s u = true := hc
  refine ⟨?_, fun _ d hd => cert_implies_safe_under_valid_disturbance p s u d hd hc'⟩
  unfold jointCertValid at hc'
  exact ((Bool.and_eq_true _ _).mp hc').1

theorem default_viable :
    Viable (spec defaultTokamak) (fun _ => defaultProtectiveFallback) :=
  fun s hs => defaultTokamak_viable s hs

/-- At a safe state, zero actuation is certified and, under zero disturbance, leads to a
    different next state than the fallback. -/
theorem default_permissiveAt :
    PermissiveAt (spec defaultTokamak) (fun _ => defaultProtectiveFallback) ⟨50, 100, 80, 150⟩ :=
  ⟨(by decide : SafeEnvelope defaultTokamak ⟨50, 100, 80, 150⟩), ⟨0, 0, 0⟩,
    (by decide : jointCertValid defaultTokamak ⟨50, 100, 80, 150⟩ ⟨0, 0, 0⟩ = true),
    ⟨0, 0, 0⟩, (by decide : ValidDisturbance defaultTokamak ⟨0, 0, 0⟩),
    (by decide : FormalFusion.ToraxCbfShield.step ⟨50, 100, 80, 150⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ≠
      FormalFusion.ToraxCbfShield.step ⟨50, 100, 80, 150⟩ defaultProtectiveFallback ⟨0, 0, 0⟩)⟩

theorem default_permissive :
    Permissive (spec defaultTokamak) (fun _ => defaultProtectiveFallback) := by
  obtain ⟨hs, a, ha⟩ := default_permissiveAt
  exact ⟨_, a, hs, ha⟩

/-- The disturbance envelope is inhabited (zero disturbance is valid). -/
theorem default_dist_nonempty : DistNonempty (spec defaultTokamak) :=
  ⟨⟨0, 0, 0⟩, (by decide : ValidDisturbance defaultTokamak ⟨0, 0, 0⟩)⟩

theorem certified_default :
    Certified (spec defaultTokamak) (fun _ => defaultProtectiveFallback) :=
  ⟨spec_sound defaultTokamak, default_viable, default_permissive, default_dist_nonempty⟩

/-- The generic closed loop is exactly the case's own closed loop. -/
theorem trajectory_eq (p : TokamakParams) (uProp : Nat → ToraxActuator)
    (fallback : ToraxState → ToraxActuator) (d : Nat → ToraxDisturbance) (s0 : ToraxState) :
    ∀ t, trajectory (spec p) uProp fallback d s0 t = toraxShieldedTrajectory p uProp fallback d s0 t := by
  intro t
  induction t with
  | zero => rfl
  | succ k ih =>
    simp only [trajectory, controlledTrajectory, toraxShieldedTrajectory] at ih ⊢
    rw [ih]
    rfl

/-- `torax_simplex_joint_safety` (safety and admissibility at every step), recovered from
    the generic theorem. -/
theorem shielded_trajectory_safe (p : TokamakParams) (uProp : Nat → ToraxActuator)
    (fallback : ToraxState → ToraxActuator) (d : Nat → ToraxDisturbance) (s0 : ToraxState)
    (hSafe0 : SafeEnvelope p s0) (hDist : ∀ t, ValidDisturbance p (d t))
    (hViable : ∀ s, SafeEnvelope p s → jointCertValid p s (fallback s) = true) :
    ∀ t, SafeEnvelope p (toraxShieldedTrajectory p uProp fallback d s0 t) ∧
      AdmissibleActuator p (toraxSimplexGate p (toraxShieldedTrajectory p uProp fallback d s0 t)
        (uProp t) (fallback (toraxShieldedTrajectory p uProp fallback d s0 t))) = true := by
  intro t
  have h := trajectory_safe (spec p) (spec_sound p) uProp fallback hViable d hDist s0 hSafe0 t
  rw [trajectory_eq] at h
  exact h

/-! ## Plant mismatch: an unmodeled density source -/

/-- True plant with an unmodeled density source `c` added every step. -/
def stepWithDensitySource (c : Int) (s : ToraxState) (u : ToraxActuator)
    (d : ToraxDisturbance) : ToraxState :=
  FormalFusion.ToraxCbfShield.step s u { d with dNe := d.dNe + c }

/-- The shield's parameters with the density envelope widened by margin `m`. -/
def withDensityMargin (p : TokamakParams) (m : Int) : TokamakParams :=
  { p with dNeWorst := p.dNeWorst + m }

/-- A shield certified with margin `m` absorbs any density source `c ≤ m`. The envelope is
    one-sided, so negative sources (sinks) are absorbed trivially. -/
theorem densitySource_absorbed (p : TokamakParams) (m c : Int) (hcm : c ≤ m) :
    MismatchAbsorbed (spec (withDensityMargin p m)) (stepWithDensitySource c)
      (ValidDisturbance p) := by
  intro s u d _ _ hd
  refine ⟨{ d with dNe := d.dNe + c }, ?_, rfl⟩
  unfold ValidDisturbance at hd
  obtain ⟨h1, h2, h3⟩ := hd
  show d.dNe + c ≤ p.dNeWorst + m ∧ d.dWTh ≤ p.dWThWorst ∧ d.dQ0 ≤ p.dQ0Worst
  exact ⟨by omega, h2, h3⟩

/-- The default fallback has zero density margin: widening the envelope by 1 breaks its
    viability at a Greenwald and q95 boundary state. -/
theorem defaultFallback_not_viable_with_margin :
    ¬ Viable (spec (withDensityMargin defaultTokamak 1)) (fun _ => defaultProtectiveFallback) := by
  intro h
  have hs : SafeEnvelope (withDensityMargin defaultTokamak 1) ⟨98, 150, 100, 115⟩ := by decide
  have hc := h ⟨98, 150, 100, 115⟩ hs
  have hn : jointCertValid (withDensityMargin defaultTokamak 1) ⟨98, 150, 100, 115⟩
      defaultProtectiveFallback ≠ true := by decide
  exact hn hc

/-- A fallback that sheds `m` extra units of fuel to cover the widened density envelope. -/
def marginFallback (m : Int) : ToraxActuator :=
  { dFuel := -5 - m, dHeat := -8, dIp := -2 }

/-- `marginFallback m` is viable under the envelope widened by `m`, for every `0 ≤ m ≤ 10`. -/
theorem marginFallback_viable (m : Int) (h0 : 0 ≤ m) (h1 : m ≤ 10) :
    Viable (spec (withDensityMargin defaultTokamak m)) (fun _ => marginFallback m) := by
  intro s hs
  show jointCertValid (withDensityMargin defaultTokamak m) s (marginFallback m) = true
  have hs' : SafeEnvelope (withDensityMargin defaultTokamak m) s := hs
  unfold SafeEnvelope bGreenwald bBeta bQ0 bQ95 withDensityMargin defaultTokamak at hs'
  obtain ⟨hG, hB, hQ0, hQ95⟩ := hs'
  dsimp at hG hB hQ0 hQ95
  unfold jointCertValid AdmissibleActuator WorstCaseSafeNext
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  unfold bGreenwald bBeta bQ0 bQ95 FormalFusion.ToraxCbfShield.step
    FormalFusion.ToraxCbfShield.worstDisturbance withDensityMargin defaultTokamak marginFallback
  dsimp
  -- Split before `omega`: `omega` on a conjunction goal would pull in `Classical.choice`.
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> omega

/-- End to end: with margin `m ∈ [0, 10]` and fallback `marginFallback m`, the true plant with
    an unmodeled density source `c ≤ m` is safe at every step, and every executed action
    is admissible. -/
theorem densitySource_closed_loop_safe (m c : Int) (h0 : 0 ≤ m) (h1 : m ≤ 10) (hc : c ≤ m)
    (uProp : Nat → ToraxActuator) (d : Nat → ToraxDisturbance) (s0 : ToraxState)
    (hSafe0 : SafeEnvelope (withDensityMargin defaultTokamak m) s0)
    (hDist : ∀ t, ValidDisturbance defaultTokamak (d t)) :
    ∀ t,
      SafeEnvelope (withDensityMargin defaultTokamak m)
        (trueTrajectory (spec (withDensityMargin defaultTokamak m)) (stepWithDensitySource c)
          uProp (fun _ => marginFallback m) d s0 t) ∧
      AdmissibleActuator (withDensityMargin defaultTokamak m)
        (gate (spec (withDensityMargin defaultTokamak m))
          (trueTrajectory (spec (withDensityMargin defaultTokamak m)) (stepWithDensitySource c)
            uProp (fun _ => marginFallback m) d s0 t)
          (uProp t) (marginFallback m)) = true :=
  trueTrajectory_safe (spec (withDensityMargin defaultTokamak m)) (spec_sound _)
    (stepWithDensitySource c) (ValidDisturbance defaultTokamak)
    (densitySource_absorbed defaultTokamak m c hc) uProp (fun _ => marginFallback m)
    (marginFallback_viable m h0 h1) d hDist s0 hSafe0

/-! ## The committed certificate's pin and deciders (ADR 0006) -/

/-- fusion-01's pinned initial state, the legacy module's `tier2InitialState`, which its checker
    pins. Never read from the certificate. -/
def certS0 : ToraxState := tier2InitialState

/-- `ValidDist` of `spec defaultTokamak`, as a `Bool`. -/
def certVd (d : ToraxDisturbance) : Bool := decide (ValidDisturbance defaultTokamak d)

/-- `SafeEnvelope defaultTokamak`, as a `Bool`. -/
def certSafeB (s : ToraxState) : Bool := decide (SafeEnvelope defaultTokamak s)

theorem certVd_iff (d : ToraxDisturbance) : certVd d = true ↔ (spec defaultTokamak).ValidDist d :=
  ⟨fun h => (of_decide_eq_true h : ValidDisturbance defaultTokamak d),
    fun h => decide_eq_true (show ValidDisturbance defaultTokamak d from h)⟩

theorem certSafeB_iff (s : ToraxState) : certSafeB s = true ↔ (spec defaultTokamak).Safe s :=
  ⟨fun h => (of_decide_eq_true h : SafeEnvelope defaultTokamak s),
    fun h => decide_eq_true (show SafeEnvelope defaultTokamak s from h)⟩

end FormalInstances.Fusion01
