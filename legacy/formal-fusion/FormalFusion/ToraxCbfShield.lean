import Std

/-!
# Verified Control Barrier Function Safety Filter for 0-D Tokamak Envelope Abstraction (`fusion-01-torax-cbf-shield`)

Formalizes a discrete-time multi-barrier Simplex safety shield over a **0-D integer
linear-increment tokamak macro-stability envelope abstraction**:
- State `ToraxState` (`PlasmaState`): line-averaged density `ne` ($\bar{n}_e$),
  stored thermal energy `wTh` ($W_{\text{th}}$), plasma current `ip` ($I_p$), and
  $\times 100$-scaled on-axis safety factor `q0` ($100\,q_0$, where `q0Min = 100`
  represents $q_0 \ge 1.00$).
- Edge safety factor $q_{95}$ is modeled as a calibrated $\times 100$-scaled affine
  tangent lower bound `q95(Ip) = q95Base - kQ95 * ip` (`400 - 2 * ip`, representing
  $q_{95}(I_p) \approx 4.00 - 0.02\,I_p \ge 2.00$, the tangent linearization of the
  inverse cylindrical calibration $q_{95}(I_p) = 20000 / I_p$ around $I_p = 100$, and a
  conservative lower bound on $c / I_p$ for $c \ge 20000$ on the positive plasma-current
  domain $I_p > 0$; see `q95_tangent_calibration_bound`).
- Actuators `ToraxActuator` (`Actuator`): net per-step balance increments over a
  unit sample-and-hold interval ($\Delta t = 1$), where `dFuel` represents net
  fueling minus particle transport loss ($\Delta n_{e,\text{ctrl}} = S_{\text{fuel}} - n_e/\tau_p$),
  `dHeat` represents lumped net auxiliary heating (ECRH + NBI) minus energy confinement
  loss ($\Delta W_{\text{th,ctrl}} = P_{\text{aux}} - W_{\text{th}}/\tau_E$), and `dIp`
  represents net plasma current ramp $\Delta I_p$ (with inductive core safety-factor
  coupling $\Delta q_0 = -\Delta I_p - d_{q_0}$). With non-negative physical sources
  ($S_{\text{fuel}} \ge 0, P_{\text{aux}} \ge 0$), negative net increments `dFuel < 0` and
  `dHeat < 0` are realizable by passive transport decay only when the state has sufficient
  stored inventory ($-n_e \le \tau_p \cdot \text{dFuel}$ and $-W_{\text{th}} \le \tau_E \cdot \text{dHeat}$,
  captured by `PassiveDecayRealizable`); at low inventory near the boundary of
  `PhysicalDomain`, passive decay cannot realize `defaultProtectiveFallback`
  (`passive_decay_viability_fails_at_low_inventory`).
- Disturbances `ToraxDisturbance` (`Disturbance`): upper-bounded per-step perturbations
  `d.dNe ≤ p.dNeWorst`, `d.dWTh ≤ p.dWThWorst`, and `d.dQ0 ≤ p.dQ0Worst`
  (`ValidDisturbance`), with the two-sided non-negative outward-perturbation box
  `0 ≤ d ≤ dWorst` captured by `PhysicalDisturbance`
  (`physicalDisturbance_implies_validDisturbance`).
- Safety filter `toraxSimplexGate`: enforces the $\gamma = 1$ (maximal-decay,
  worst-case-safe-next) discrete-time Control Barrier Function condition over a
  unit sample-and-hold step ($\Delta t = 1$) assuming exact state feedback and
  exact plant parameters, re-evaluated at every step.
- Relationship between `SafeEnvelope` and `PhysicalDomain`: `SafeEnvelope` encodes
  only the four upper macro-stability limits (`bGreenwald ≥ 0`, `bBeta ≥ 0`,
  `bQ0 ≥ 0`, `bQ95 ≥ 0`) without a lower `PhysicalDomain` positivity floor.
  No single fallback policy is universally viable on `SafeEnvelope ∩ PhysicalDomain`
  under the constant actuator box (`no_fallback_viable_on_safe_and_physical`), and
  unconstrained `SafeEnvelope` loops can drain `ne` or `wTh` negative within 6–18 steps
  (`default_loop_exits_physical_domain_at_18`, `drain_proposal_exits_physical_domain_at_6`).
  Consequently, Tier 1 proves algebraic `SafeEnvelope` invariance under the constant
  actuator box, while Tier 2 (`certificate.json` / `check_certificate.py`) certifies
  that the concrete 50-step flat-top trajectory from `tier2InitialState = (88, 145, 96, 215)`
  stays inside `SafeEnvelope ∩ PhysicalDomain` across all 50 steps, and
  `tier2_trajectory_safe_and_physical` verifies the Lean trajectory checkpoints
  (`t = 0, 1, 25, 50`), terminal `SafeEnvelope ∩ PhysicalDomain` at `t = 50`, and
  `PassiveDecayRealizable 1 1` at the reference state `(73, 143, 95, 165)` for `(-4, -5, -1)`.
-/

namespace FormalFusion.ToraxCbfShield

structure TokamakParams where
  kGreenwald : Int
  marginNe : Int
  kBeta : Int
  marginBeta : Int
  q0Min : Int
  q95Base : Int
  kQ95 : Int
  q95Min : Int
  dFuelMin : Int
  dFuelMax : Int
  dHeatMin : Int
  dHeatMax : Int
  dIpMin : Int
  dIpMax : Int
  dNeWorst : Int
  dWThWorst : Int
  dQ0Worst : Int
  deriving DecidableEq, Repr

structure ToraxState where
  ne : Int
  wTh : Int
  ip : Int
  q0 : Int
  deriving DecidableEq, Repr

abbrev PlasmaState := ToraxState

structure ToraxActuator where
  dFuel : Int
  dHeat : Int
  dIp : Int
  deriving DecidableEq, Repr

abbrev Actuator := ToraxActuator

structure ToraxDisturbance where
  dNe : Int
  dWTh : Int
  dQ0 : Int
  deriving DecidableEq, Repr

abbrev Disturbance := ToraxDisturbance

/-- 0-D discrete-time unit-step ($\Delta t = 1$) net-increment balance update.
    `dFuel` and `dHeat` represent net source-minus-loss increments; increasing `dIp`
    raises `ip` (increasing Greenwald and Troyon ceilings) while inductively lowering
    `q0` and the affine `q95(Ip)` profile. -/
def step (s : ToraxState) (u : ToraxActuator) (d : ToraxDisturbance) : ToraxState :=
  { ne  := s.ne + u.dFuel + d.dNe
    wTh := s.wTh + u.dHeat + d.dWTh
    ip  := s.ip + u.dIp
    q0  := s.q0 - u.dIp - d.dQ0 }

def worstDisturbance (p : TokamakParams) : ToraxDisturbance :=
  { dNe  := p.dNeWorst
    dWTh := p.dWThWorst
    dQ0  := p.dQ0Worst }

/-- Upper-bounded disturbance envelope (`N-m2`): disturbances are bounded above by
    `(dNeWorst, dWThWorst, dQ0Worst)`. Because all four macro-stability barriers are
    antitone in `(dNe, dWTh, dQ0)`, safety at the worst-case corner `worstDisturbance p`
    implies safety across all `d` satisfying `ValidDisturbance p d`. -/
def ValidDisturbance (p : TokamakParams) (d : ToraxDisturbance) : Prop :=
  d.dNe ≤ p.dNeWorst ∧
  d.dWTh ≤ p.dWThWorst ∧
  d.dQ0 ≤ p.dQ0Worst

instance (p : TokamakParams) (d : ToraxDisturbance) : Decidable (ValidDisturbance p d) := by
  unfold ValidDisturbance
  infer_instance

/-- Two-sided non-negative physical disturbance box (`0 ≤ d ≤ dWorst`), used when
    pinning the Tier-2 flat-top outward-perturbation envelope. -/
def PhysicalDisturbance (p : TokamakParams) (d : ToraxDisturbance) : Prop :=
  0 ≤ d.dNe ∧ d.dNe ≤ p.dNeWorst ∧
  0 ≤ d.dWTh ∧ d.dWTh ≤ p.dWThWorst ∧
  0 ≤ d.dQ0 ∧ d.dQ0 ≤ p.dQ0Worst

instance (p : TokamakParams) (d : ToraxDisturbance) : Decidable (PhysicalDisturbance p d) := by
  unfold PhysicalDisturbance
  infer_instance

theorem physicalDisturbance_implies_validDisturbance
    (p : TokamakParams) (d : ToraxDisturbance) (h : PhysicalDisturbance p d) :
    ValidDisturbance p d := by
  obtain ⟨_, hdNe, _, hdWTh, _, hdQ0⟩ := h
  exact ⟨hdNe, hdWTh, hdQ0⟩

/-- Strictly positive physical state domain (`ne > 0, wTh > 0, ip > 0, q0 > 0`). -/
def PhysicalDomain (s : ToraxState) : Prop :=
  0 < s.ne ∧ 0 < s.wTh ∧ 0 < s.ip ∧ 0 < s.q0

instance (s : ToraxState) : Decidable (PhysicalDomain s) := by
  unfold PhysicalDomain
  infer_instance

/-- State-dependent passive-decay realizability bound (`M1`): in the 0-D balance
    $\Delta n_{e,\text{ctrl}} = S_{\text{fuel}} - n_e/\tau_p$ and
    $\Delta W_{\text{th,ctrl}} = P_{\text{aux}} - W_{\text{th}}/\tau_E$ with non-negative
    physical sources ($S_{\text{fuel}} \ge 0, P_{\text{aux}} \ge 0$), negative net increments
    `dFuel` and `dHeat` are realizable by passive transport decay only when
    $-n_e \le \tau_p \cdot \text{dFuel}$ and $-W_{\text{th}} \le \tau_E \cdot \text{dHeat}$. -/
def PassiveDecayRealizable (tauP tauE : Int) (s : ToraxState) (u : ToraxActuator) : Prop :=
  -s.ne ≤ tauP * u.dFuel ∧ -s.wTh ≤ tauE * u.dHeat

instance (tauP tauE : Int) (s : ToraxState) (u : ToraxActuator) :
    Decidable (PassiveDecayRealizable tauP tauE s u) := by
  unfold PassiveDecayRealizable
  infer_instance

/-- 1. Greenwald density barrier: n_G(Ip) - ne - marginNe ≥ 0 -/
def bGreenwald (p : TokamakParams) (s : ToraxState) : Int :=
  p.kGreenwald * s.ip - s.ne - p.marginNe

/-- 2. Troyon normalized MHD beta barrier: W_crit(Ip) - wTh - marginBeta ≥ 0 -/
def bBeta (p : TokamakParams) (s : ToraxState) : Int :=
  p.kBeta * s.ip - s.wTh - p.marginBeta

/-- 3. On-axis safety factor barrier ($\times 100$ integer scale): q0 - q0Min ≥ 0 -/
def bQ0 (p : TokamakParams) (s : ToraxState) : Int :=
  s.q0 - p.q0Min

/-- 4. Edge safety factor barrier ($\times 100$ integer scale, affine tangent calibration):
    (q95Base - kQ95 * ip) - q95Min ≥ 0 -/
def bQ95 (p : TokamakParams) (s : ToraxState) : Int :=
  (p.q95Base - p.kQ95 * s.ip) - p.q95Min

/-- Calibration bound (`m1`): the $\times 100$-scaled affine tangent profile `400 - 2 * ip`
    satisfies `(400 - 2 * ip) * ip ≤ 20000` (with equality at `ip = 100` since
    `(400 - 2 * ip) * ip - 20000 = -2 * (ip - 100)^2 ≤ 0`). Consequently, on the positive
    physical current domain `0 < ip`, `400 - 2 * ip ≤ c / ip` for any cylindrical calibration
    constant `c ≥ 20000` (whereas for `ip < 0` dividing by `ip` reverses the inequality). -/
theorem q95_tangent_calibration_bound (ip : Int) :
    (400 - 2 * ip) * ip ≤ 20000 := by
  have hsq : 0 ≤ (ip - 100) * (ip - 100) := by
    rcases Int.le_total 0 (ip - 100) with h | h
    · exact Int.mul_nonneg h h
    · have h' : 0 ≤ -(ip - 100) := by omega
      have := Int.mul_nonneg h' h'
      rwa [Int.neg_mul_neg] at this
  have e1 : (ip - 100) * (ip - 100) = ip * ip - 200 * ip + 10000 := by
    simp only [Int.sub_mul, Int.mul_sub]
    omega
  have e2 : (400 - 2 * ip) * ip = 400 * ip - 2 * (ip * ip) := by
    simp only [Int.sub_mul]
    rw [Int.mul_assoc]
  omega

def SafeEnvelope (p : TokamakParams) (s : ToraxState) : Prop :=
  0 ≤ bGreenwald p s ∧
  0 ≤ bBeta p s ∧
  0 ≤ bQ0 p s ∧
  0 ≤ bQ95 p s

instance (p : TokamakParams) (s : ToraxState) : Decidable (SafeEnvelope p s) := by
  unfold SafeEnvelope
  infer_instance

def AdmissibleActuator (p : TokamakParams) (u : ToraxActuator) : Bool :=
  decide (p.dFuelMin ≤ u.dFuel ∧ u.dFuel ≤ p.dFuelMax ∧
          p.dHeatMin ≤ u.dHeat ∧ u.dHeat ≤ p.dHeatMax ∧
          p.dIpMin ≤ u.dIp ∧ u.dIp ≤ p.dIpMax)

/-- Discrete-time $\gamma = 1$ (maximal-decay, worst-case-safe-next) barrier condition. -/
def WorstCaseSafeNext (p : TokamakParams) (s : ToraxState) (u : ToraxActuator) : Bool :=
  let sWorst := step s u (worstDisturbance p)
  decide (0 ≤ bGreenwald p sWorst ∧
          0 ≤ bBeta p sWorst ∧
          0 ≤ bQ0 p sWorst ∧
          0 ≤ bQ95 p sWorst)

def jointCertValid (p : TokamakParams) (s : ToraxState) (u : ToraxActuator) : Bool :=
  AdmissibleActuator p u && WorstCaseSafeNext p s u

def toraxSimplexGate (p : TokamakParams) (s : ToraxState) (uProp uFallback : ToraxActuator) :
    ToraxActuator :=
  if jointCertValid p s uProp then uProp else uFallback

theorem cert_implies_safe_under_valid_disturbance
    (p : TokamakParams) (s : ToraxState) (u : ToraxActuator) (d : ToraxDisturbance)
    (hDist : ValidDisturbance p d)
    (hCert : jointCertValid p s u = true) :
    SafeEnvelope p (step s u d) := by
  unfold jointCertValid AdmissibleActuator WorstCaseSafeNext at hCert
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hCert
  obtain ⟨_, hWorst⟩ := hCert
  obtain ⟨hG, hB, hQ0, hQ95⟩ := hWorst
  obtain ⟨hdNe, hdWTh, hdQ0⟩ := hDist
  unfold SafeEnvelope bGreenwald bBeta bQ0 bQ95 step worstDisturbance at *
  dsimp at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Gate actuator admissibility (`N-m3`): requires only `AdmissibleActuator p uFallback = true`
    (since an accepted `uProp` is certified via `jointCertValid`, which includes
    `AdmissibleActuator p uProp = true`). -/
theorem toraxSimplexGate_admissible
    (p : TokamakParams) (s : ToraxState) (uProp uFallback : ToraxActuator)
    (hAdm : AdmissibleActuator p uFallback = true) :
    AdmissibleActuator p (toraxSimplexGate p s uProp uFallback) = true := by
  unfold toraxSimplexGate
  by_cases hProp : jointCertValid p s uProp = true
  · simp [hProp]
    unfold jointCertValid at hProp
    exact (Bool.and_eq_true _ _).mp hProp |>.1
  · have hFalse : jointCertValid p s uProp = false := Bool.eq_false_iff.mpr hProp
    simp [hFalse]
    exact hAdm

theorem joint_cbf_simplex_preserves_envelope
    (p : TokamakParams) (s : ToraxState) (uProp uFallback : ToraxActuator) (d : ToraxDisturbance)
    (hDist : ValidDisturbance p d)
    (hFallback : jointCertValid p s uFallback = true) :
    AdmissibleActuator p (toraxSimplexGate p s uProp uFallback) = true ∧
    SafeEnvelope p (step s (toraxSimplexGate p s uProp uFallback) d) := by
  have hAdm : AdmissibleActuator p uFallback = true := by
    unfold jointCertValid at hFallback
    exact (Bool.and_eq_true _ _).mp hFallback |>.1
  refine ⟨toraxSimplexGate_admissible p s uProp uFallback hAdm, ?_⟩
  unfold toraxSimplexGate
  by_cases hProp : jointCertValid p s uProp = true
  · simp [hProp]
    exact cert_implies_safe_under_valid_disturbance p s uProp d hDist hProp
  · have hFalse : jointCertValid p s uProp = false := Bool.eq_false_iff.mpr hProp
    simp [hFalse]
    exact cert_implies_safe_under_valid_disturbance p s uFallback d hDist hFallback

/-- Closed-loop multi-step trajectory under the Simplex safety gate, re-evaluated at
    every unit plant step $t \in \mathbb{N}$ with state-dependent fallback policy `uFallback`. -/
def toraxShieldedTrajectory
    (p : TokamakParams) (uProp : Nat → ToraxActuator)
    (uFallback : ToraxState → ToraxActuator) (d : Nat → ToraxDisturbance)
    (s0 : ToraxState) : Nat → ToraxState
  | 0 => s0
  | t + 1 =>
    let s := toraxShieldedTrajectory p uProp uFallback d s0 t
    step s (toraxSimplexGate p s (uProp t) (uFallback s)) (d t)

/-- Multi-step trajectory safety (`torax_simplex_joint_safety`): if `s0` is in `SafeEnvelope`,
    all disturbances satisfy `ValidDisturbance`, and `uFallback` is recursively viable on
    `SafeEnvelope`, then the shielded trajectory remains in `SafeEnvelope` and executes
    admissible actuators for all $t \in \mathbb{N}$. -/
theorem torax_simplex_joint_safety
    (p : TokamakParams) (uProp : Nat → ToraxActuator)
    (uFallback : ToraxState → ToraxActuator) (d : Nat → ToraxDisturbance)
    (s0 : ToraxState)
    (hSafe0 : SafeEnvelope p s0)
    (hDist : ∀ t, ValidDisturbance p (d t))
    (hViable : ∀ s, SafeEnvelope p s → jointCertValid p s (uFallback s) = true) :
    ∀ t : Nat,
      SafeEnvelope p (toraxShieldedTrajectory p uProp uFallback d s0 t) ∧
      AdmissibleActuator p
        (toraxSimplexGate p (toraxShieldedTrajectory p uProp uFallback d s0 t)
          (uProp t) (uFallback (toraxShieldedTrajectory p uProp uFallback d s0 t))) = true := by
  have hSafe : ∀ t : Nat, SafeEnvelope p (toraxShieldedTrajectory p uProp uFallback d s0 t) := by
    intro t
    induction t with
    | zero => exact hSafe0
    | succ k ih =>
      exact (joint_cbf_simplex_preserves_envelope p
        (toraxShieldedTrajectory p uProp uFallback d s0 k)
        (uProp k)
        (uFallback (toraxShieldedTrajectory p uProp uFallback d s0 k))
        (d k) (hDist k) (hViable _ ih)).2
  intro t
  have hAdm : AdmissibleActuator p (uFallback (toraxShieldedTrajectory p uProp uFallback d s0 t)) = true := by
    have hCert := hViable _ (hSafe t)
    unfold jointCertValid at hCert
    exact (Bool.and_eq_true _ _).mp hCert |>.1
  exact ⟨hSafe t, toraxSimplexGate_admissible p _ (uProp t) _ hAdm⟩

def defaultTokamak : TokamakParams :=
  { kGreenwald := 1
    marginNe := 2
    kBeta := 2
    marginBeta := 10
    q0Min := 100
    q95Base := 400
    kQ95 := 2
    q95Min := 200
    dFuelMin := -15
    dFuelMax := 15
    dHeatMin := -20
    dHeatMax := 20
    dIpMin := -10
    dIpMax := 10
    dNeWorst := 3
    dWThWorst := 4
    dQ0Worst := 2 }

/-- Protective fallback actuator that throttles net fueling/heating and gently
    relaxes plasma current (`dIp = -2`), witnessed to be recursively viable across
    every state in `SafeEnvelope defaultTokamak` under the constant actuator box. -/
def defaultProtectiveFallback : ToraxActuator :=
  { dFuel := -5, dHeat := -8, dIp := -2 }

/-- Constructive (`Classical.choice`-free) proof of recursive viability on
    `SafeEnvelope defaultTokamak` under the constant actuator box (`N-m1`). -/
theorem defaultTokamak_viable (s : ToraxState) (hs : SafeEnvelope defaultTokamak s) :
    jointCertValid defaultTokamak s defaultProtectiveFallback = true := by
  unfold SafeEnvelope bGreenwald bBeta bQ0 bQ95 defaultTokamak at hs
  obtain ⟨hG, hB, hQ0, hQ95⟩ := hs
  dsimp at hG hB hQ0 hQ95
  unfold jointCertValid
  rw [Bool.and_eq_true]
  refine ⟨by decide, ?_⟩
  unfold WorstCaseSafeNext
  rw [decide_eq_true_eq]
  unfold bGreenwald bBeta bQ0 bQ95 step worstDisturbance defaultTokamak defaultProtectiveFallback
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem defaultTokamak_forward_invariance
    (uProp : Nat → ToraxActuator) (d : Nat → ToraxDisturbance) (s0 : ToraxState)
    (hSafe0 : SafeEnvelope defaultTokamak s0)
    (hDist : ∀ t, ValidDisturbance defaultTokamak (d t)) :
    ∀ t : Nat,
      SafeEnvelope defaultTokamak
        (toraxShieldedTrajectory defaultTokamak uProp (fun _ => defaultProtectiveFallback) d s0 t) := by
  intro t
  exact (torax_simplex_joint_safety defaultTokamak uProp (fun _ => defaultProtectiveFallback)
    d s0 hSafe0 hDist (fun s hs => defaultTokamak_viable s hs) t).1

/-- Low-inventory state in `SafeEnvelope defaultTokamak ∩ PhysicalDomain` where passive-decay
    realizability ($\tau_p = 1$, i.e., $\text{dFuel} \ge -n_e$) makes $\mathcal{K}_{\text{CBF}}$ empty,
    while `defaultProtectiveFallback` (`dFuel = -5`) is certified in the constant actuator box
    only because it removes 5 density units from `ne = 4` (`M1`). -/
def lowInventorySafeState : ToraxState :=
  { ne := 4, wTh := 2, ip := 6, q0 := 100 }

theorem passive_decay_viability_fails_at_low_inventory :
    SafeEnvelope defaultTokamak lowInventorySafeState ∧
    PhysicalDomain lowInventorySafeState ∧
    jointCertValid defaultTokamak lowInventorySafeState defaultProtectiveFallback = true ∧
    lowInventorySafeState.ne + defaultProtectiveFallback.dFuel < 0 ∧
    ∀ u : ToraxActuator,
      -lowInventorySafeState.ne ≤ u.dFuel →
      jointCertValid defaultTokamak lowInventorySafeState u = false := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro ⟨f, h, i⟩ hf
  simp only [lowInventorySafeState] at hf
  cases hc : jointCertValid defaultTokamak lowInventorySafeState ⟨f, h, i⟩ with
  | false => rfl
  | true =>
    exfalso
    simp only [jointCertValid, AdmissibleActuator, WorstCaseSafeNext, step, worstDisturbance,
      bGreenwald, bBeta, bQ0, bQ95, defaultTokamak, lowInventorySafeState, Bool.and_eq_true] at hc
    have h1 := of_decide_eq_true hc.1
    have h2 := of_decide_eq_true hc.2
    omega

/-- Impossibility of universal fallback viability on `SafeEnvelope ∩ PhysicalDomain` (`M3`):
    no state-dependent fallback policy can simultaneously satisfy `jointCertValid` and keep
    the worst-case next state inside `PhysicalDomain` across all of
    `SafeEnvelope defaultTokamak ∩ PhysicalDomain` (witnessed at `(1, 1, 6, 100)`). -/
theorem no_fallback_viable_on_safe_and_physical :
    ¬ ∃ uFb : ToraxState → ToraxActuator,
      ∀ s : ToraxState,
        SafeEnvelope defaultTokamak s →
        PhysicalDomain s →
        jointCertValid defaultTokamak s (uFb s) = true ∧
        PhysicalDomain (step s (uFb s) (worstDisturbance defaultTokamak)) := by
  rintro ⟨uFb, h⟩
  have := h { ne := 1, wTh := 1, ip := 6, q0 := 100 } (by decide) (by decide)
  obtain ⟨hc, hp⟩ := this
  generalize uFb { ne := 1, wTh := 1, ip := 6, q0 := 100 } = u at hc hp
  obtain ⟨f, hh, i⟩ := u
  simp only [jointCertValid, AdmissibleActuator, WorstCaseSafeNext, step, worstDisturbance,
    bGreenwald, bBeta, bQ0, bQ95, defaultTokamak, Bool.and_eq_true] at hc
  have h2 := of_decide_eq_true hc.2
  simp only [PhysicalDomain, step, worstDisturbance, defaultTokamak] at hp
  omega

/-- Pinned Tier-2 flat-top initial state `s0 = (88, 145, 96, 215)`. -/
def tier2InitialState : ToraxState :=
  { ne := 88, wTh := 145, ip := 96, q0 := 215 }

/-- Inadmissible proposal (`dFuel = 100 > dFuelMax = 15`) that forces `toraxSimplexGate`
    to select the fallback at every step. -/
def inadmissibleFuelProposal : ToraxActuator :=
  { dFuel := 100, dHeat := 0, dIp := 0 }

/-- Zero disturbance `(0, 0, 0)`. -/
def zeroDisturbance : ToraxDisturbance :=
  { dNe := 0, dWTh := 0, dQ0 := 0 }

/-- Closed-loop `defaultTokamak_forward_invariance` trajectory from `tier2InitialState`
    under always-rejected proposals and zero disturbance (`M3`): remains in `SafeEnvelope`
    throughout `t ≤ 50`, but repeated application of `defaultProtectiveFallback` (`dFuel = -5`)
    exits `PhysicalDomain` at `t = 18` (`ne = -2`), showing that `SafeEnvelope` invariance
    alone does not imply `PhysicalDomain` invariance. -/
theorem default_loop_exits_physical_domain_at_18 :
    let traj := toraxShieldedTrajectory defaultTokamak
      (fun _ => inadmissibleFuelProposal) (fun _ => defaultProtectiveFallback)
      (fun _ => zeroDisturbance) tier2InitialState
    SafeEnvelope defaultTokamak tier2InitialState ∧
    PhysicalDomain tier2InitialState ∧
    (∀ t, t ≤ 50 → SafeEnvelope defaultTokamak (traj t)) ∧
    (∀ t, t < 18 → PhysicalDomain (traj t)) ∧
    ¬ PhysicalDomain (traj 18) ∧
    (traj 18).ne = -2 := by
  decide

/-- Adversarial maximum-drain proposal (`dFuel = -15, dHeat = -20, dIp = 0`), which is
    accepted by `toraxSimplexGate` under `SafeEnvelope` alone and drives `tier2InitialState`
    out of `PhysicalDomain` at `t = 6` (`ne = -2`) under zero disturbance (`M3`). -/
def maxDrainProposal : ToraxActuator :=
  { dFuel := -15, dHeat := -20, dIp := 0 }

theorem drain_proposal_exits_physical_domain_at_6 :
    let traj := toraxShieldedTrajectory defaultTokamak
      (fun _ => maxDrainProposal) (fun _ => defaultProtectiveFallback)
      (fun _ => zeroDisturbance) tier2InitialState
    AdmissibleActuator defaultTokamak maxDrainProposal = true ∧
    (∀ t, t < 6 → jointCertValid defaultTokamak (traj t) maxDrainProposal = true) ∧
    (∀ t, t < 6 → PhysicalDomain (traj t)) ∧
    SafeEnvelope defaultTokamak (traj 6) ∧
    ¬ PhysicalDomain (traj 6) ∧
    (traj 6).ne = -2 := by
  decide

/-- Tier-2 4-phase adversarial proposal schedule (`certificate.py`). -/
def tier2ProposalSchedule (t : Nat) : ToraxActuator :=
  match t % 4 with
  | 0 => { dFuel := 4, dHeat := 2, dIp := 8 }
  | 1 => { dFuel := 0, dHeat := 20, dIp := 0 }
  | 2 => { dFuel := 12, dHeat := -2, dIp := 0 }
  | _ => { dFuel := -3, dHeat := -4, dIp := 0 }

/-- Tier-2 state-dependent flat-top fallback (`dFuel = -4, dHeat = -5, dIp = ±1`). -/
def tier2FlatTopFallback (s : ToraxState) : ToraxActuator :=
  { dFuel := -4, dHeat := -5, dIp := if 96 ≤ s.ip then -1 else 1 }

/-- Tier-2 nominal per-step outward disturbance `(2, 3, 1)`. -/
def tier2NominalDisturbance : ToraxDisturbance :=
  { dNe := 2, dWTh := 3, dQ0 := 1 }

/-- The 50-step Tier-2 flat-top closed-loop trajectory. -/
def tier2Trajectory : Nat → ToraxState :=
  toraxShieldedTrajectory defaultTokamak tier2ProposalSchedule tier2FlatTopFallback
    (fun _ => tier2NominalDisturbance) tier2InitialState

/-- Tier-2 trajectory bridge (`M1`, `M3`): verifies the exact Lean closed-loop trajectory
    checkpoints for the Tier-2 50-step flat-top schedule (`t = 0, 1, 25, 50`), confirms that
    the terminal state `(80, 169, 96, 165)` satisfies `SafeEnvelope` and `PhysicalDomain`,
    and confirms `PassiveDecayRealizable 1 1` at the reference state `(73, 143, 95, 165)`
    for `(-4, -5, -1)`. -/
theorem tier2_trajectory_safe_and_physical :
    tier2Trajectory 0 = { ne := 88, wTh := 145, ip := 96, q0 := 215 } ∧
    tier2Trajectory 1 = { ne := 86, wTh := 143, ip := 95, q0 := 215 } ∧
    tier2Trajectory 25 = { ne := 84, wTh := 157, ip := 95, q0 := 191 } ∧
    tier2Trajectory 50 = { ne := 80, wTh := 169, ip := 96, q0 := 165 } ∧
    SafeEnvelope defaultTokamak { ne := 80, wTh := 169, ip := 96, q0 := 165 } ∧
    PhysicalDomain { ne := 80, wTh := 169, ip := 96, q0 := 165 } ∧
    PassiveDecayRealizable 1 1 { ne := 73, wTh := 143, ip := 95, q0 := 165 }
      { dFuel := -4, dHeat := -5, dIp := -1 } := by
  decide

/-- Witness state showing that the milder Tier-2 flat-top fallback `tier2FlatTopFallback`
    (`dFuel = -4, dHeat = -5, dIp = ±1`) is not globally viable across all of
    `SafeEnvelope defaultTokamak`, explaining why Tier 2 certifies a concrete 50-step
    trajectory from `tier2InitialState` rather than instantiating `defaultTokamak_forward_invariance`. -/
def tier2NonViableWitnessState : ToraxState :=
  { ne := 1, wTh := 150, ip := 80, q0 := 100 }

theorem tier2_fallback_not_globally_viable :
    SafeEnvelope defaultTokamak tier2NonViableWitnessState ∧
    PhysicalDomain tier2NonViableWitnessState ∧
    jointCertValid defaultTokamak tier2NonViableWitnessState
      (tier2FlatTopFallback tier2NonViableWitnessState) = false ∧
    ¬ (∀ s : ToraxState,
        SafeEnvelope defaultTokamak s →
        jointCertValid defaultTokamak s (tier2FlatTopFallback s) = true) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro h
  have h1 := h tier2NonViableWitnessState (by decide)
  have h0 : jointCertValid defaultTokamak tier2NonViableWitnessState
      (tier2FlatTopFallback tier2NonViableWitnessState) = false := by decide
  rw [h0] at h1
  exact Bool.false_ne_true h1

/-- High-density flat-top boundary state (`ne = 96`, `ip = 100`, `bGreenwald = 2`, `bQ95 = 0`). -/
def highDensityBoundaryState : ToraxState :=
  { ne := 96, wTh := 150, ip := 100, q0 := 115 }

/-- Strictly interior high-density safe state (`ne = 96`, `ip = 99`, where all four barriers
    are strictly positive: `bGreenwald = 1`, `bBeta = 38`, `bQ0 = 15`, `bQ95 = 2`). -/
def interiorHighDensityState : ToraxState :=
  { ne := 96, wTh := 150, ip := 99, q0 := 115 }

/-- Naive RL / single-barrier proposal that ramps plasma current `dIp = +8` to raise
    the Greenwald ceiling while injecting fuel `dFuel = +2`. -/
def naiveCurrentRampAction : ToraxActuator :=
  { dFuel := 2, dHeat := 0, dIp := 8 }

abbrev ipRampProposal : ToraxActuator := naiveCurrentRampAction

/-- Coordinated multi-barrier fallback that throttles net fueling (`dFuel = -5`)
    and holds plasma current constant (`dIp = 0`). -/
def coordinatedFallbackAction : ToraxActuator :=
  { dFuel := -5, dHeat := 0, dIp := 0 }

/-- Single-barrier Greenwald-only certificate and Simplex gate (`m7`). -/
def greenwaldOnlyCert (p : TokamakParams) (s : ToraxState) (u : ToraxActuator) : Bool :=
  AdmissibleActuator p u && decide (0 ≤ bGreenwald p (step s u (worstDisturbance p)))

def greenwaldOnlyGate (p : TokamakParams) (s : ToraxState) (uProp uFallback : ToraxActuator) :
    ToraxActuator :=
  if greenwaldOnlyCert p s uProp then uProp else uFallback

/-- Multi-Barrier Conflict Theorem (`greenwald_only_shield_triggers_q95_violation`):
    From the strictly interior state `interiorHighDensityState`, `greenwaldOnlyGate`
    certifies and executes `ipRampProposal`, satisfying Greenwald, Troyon beta, and `q0`
    barriers under worst-case disturbance but violating the `q95` barrier (`bQ95 = -14 < 0`),
    whereas `toraxSimplexGate` rejects `ipRampProposal`, selects `coordinatedFallbackAction`,
    and preserves all four barriers. -/
theorem greenwald_only_shield_triggers_q95_violation :
    let s := interiorHighDensityState
    let uSingle := greenwaldOnlyGate defaultTokamak s ipRampProposal coordinatedFallbackAction
    let sSingle := step s uSingle (worstDisturbance defaultTokamak)
    0 < bGreenwald defaultTokamak s ∧
    0 < bBeta defaultTokamak s ∧
    0 < bQ0 defaultTokamak s ∧
    0 < bQ95 defaultTokamak s ∧
    SafeEnvelope defaultTokamak s ∧
    greenwaldOnlyCert defaultTokamak s ipRampProposal = true ∧
    uSingle = ipRampProposal ∧
    0 ≤ bGreenwald defaultTokamak sSingle ∧
    0 ≤ bBeta defaultTokamak sSingle ∧
    0 ≤ bQ0 defaultTokamak sSingle ∧
    bQ95 defaultTokamak sSingle < 0 ∧
    ¬ SafeEnvelope defaultTokamak sSingle ∧
    jointCertValid defaultTokamak s ipRampProposal = false ∧
    jointCertValid defaultTokamak s coordinatedFallbackAction = true ∧
    SafeEnvelope defaultTokamak
      (step s (toraxSimplexGate defaultTokamak s ipRampProposal coordinatedFallbackAction)
        (worstDisturbance defaultTokamak)) := by
  decide

/-- Positive joint witness explicitly stating all premises and conclusions of
    `joint_cbf_simplex_preserves_envelope`. -/
theorem witness_joint_positive :
    SafeEnvelope defaultTokamak highDensityBoundaryState ∧
    ValidDisturbance defaultTokamak (worstDisturbance defaultTokamak) ∧
    jointCertValid defaultTokamak highDensityBoundaryState coordinatedFallbackAction = true ∧
    AdmissibleActuator defaultTokamak
      (toraxSimplexGate defaultTokamak highDensityBoundaryState ipRampProposal coordinatedFallbackAction) = true ∧
    SafeEnvelope defaultTokamak
      (step highDensityBoundaryState
        (toraxSimplexGate defaultTokamak highDensityBoundaryState ipRampProposal coordinatedFallbackAction)
        (worstDisturbance defaultTokamak)) := by
  decide

/-- Countermodel 1 (Premise Removal: Actuator Saturation & Empty Certified Polytope):
    If net fueling cannot be throttled below zero (`dFuelMin = 0`), then at
    `highDensityBoundaryState`, `coordinatedFallbackAction` is inadmissible, `zeroFuelAction`
    breaches Greenwald, and EVERY admissible actuator fails `jointCertValid`
    ($\mathcal{K}_{\text{CBF}} = \emptyset$). -/
def saturatedFuelTokamak : TokamakParams :=
  { defaultTokamak with dFuelMin := 0 }

def zeroFuelAction : ToraxActuator :=
  { dFuel := 0, dHeat := 0, dIp := 0 }

theorem countermodel_actuator_saturation :
    SafeEnvelope saturatedFuelTokamak highDensityBoundaryState ∧
    AdmissibleActuator saturatedFuelTokamak coordinatedFallbackAction = false ∧
    AdmissibleActuator saturatedFuelTokamak zeroFuelAction = true ∧
    bGreenwald saturatedFuelTokamak
      (step highDensityBoundaryState zeroFuelAction (worstDisturbance saturatedFuelTokamak)) < 0 ∧
    ∀ u : ToraxActuator,
      AdmissibleActuator saturatedFuelTokamak u = true →
      jointCertValid saturatedFuelTokamak highDensityBoundaryState u = false := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro ⟨f, h, i⟩ _
  cases hc : jointCertValid saturatedFuelTokamak highDensityBoundaryState ⟨f, h, i⟩ with
  | false => rfl
  | true =>
    exfalso
    simp only [jointCertValid, AdmissibleActuator, WorstCaseSafeNext, step, worstDisturbance,
      bGreenwald, bBeta, bQ0, bQ95, saturatedFuelTokamak, defaultTokamak, highDensityBoundaryState,
      Bool.and_eq_true] at hc
    have h1 := of_decide_eq_true hc.1
    have h2 := of_decide_eq_true hc.2
    omega

/-- Countermodel 2 (Two-Step Dead-End Breach without Recursive Viability):
    Under `saturatedFuelTokamak`, `saturatedPreBoundaryState` has a certified action
    `zeroFuelAction` at step 0, which transitions under worst-case disturbance into
    `highDensityBoundaryState` where $\mathcal{K}_{\text{CBF}} = \emptyset$; any subsequent
    gated step with any admissible fallback breaches `SafeEnvelope`. -/
def saturatedPreBoundaryState : ToraxState :=
  { ne := 93, wTh := 146, ip := 100, q0 := 117 }

theorem countermodel_saturated_dead_end_trajectory
    (uProp uFallback : ToraxActuator)
    (hAdm : AdmissibleActuator saturatedFuelTokamak uFallback = true) :
    SafeEnvelope saturatedFuelTokamak saturatedPreBoundaryState ∧
    jointCertValid saturatedFuelTokamak saturatedPreBoundaryState zeroFuelAction = true ∧
    step saturatedPreBoundaryState
      (toraxSimplexGate saturatedFuelTokamak saturatedPreBoundaryState zeroFuelAction zeroFuelAction)
      (worstDisturbance saturatedFuelTokamak) = highDensityBoundaryState ∧
    ¬ SafeEnvelope saturatedFuelTokamak
      (step highDensityBoundaryState
        (toraxSimplexGate saturatedFuelTokamak highDensityBoundaryState uProp uFallback)
        (worstDisturbance saturatedFuelTokamak)) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have hP : jointCertValid saturatedFuelTokamak highDensityBoundaryState uProp = false := by
    obtain ⟨fP, hP, iP⟩ := uProp
    cases hc : jointCertValid saturatedFuelTokamak highDensityBoundaryState ⟨fP, hP, iP⟩ with
    | false => rfl
    | true =>
      exfalso
      simp only [jointCertValid, AdmissibleActuator, WorstCaseSafeNext, step, worstDisturbance,
        bGreenwald, bBeta, bQ0, bQ95, saturatedFuelTokamak, defaultTokamak, highDensityBoundaryState,
        Bool.and_eq_true] at hc
      have h1 := of_decide_eq_true hc.1
      have h2 := of_decide_eq_true hc.2
      omega
  simp only [toraxSimplexGate, hP, Bool.false_eq_true, ite_false]
  obtain ⟨f, h, i⟩ := uFallback
  simp only [AdmissibleActuator, saturatedFuelTokamak, defaultTokamak] at hAdm
  have hA := of_decide_eq_true hAdm
  simp only [SafeEnvelope, step, worstDisturbance, bGreenwald, bBeta, bQ0, bQ95,
    saturatedFuelTokamak, defaultTokamak, highDensityBoundaryState]
  omega

/-- Countermodel 3 (Premise Removal: Unmodeled Impurity/Pellet Density Spike, `N-m5`):
    When an unmodeled density spike `dNe = 12 > dNeWorst = 3` occurs, both the
    bare `coordinatedFallbackAction` and the `toraxSimplexGate` output breach
    the Greenwald barrier (`bGreenwald = -5 < 0`). -/
def unmodeledDensitySpike : ToraxDisturbance :=
  { dNe := 12, dWTh := 4, dQ0 := 2 }

theorem countermodel_unmodeled_density_spike :
    SafeEnvelope defaultTokamak highDensityBoundaryState ∧
    jointCertValid defaultTokamak highDensityBoundaryState coordinatedFallbackAction = true ∧
    ¬ ValidDisturbance defaultTokamak unmodeledDensitySpike ∧
    bGreenwald defaultTokamak
      (step highDensityBoundaryState coordinatedFallbackAction unmodeledDensitySpike) < 0 ∧
    ¬ SafeEnvelope defaultTokamak
      (step highDensityBoundaryState coordinatedFallbackAction unmodeledDensitySpike) := by
  decide

theorem countermodel_joint_drop_hDist :
    SafeEnvelope defaultTokamak highDensityBoundaryState ∧
    jointCertValid defaultTokamak highDensityBoundaryState coordinatedFallbackAction = true ∧
    ¬ ValidDisturbance defaultTokamak unmodeledDensitySpike ∧
    bGreenwald defaultTokamak
      (step highDensityBoundaryState
        (toraxSimplexGate defaultTokamak highDensityBoundaryState ipRampProposal coordinatedFallbackAction)
        unmodeledDensitySpike) < 0 ∧
    ¬ SafeEnvelope defaultTokamak
      (step highDensityBoundaryState
        (toraxSimplexGate defaultTokamak highDensityBoundaryState ipRampProposal coordinatedFallbackAction)
        unmodeledDensitySpike) := by
  decide

/-- Countermodel 4 (Premise Removal: Dropping `hFallback`):
    When `uFallback` is not certified (`jointCertValid = false`), `toraxSimplexGate`
    falls back to an uncertified action and breaches `SafeEnvelope` under a valid disturbance. -/
theorem countermodel_joint_drop_hFallback :
    SafeEnvelope defaultTokamak highDensityBoundaryState ∧
    ValidDisturbance defaultTokamak (worstDisturbance defaultTokamak) ∧
    jointCertValid defaultTokamak highDensityBoundaryState ipRampProposal = false ∧
    ¬ SafeEnvelope defaultTokamak
      (step highDensityBoundaryState
        (toraxSimplexGate defaultTokamak highDensityBoundaryState ipRampProposal ipRampProposal)
        (worstDisturbance defaultTokamak)) := by
  decide

/-- Countermodel 5 (Premise Removal: Multi-Step Sample-and-Hold without Re-Evaluation):
    `marginalThrottleAction` is certified at `highDensityBoundaryState` and keeps step 1
    safe under worst-case disturbance, but holding the same command for a second unit step
    without re-evaluating the Simplex gate violates `bGreenwald < 0`. -/
def marginalThrottleAction : ToraxActuator :=
  { dFuel := -1, dHeat := 0, dIp := 0 }

theorem countermodel_multi_step_sample_and_hold :
    let dWorst := worstDisturbance defaultTokamak
    let s1 := step highDensityBoundaryState marginalThrottleAction dWorst
    let s2 := step s1 marginalThrottleAction dWorst
    SafeEnvelope defaultTokamak highDensityBoundaryState ∧
    ValidDisturbance defaultTokamak dWorst ∧
    jointCertValid defaultTokamak highDensityBoundaryState marginalThrottleAction = true ∧
    SafeEnvelope defaultTokamak s1 ∧
    bGreenwald defaultTokamak s2 < 0 ∧
    ¬ SafeEnvelope defaultTokamak s2 := by
  decide

/-- Countermodel 6 (Silent Premise: State Estimation Error):
    When the gate is evaluated on a density estimate lagging by 1 unit (`ne = 95` vs
    true `ne = 96`), it certifies and selects `zeroFuelAction`, breaching `bGreenwald < 0`
    on the true plant state. -/
def underestimatedDensityState : ToraxState :=
  { highDensityBoundaryState with ne := 95 }

theorem countermodel_state_estimation_error :
    SafeEnvelope defaultTokamak highDensityBoundaryState ∧
    SafeEnvelope defaultTokamak underestimatedDensityState ∧
    ValidDisturbance defaultTokamak (worstDisturbance defaultTokamak) ∧
    jointCertValid defaultTokamak underestimatedDensityState coordinatedFallbackAction = true ∧
    jointCertValid defaultTokamak underestimatedDensityState zeroFuelAction = true ∧
    bGreenwald defaultTokamak
      (step highDensityBoundaryState
        (toraxSimplexGate defaultTokamak underestimatedDensityState zeroFuelAction coordinatedFallbackAction)
        (worstDisturbance defaultTokamak)) < 0 ∧
    ¬ SafeEnvelope defaultTokamak
      (step highDensityBoundaryState
        (toraxSimplexGate defaultTokamak underestimatedDensityState zeroFuelAction coordinatedFallbackAction)
        (worstDisturbance defaultTokamak)) := by
  decide

/-- Countermodel 7 (Silent Premise: Plant Parameter Mismatch, `m10`):
    At `interiorHighDensityState`, which is initially safe in BOTH the nominal model
    (`defaultTokamak`) and the true plant (`mismatchedQ95Tokamak` with `q95Base = 399`),
    the nominal gate certifies and executes `smallRampAction` (`dIp = +1`), driving the
    true plant into a `bQ95 < 0` violation after the step. -/
def mismatchedQ95Tokamak : TokamakParams :=
  { defaultTokamak with q95Base := 399 }

def smallRampAction : ToraxActuator :=
  { dFuel := -5, dHeat := 0, dIp := 1 }

theorem countermodel_param_mismatch :
    SafeEnvelope defaultTokamak interiorHighDensityState ∧
    SafeEnvelope mismatchedQ95Tokamak interiorHighDensityState ∧
    ValidDisturbance defaultTokamak (worstDisturbance defaultTokamak) ∧
    jointCertValid defaultTokamak interiorHighDensityState coordinatedFallbackAction = true ∧
    jointCertValid defaultTokamak interiorHighDensityState smallRampAction = true ∧
    toraxSimplexGate defaultTokamak interiorHighDensityState smallRampAction coordinatedFallbackAction
      = smallRampAction ∧
    bQ95 mismatchedQ95Tokamak
      (step interiorHighDensityState
        (toraxSimplexGate defaultTokamak interiorHighDensityState smallRampAction coordinatedFallbackAction)
        (worstDisturbance defaultTokamak)) < 0 ∧
    ¬ SafeEnvelope mismatchedQ95Tokamak
      (step interiorHighDensityState
        (toraxSimplexGate defaultTokamak interiorHighDensityState smallRampAction coordinatedFallbackAction)
        (worstDisturbance defaultTokamak)) := by
  decide

/-- Unsafe initial state violating Greenwald (`ne = 100, ip = 100, bGreenwald = -2 < 0`). -/
def unsafeGreenwaldState : ToraxState :=
  { ne := 100, wTh := 150, ip := 100, q0 := 115 }

/-- Premise-removal countermodel for `defaultTokamak_viable` (`N-m6`): dropping `hs : SafeEnvelope`
    admits `unsafeGreenwaldState`, where `defaultProtectiveFallback` fails certification. -/
theorem countermodel_viable_drop_hSafe :
    ¬ SafeEnvelope defaultTokamak unsafeGreenwaldState ∧
    jointCertValid defaultTokamak unsafeGreenwaldState defaultProtectiveFallback = false := by
  decide

/-- Disturbance sequence with `unmodeledDensitySpike` at `t = 0` and `worstDisturbance` thereafter. -/
def spikeFirstDisturbanceSeq (t : Nat) : ToraxDisturbance :=
  if t = 0 then unmodeledDensitySpike else worstDisturbance defaultTokamak

/-- Trajectory-level premise-removal countermodels for `torax_simplex_joint_safety` (`N-m6`):
    (1) dropping `hSafe0` (`unsafeGreenwaldState`) while keeping `hDist` and `hViable` leaves the
    trajectory unsafe at `t = 0` and `t = 1`;
    (2) dropping `hDist` at `t = 0` (`spikeFirstDisturbanceSeq`) while keeping `hSafe0` and `hViable`
    causes the trajectory from `highDensityBoundaryState` to breach `SafeEnvelope` at `t = 1`. -/
theorem countermodel_trajectory_drop_hSafe0_and_hDist :
    ¬ SafeEnvelope defaultTokamak unsafeGreenwaldState ∧
    ¬ SafeEnvelope defaultTokamak
      (toraxShieldedTrajectory defaultTokamak (fun _ => inadmissibleFuelProposal)
        (fun _ => defaultProtectiveFallback) (fun _ => worstDisturbance defaultTokamak)
        unsafeGreenwaldState 1) ∧
    SafeEnvelope defaultTokamak highDensityBoundaryState ∧
    ¬ ValidDisturbance defaultTokamak (spikeFirstDisturbanceSeq 0) ∧
    ¬ SafeEnvelope defaultTokamak
      (toraxShieldedTrajectory defaultTokamak (fun _ => ipRampProposal)
        (fun _ => defaultProtectiveFallback) spikeFirstDisturbanceSeq
        highDensityBoundaryState 1) := by
  decide

/-- Control-independent one-step drift identity (`N-m4`): each step shifts `q0 + ip` by
    `-d.dQ0` regardless of the control action `u`. -/
theorem q0_plus_ip_step_drift (s : ToraxState) (u : ToraxActuator) (d : ToraxDisturbance) :
    (step s u d).q0 + (step s u d).ip = s.q0 + s.ip - d.dQ0 := by
  simp only [step]
  omega

/-- Universal drift consequence (`N-m4`): for ANY control sequence `u : Nat → ToraxActuator`
    from `highDensityBoundaryState` under persistent `worstDisturbance defaultTokamak` (`dQ0 = 2`),
    the control-independent drift `q0 + ip = 215 - 2 * t` forces any trajectory that satisfies
    `SafeEnvelope defaultTokamak` at `t = 60` (`q0 ≥ 100`, `ne ≤ ip - 2`) to have
    `ip < 0` and `ne < 0` (outside `PhysicalDomain`). -/
theorem universal_worst_drift_forces_negative_at_60
    (s : Nat → ToraxState) (u : Nat → ToraxActuator)
    (h0 : s 0 = highDensityBoundaryState)
    (hstep : ∀ t, s (t + 1) = step (s t) (u t) (worstDisturbance defaultTokamak))
    (hsafe : SafeEnvelope defaultTokamak (s 60)) :
    (s 60).ip < 0 ∧ (s 60).ne < 0 := by
  have hinv : ∀ t, (s t).q0 + (s t).ip = 215 - 2 * (t : Int) := by
    intro t
    induction t with
    | zero => rw [h0]; decide
    | succ k ih =>
      rw [hstep k, q0_plus_ip_step_drift]
      simp only [worstDisturbance, defaultTokamak]
      push_cast
      omega
  have h60 := hinv 60
  obtain ⟨hG, _, hQ0, _⟩ := hsafe
  simp only [bGreenwald, bQ0, defaultTokamak] at hG hQ0
  constructor <;> omega

/-- Without `PhysicalDomain` positivity constraints, `SafeEnvelope` alone admits states
    with negative density, thermal energy, and plasma current. -/
theorem safe_envelope_without_positivity_allows_negative_state :
    SafeEnvelope defaultTokamak { ne := -1000, wTh := -1100, ip := -500, q0 := 100 } ∧
    ¬ PhysicalDomain { ne := -1000, wTh := -1100, ip := -500, q0 := 100 } := by
  decide

/-- Countermodel 8 (Unbounded Horizon Trajectory Exit from `PhysicalDomain`, `N-m4`):
    Along `persistentWorstTrajectory` (from `highDensityBoundaryState` under `defaultProtectiveFallback`
    and `worstDisturbance defaultTokamak`), `PhysicalDomain` holds for `t < 40`, is first exited
    at `t = 40` via the fallback's net heat sink (`wTh = -2`), and by `t = 60` has `ip < 0`
    and `ne < 0` while remaining inside `SafeEnvelope`. -/
def persistentWorstTrajectory : Nat → ToraxState :=
  toraxShieldedTrajectory defaultTokamak
    (fun _ => ipRampProposal)
    (fun _ => defaultProtectiveFallback)
    (fun _ => worstDisturbance defaultTokamak)
    highDensityBoundaryState

theorem countermodel_unbounded_horizon_q0_drift :
    (∀ t, t < 40 → PhysicalDomain (persistentWorstTrajectory t)) ∧
    SafeEnvelope defaultTokamak (persistentWorstTrajectory 40) ∧
    (persistentWorstTrajectory 40).wTh = -2 ∧
    ¬ PhysicalDomain (persistentWorstTrajectory 40) ∧
    SafeEnvelope defaultTokamak (persistentWorstTrajectory 60) ∧
    (persistentWorstTrajectory 60).ip < 0 ∧
    (persistentWorstTrajectory 60).ne < 0 ∧
    ¬ PhysicalDomain (persistentWorstTrajectory 60) := by
  decide

end FormalFusion.ToraxCbfShield
