# Pilot 01 Specification: Certificate-Checked Simplex Action Shield for 1-D Lower-Bound Affine-Barrier Systems (B(x) = x - bMin) with Bounded Disturbance (`cases/gsai-01-simplex-shield/`)

## 1. Bounded Question

When an untrusted policy proposes a discrete control action $u_{\text{prop}} \in \mathbb{Z}$ in a 1-D discrete-time integer transition system with a lower-bound affine safety barrier $B(x) = x - b_{\min}$ (slope $+1$) and additive bounded disturbance $d \le d_{\text{worst}}$, under what explicit formal conditions does a **Certificate-Checked Simplex Safety Gate** (referred to in the pilot identifier as a proof-carrying shield, where the runtime gate checks the decidable boolean certificate predicate `certificateValid : WorldParams → Int → Int → Bool` whose soundness is proved in the Lean 4 kernel) guarantee that the executed action $u_{\text{exec}}$ satisfies:
1. **Certificate-Relative Non-Interference (Pass-Through)** (`simplexGate_passes_certified`): executing $u_{\text{prop}}$ unmodified whenever `certificateValid w x uProp = true`, and substituting $u_{\text{fallback}}$ otherwise (`simplexGate_uses_fallback_when_invalid`),
2. **Single-Step & Multi-Step Actuator Admissibility** (`simplexGate_executes_admissible`, `shield_executes_admissible`): guaranteeing `AdmissibleAction w (simplexGate w x uProp uFallback) = true` whenever $u_{\text{fallback}}$ carries a valid certificate (using the `AdmissibleAction` conjunct of `certificateValid`), and
3. **Single-Step & Multi-Step Forward Invariance of the Safe Set** $\mathcal{S} = \{x \in \mathbb{Z} \mid B(x) \ge 0\}$ (`certificateValid_preserves_barrier`, `simplex_step_safe`, and `shield_preserves_safe_set` for all $t \in \mathbb{N}$ under state-dependent fallback viability)?

---

## 2. Formal Model & Structural Scope

In `FormalSafeguardedAI.SimplexShield` (`cases/gsai-01-simplex-shield/Formal.lean`), we formalize a 1-D discrete-time integer world model `WorldParams` with six integer parameters:
$$w = (b_{\min}, u_{\min}, u_{\max}, d_{\text{worst}}, \alpha_{\text{num}}, \alpha_{\text{den}}) \in \mathbb{Z}^6$$
where:
- **State & Lower-Bound Affine Safety Barrier:** $x \in \mathbb{Z}$ with `barrier w x := x - w.bMin` and safe set `Safe w x := 0 ≤ barrier w x`.
- **Admissible Actuator Space:** `AdmissibleAction w u := decide (w.uMin ≤ u ∧ u ≤ w.uMax)`.
- **Additive Bounded-Disturbance Transition:** `step x u d := x + u - d` under disturbance bound $d \le d_{\text{worst}}$.
- **Scaled Discrete CBF Endpoint Condition:** With rational barrier parameter $\alpha = \alpha_{\text{num}} / \alpha_{\text{den}}$ ($\alpha_{\text{num}} \le \alpha_{\text{den}}$, $0 < \alpha_{\text{den}}$; acting as a contraction/decay rate when $0 < \alpha \le 1$),
  $$\text{BarrierCertCondition}(w, x, u) \iff B(x + u - d_{\text{worst}}) \cdot \alpha_{\text{den}} \ge (\alpha_{\text{den}} - \alpha_{\text{num}}) \cdot B(x)$$
  and `certificateValid w x u := AdmissibleAction w u && BarrierCertCondition w x u`.
- **Simplex Gate & Closed-Loop Trajectory:**
  - `simplexGate w x uProp uFallback := if certificateValid w x uProp then uProp else uFallback`
  - `shieldedTrajectory w uProp uFallback d x0 : Nat → Int`, defined recursively by $x(0) = x_0$ and $x(t+1) = \text{step}(x(t), \text{simplexGate}(w, x(t), u_{\text{prop}}(t), u_{\text{fallback}}(x(t))), d(t))$.

### Explicit Structural Scope Notes
1. **Endpoint Monotonicity (`B(x) = x - bMin`):** Evaluating `BarrierCertCondition` only at the worst-case disturbance endpoint $d = d_{\text{worst}}$ is sound across all $d \le d_{\text{worst}}$ because the lower-bound affine barrier `barrier w (step x u d) = x + u - d - w.bMin` is monotonically non-increasing in $d$ (`barrier_monotone_in_disturbance`). For a non-monotone barrier such as `tentBarrier` (which is a standalone function without a `WorldParams` decay parameter $\alpha$), evaluating the fixed endpoint condition `tentEndpointCert` at $d = d_{\text{worst}} = 5$ is unsound (`countermodel_nonmonotone_barrier_endpoint_unsound`).
2. **Role of $\alpha_{\text{num}}$ and Viability (`viable_forces_alpha_nonneg`):** Single-step barrier preservation (`certificateValid_preserves_barrier`, `simplex_step_safe`) requires only $\alpha_{\text{num}} \le \alpha_{\text{den}}$ and $0 < \alpha_{\text{den}}$ so that $(\alpha_{\text{den}} - \alpha_{\text{num}}) B(x) \ge 0$ on $\mathcal{S}$. For multi-step forward invariance (`shield_preserves_safe_set`), universal fallback viability $\forall x, \text{Safe } w\ x \to \text{certificateValid } w\ x\ (u_{\text{fallback}}\ x) = \text{true}$ over the unbounded safe set $\mathcal{S}$ with bounded actuator $u_{\max}$ forces $0 \le \alpha_{\text{num}}$ (`viable_forces_alpha_nonneg`; note that the `0 < w.alphaDen` binder in `viable_forces_alpha_nonneg` is included for signature symmetry with `shield_preserves_safe_set` and is redundant because $0 \le \alpha_{\text{num}}$ follows for any $\alpha_{\text{den}}$). Thus the premises of `shield_preserves_safe_set` are jointly satisfiable only when $0 \le \alpha_{\text{num}} \le \alpha_{\text{den}}$.

---

## 3. Deliverables & Exit Package (`cases/gsai-01-simplex-shield/`)

1. **Tier 1 (`Formal.lean` & `FormalSafeguardedAI/SimplexShield.lean` — 28 Authored Theorems, Zero `Classical.choice`):**
   - **Gate Pass-Through, Fallback & Admissibility:**
     - `simplexGate_passes_certified`
     - `simplexGate_uses_fallback_when_invalid`
     - `simplexGate_executes_admissible`
     - `shield_executes_admissible`
   - **Monotonicity & Arithmetic Helpers (Zero `Classical.choice`):**
     - `barrier_monotone_in_disturbance`
     - `nonneg_of_mul_nonneg_of_pos_right`
   - **Headline Safety & Viability Theorems:**
     - `certificateValid_preserves_barrier`: Single-step barrier preservation for any certified action under `Safe w x`, `w.alphaNum ≤ w.alphaDen`, `0 < w.alphaDen`, and `d ≤ w.dWorst`.
     - `simplex_step_safe`: Single-step closed-loop safety preservation for `simplexGate` whenever `certificateValid w x uFallback = true`.
     - `shield_preserves_safe_set`: Multi-step forward invariance $\forall t \in \mathbb{N}, \text{Safe } w\ (\text{shieldedTrajectory } w\ u_{\text{prop}}\ u_{\text{fallback}}\ d\ x_0\ t)$ under state-dependent fallback viability $\forall x, \text{Safe } w\ x \to \text{certificateValid } w\ x\ (u_{\text{fallback}}\ x) = \text{true}$.
     - `viable_forces_alpha_nonneg`: Proof that universal fallback viability over `Safe w` with bounded actuator $u_{\max}$ forces $0 \le \alpha_{\text{num}}$ (stated with $0 < \alpha_{\text{den}}$ for signature symmetry with `shield_preserves_safe_set`).
     - `standardWorld_viable`: Constructive (`Classical.choice`-free) proof that the constant fallback $u_{\text{fallback}} = 5$ is certified at every safe state $x \in \mathcal{S}$ in `standardWorld`.
   - **Joint Single-Step & Multi-Step Satisfiability Witnesses:**
     - `witness_shield_blocks_unsafe_proposal` (interior state $x = 110, B(x) = 10$, stating all single-step theorem premises jointly)
     - `witness_boundary_step_safe` (boundary state $x = 100, B(x) = 0$ with exact zero barrier slack, plus interior pass-through at $x = 115$ where certified $u_{\text{prop}} = 4 \ne u_{\text{fallback}} = 5$ passes through `simplexGate` unmodified)
     - `witness_trajectory_and_zero_slack` (joint multi-step trajectory witness instantiating all five premises of `shield_preserves_safe_set` in `standardWorld` at $x_0 = 100$, proving exact zero barrier slack at the boundary and all-time trajectory safety $\forall t : \mathbb{N}$)
   - **Single-Step, Trajectory-Level & Scope Countermodels:**
     - `countermodel_alpha_gt_one`, `oversizedAlphaWorld_viable`, and `countermodel_trajectory_drop_hAlphaHigh`: Dropping `w.alphaNum ≤ w.alphaDen` ($\alpha = 3/2 > 1$) in both single-step (`simplex_step_safe`) and multi-step (`shield_preserves_safe_set`, with all four remaining trajectory premises satisfied via `oversizedAlphaWorld_viable`) allows a certified action to overshoot into $B(x') < 0$.
     - `countermodel_unmodeled_disturbance` and `countermodel_trajectory_drop_hDist`: Dropping `d ≤ w.dWorst` in both single-step ($d = 15 > 5$) and multi-step (`shield_preserves_safe_set` at $t = 1$ with $d = 10 > 5$ and all four remaining trajectory premises satisfied) causes a certified action to exit $\mathcal{S}$.
     - `countermodel_unverified_fallback`: Dropping `certificateValid w x uFallback = true` allows an uncertified fallback to breach the barrier.
     - `no_certified_action_at_boundary` and `missing_viability_witness`: When actuator authority is restricted to $u_{\max} = 4 < d_{\text{worst}} = 5$ (`noViableWorld`), no integer action $u \in \mathbb{Z}$ is certified at the boundary $x = 100$ ($B(100) = 0$); because `simplexGate` is a total function, for any admissible fallback (exemplified by $u_{\text{fallback}} = 4 = u_{\max}$) under worst-case disturbance $d = d_{\text{worst}} = 5$, it executes the uncertified fallback and exits $\mathcal{S}$.
     - `countermodel_drop_hSafe` and `countermodel_trajectory_drop_hSafe0`: Dropping `Safe w x` / `Safe w x0` at $x = 90$ ($B(90) = -10$) in both single-step and trajectory theorems.
     - `countermodel_drop_hAlphaDenPos`, `zeroAlphaDenWorld_viable`, and `countermodel_trajectory_drop_hAlphaDenPos`: Dropping $0 < \alpha_{\text{den}}$ with $\alpha_{\text{num}} = \alpha_{\text{den}} = 0$ in both single-step and trajectory theorems (with universal viability satisfied via `zeroAlphaDenWorld_viable`) collapses the scaled inequality to $0 \ge 0$, certifying $u = -20$ and exiting $\mathcal{S}$.
     - `countermodel_nonmonotone_barrier_endpoint_unsound`: Shows that for the standalone non-monotone `tentBarrier`, passing the fixed endpoint check `tentEndpointCert` at $d = d_{\text{worst}} = 5$ fails to prevent a barrier violation at $d = 0 \le 5$.
2. **Tier 2 (`certificate.py`, `certificate.json`, & `check_certificate.py`):**
   - Exact rational (`fractions.Fraction`) 40-step closed-loop trajectory producer (`certificate.py`) and committed artifact (`certificate.json`) in `standardWorld` ($b_{\min} = 100, u_{\min} = -20, u_{\max} = 20, d_{\text{worst}} = 5, \alpha = 1/2$) starting at the safety boundary $x_0 = 100$ ($B(x_0) = 0$), exercising boundary slack $0$ and $B(x_{\text{next}}) = 0$ at $t = 0$, rejected proposals overridden by $u_{\text{fallback}} = 5$, and certified proposals passed through unmodified.
   - Standalone verifier (`check_certificate.py`) enforcing duplicate-key rejection (`ERR_DUPLICATE_KEYS`), exact schema key sets (`ERR_EXTRA_OR_MISSING_KEYS`), integer denominator invariants (`ERR_NON_INTEGER`), world, initial-state, and fallback pinning (`ERR_WORLD_PINNED`, `ERR_INITIAL_STATE`, `ERR_FALLBACK_PINNED`), split evaluation vs. negativity checks (`ERR_SLACK_EVAL`/`ERR_NEGATIVE_SLACK`, `ERR_NEXT_BARRIER_EVAL`/`ERR_UNSAFE_NEXT_STATE`), boundary-pinned scenario coverage (`ERR_SCENARIO_COVERAGE`), and 56 negative controls against an independent embedded canonical fixture covering all 31 reachable `ERR_*` codes (all 33 reachable raise sites) and all 43 AST comparison operators in `verify_certificate_payload` and `parse_frac`.
