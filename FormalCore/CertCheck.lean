import FormalCore.Trace

/-
FormalCore.CertCheck: trajectory certificates decided in Lean.

A trajectory certificate records one run of the Simplex gate over a triple trace: the initial
state `s0`, one `(proposal, fallback, disturbance)` step per row, the states the run claims to
visit (`s0` first, the shape of `listTrajectory`), the gate decision it claims at each step, and
the action it claims the gate executed at each step. `TraceCertificate.Holds` says the
certificate is that run:

* `states_eq`: the claimed states are exactly `listTrajectory` from `s0`, so the rows chain, in
  this order, from `s0`;
* `valid`: the trace is valid (`ValidListTrace`). Each step's fallback is certified at the state
  it is applied in, and each disturbance is valid;
* `safe0`: the initial state is safe;
* `passed_eq`: the claimed gate column is `gateColumn`, the certificate's verdict on each
  proposal at the state it was made in;
* `executed_eq`: the claimed executed actions are `execColumn`, the gate's output at each step.

`s0` is a field of the certificate, so `Holds` alone accepts a gate run from any safe state.
`TraceCertificate.HoldsAt S s0 c` pins it: `c.s0 = s0` and `c.Holds S`. A case's certificate
theorem states the pinned form, with `s0` the case's own initial state: a named constant in the
case's module, outside the generated literal, never read from the certificate (ADR 0006,
Rollout 1).

`checkB` and `checkAtB` are the same checks as a `Bool`, given Bool deciders for `ValidDist`
and `Safe`. A case states `checkAtB … = true` about a certificate literal and proves it by
`decide`; `checkAtB_sound` turns that into `HoldsAt`. A permuted and renumbered certificate then
fails to build, unless it is itself the gate's run from the pinned `s0`. For a bad literal,
`decide` proves `checkAtB … = false` by evaluation, whatever the deciders. With deciders that
accept every valid disturbance and every safe state, `not_holdsAt_of_checkAtB_eq_false` turns
that into `¬ HoldsAt`; with a stricter decider, `= false` does not mean `¬ HoldsAt`.

The claimed states are bound, not only the steps, because reversed steps alone can still form a
valid trace from `s0`. A certificate that listed only its steps could be reordered undetected.

**What a certificate theorem built on this proves.** `Holds.states_safe`: given `CertSound`,
every claimed state is safe. No `Viable` fallback is needed: `valid` already certifies each
step's own fallback where it is applied, which is the run-local hypothesis of
`controlledTrajectory_safe_along`. So a case with no viable fallback can use the same
route. `listTrajectory_safe_along` is the list form, a corollary of
`controlledTrajectory_safe_along`. As in `FormalCore.Trace`, this module proves no safety by
induction of its own: its inductions relate each `Bool` check to its `Prop`, align the columns
with `listTrajectory`, and show that the list loop and the controlled loop visit the same states
with the trace controller certified along the run.

**What it does not prove.** It checks exactly what the case's Lean `Spec` states, and nothing
about the Python checker or the physical plant. A check that the case's certificate theorem
 does not state, beside `checkAtB`, stays in the Python checker. The examples below were
found in the checkers of gsai-01 and fusion-01; they are not a complete list:
* where the `Spec` is weaker than the checker, so is the decided certificate. gsai-01's and
  fusion-01's `ValidDist` bound each disturbance from above only, so `Holds` does not give their
  checkers' lower bound `0 ≤ d`;
* `valid` asks only that each step's fallback is certified, not which fallback it is. A case
  that pins its fallback (gsai-01's checker requires `5`, `ERR_FALLBACK_PINNED`) keeps that
  check in the checker or states it in its certificate theorem;
* `Safe` and `cert` need not imply a checker's domain checks. fusion-01's checker rejects any
  state with a component `≤ 0` (`ERR_NONPHYSICAL_STATE`), which its `Safe` does not exclude;
* it binds the steps, the states, the gate column and the executed actions, not the
  certificate's other columns and fields (barrier values, worst-case barriers, slacks, the
  parameter block), nor the row count or scenario coverage the checkers ask for;
* `Holds` does not pin `s0`; `HoldsAt` pins it to the value the case passes;
* that the Lean literal is the committed certificate is for the code that emits it;
* `Holds.states_safe` is only as strong as the case's `CertSound` proof, which it takes as a
  hypothesis, and `checkB` is only as strong as the deciders' soundness proofs.

Only `Init` is used. No `sorry`, `native_decide`, or custom axioms.
-/

namespace FormalCore.Shield

variable {σ α δ : Type}

/-! ## Valid traces as a `Bool` -/

/-- `ValidListTrace` as a `Bool`, given a decider `vd` for `ValidDist`. -/
def validTraceB (S : Spec σ α δ) (vd : δ → Bool) : σ → List (α × α × δ) → Bool
  | _, [] => true
  | s0, (uProp, uFb, w) :: rest =>
    S.cert s0 uFb && vd w && validTraceB S vd (S.step s0 (gate S s0 uProp uFb) w) rest

theorem validTraceB_sound (S : Spec σ α δ) (vd : δ → Bool)
    (hvd : ∀ w, vd w = true → S.ValidDist w) :
    ∀ s0 tr, validTraceB S vd s0 tr = true → ValidListTrace S s0 tr := by
  intro s0 tr
  induction tr generalizing s0 with
  | nil => intro _; trivial
  | cons e rest ih =>
    obtain ⟨uProp, uFb, w⟩ := e
    intro h
    simp only [validTraceB, Bool.and_eq_true] at h
    exact ⟨h.1.1, hvd w h.1.2, ih _ h.2⟩

/-- The converse of `validTraceB_sound`, for a decider that accepts every valid disturbance. -/
theorem validTraceB_complete (S : Spec σ α δ) (vd : δ → Bool)
    (hvd : ∀ w, S.ValidDist w → vd w = true) :
    ∀ s0 tr, ValidListTrace S s0 tr → validTraceB S vd s0 tr = true := by
  intro s0 tr
  induction tr generalizing s0 with
  | nil => intro _; rfl
  | cons e rest ih =>
    obtain ⟨uProp, uFb, w⟩ := e
    intro h
    obtain ⟨hFb, hw, hRest⟩ := h
    simp only [validTraceB, Bool.and_eq_true]
    exact ⟨⟨hFb, hvd w hw⟩, ih _ hRest⟩

/-! ## The gate's columns -/

/-- Whether the gate passed each step's proposal, at the state the step starts in. Entry `i`
    belongs to state `i` of `listTrajectory` (`gateColumn_eq_zipWith`); the list is one shorter,
    since the final state takes no step. -/
def gateColumn (S : Spec σ α δ) : σ → List (α × α × δ) → List Bool
  | _, [] => []
  | s0, (uProp, uFb, w) :: rest =>
    S.cert s0 uProp :: gateColumn S (S.step s0 (gate S s0 uProp uFb) w) rest

theorem gateColumn_eq_zipWith (S : Spec σ α δ) :
    ∀ s0 tr, gateColumn S s0 tr =
      List.zipWith (fun s (e : α × α × δ) => S.cert s e.1) (listTrajectory S s0 tr) tr := by
  intro s0 tr
  induction tr generalizing s0 with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨uProp, uFb, w⟩ := e
    exact congrArg (S.cert s0 uProp :: ·) (ih _)

/-- The action the gate executed at each step, at the state the step starts in: the proposal
    where it is certified, else the step's fallback. Aligned like `gateColumn`
    (`execColumn_eq_zipWith`). -/
def execColumn (S : Spec σ α δ) : σ → List (α × α × δ) → List α
  | _, [] => []
  | s0, (uProp, uFb, w) :: rest =>
    gate S s0 uProp uFb :: execColumn S (S.step s0 (gate S s0 uProp uFb) w) rest

theorem execColumn_eq_zipWith (S : Spec σ α δ) :
    ∀ s0 tr, execColumn S s0 tr =
      List.zipWith (fun s (e : α × α × δ) => gate S s e.1 e.2.1) (listTrajectory S s0 tr) tr := by
  intro s0 tr
  induction tr generalizing s0 with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨uProp, uFb, w⟩ := e
    exact congrArg (gate S s0 uProp uFb :: ·) (ih _)

/-! ## Safety along a valid trace, without `Viable` -/

/-- On a valid trace, the trace controller is certified at every state the controlled loop
    visits before the end of the trace, whatever `fallback` is: there it plays the gate against
    the step's own fallback, which the trace certifies at that state. -/
theorem traceController_cert_along (S : Spec σ α δ) (fallback : σ → α) (d0 : δ) :
    ∀ (tr : List (α × α × δ)) (s0 : σ), ValidListTrace S s0 tr → ∀ t, t < tr.length →
      S.cert (controlledTrajectory S (traceController S fallback tr) (traceDist d0 tr) s0 t)
        (traceController S fallback tr t
          (controlledTrajectory S (traceController S fallback tr) (traceDist d0 tr) s0 t)) =
        true := by
  intro tr
  induction tr with
  | nil => intro _ _ t ht; exact absurd ht (Nat.not_lt_zero t)
  | cons e rest ih =>
    obtain ⟨uProp, uFb, w⟩ := e
    intro s0 hValid t ht
    obtain ⟨hFb, _, hRest⟩ := hValid
    have h0 : traceController S fallback ((uProp, uFb, w) :: rest) 0 s0 =
        gate S s0 uProp uFb := by
      show gate S s0 uProp (gate S s0 uFb (fallback s0)) = gate S s0 uProp uFb
      rw [gate_passes_certified S s0 uFb (fallback s0) hFb]
    cases t with
    | zero =>
      show S.cert s0 (traceController S fallback ((uProp, uFb, w) :: rest) 0 s0) = true
      rw [h0]
      exact gate_cert S s0 uProp uFb hFb
    | succ t =>
      rw [controlledTrajectory_succ, h0]
      exact ih _ hRest t (Nat.lt_of_succ_lt_succ ht)

/-- `mem_listTrajectory`, with the step bounded by the trace's length. -/
theorem mem_listTrajectory_le (S : Spec σ α δ) (fallback : σ → α) (d0 : δ) (s0 : σ)
    (tr : List (α × α × δ)) (hValid : ValidListTrace S s0 tr) :
    ∀ s ∈ listTrajectory S s0 tr, ∃ t, t ≤ tr.length ∧
      s = controlledTrajectory S (traceController S fallback tr) (traceDist d0 tr) s0 t := by
  induction tr generalizing s0 with
  | nil =>
    intro s hs
    change s ∈ [s0] at hs
    exact ⟨0, Nat.zero_le _, List.mem_singleton.mp hs⟩
  | cons e rest ih =>
    obtain ⟨uProp, uFb, w⟩ := e
    obtain ⟨hFb, _, hRest⟩ := hValid
    intro s hs
    change s ∈ s0 :: listTrajectory S (S.step s0 (gate S s0 uProp uFb) w) rest at hs
    rcases List.mem_cons.mp hs with h | h
    · exact ⟨0, Nat.zero_le _, h⟩
    · obtain ⟨t, hle, ht⟩ := ih _ hRest s h
      refine ⟨t + 1, Nat.succ_le_succ hle, ?_⟩
      have h0 : traceController S fallback ((uProp, uFb, w) :: rest) 0 s0 =
          gate S s0 uProp uFb := by
        show gate S s0 uProp (gate S s0 uFb (fallback s0)) = gate S s0 uProp uFb
        rw [gate_passes_certified S s0 uFb (fallback s0) hFb]
      rw [controlledTrajectory_succ, h0]
      exact ht

/-- Every state of the list loop is safe, on a valid trace from a safe state, given only
    `CertSound`. Unlike `listTrajectory_safe`, no fallback need be `Viable`: the trace certifies
    each step's own fallback where it is applied, which is the run-local hypothesis of
    `controlledTrajectory_safe_along` up to the trace's length. The first step's fallback and
    disturbance pad the controlled loop past the end of the trace; the list loop never plays
    them. -/
theorem listTrajectory_safe_along (S : Spec σ α δ) (hSound : CertSound S) (s0 : σ)
    (tr : List (α × α × δ)) (hInit : S.Safe s0) (hValid : ValidListTrace S s0 tr) :
    ∀ s ∈ listTrajectory S s0 tr, S.Safe s := by
  cases tr with
  | nil =>
    intro s hs
    change s ∈ [s0] at hs
    rw [List.mem_singleton.mp hs]
    exact hInit
  | cons e rest =>
    have hw : S.ValidDist e.2.2 := by
      obtain ⟨uProp, uFb, w⟩ := e
      obtain ⟨_, hw, _⟩ := hValid
      exact hw
    intro s hs
    obtain ⟨t, ht, rfl⟩ :=
      mem_listTrajectory_le S (fun _ => e.2.1) e.2.2 s0 (e :: rest) hValid s hs
    exact (controlledTrajectory_safe_along S hSound
      (traceController S (fun _ => e.2.1) (e :: rest)) (traceDist e.2.2 (e :: rest)) s0 hInit
      (e :: rest).length
      (fun k hk _ => traceController_cert_along S (fun _ => e.2.1) e.2.2 (e :: rest) s0
        hValid k hk)
      (fun k _ => traceDist_valid S e.2.2 hw s0 (e :: rest) hValid k) t ht).1

/-! ## Certificates -/

/-- A trajectory certificate: the initial state, the steps, and what the run claims. -/
structure TraceCertificate (σ α δ : Type) where
  s0 : σ
  steps : List (α × α × δ)
  /-- The visited states, `s0` first: one more than `steps`. -/
  states : List σ
  /-- Whether the gate passed each step's proposal: one per step. -/
  passed : List Bool
  /-- The action the gate executed at each step: one per step. -/
  executed : List α

/-- The certificate is the gate's run from `s0`, on a valid trace from a safe state. -/
structure TraceCertificate.Holds (S : Spec σ α δ) (c : TraceCertificate σ α δ) : Prop where
  states_eq : listTrajectory S c.s0 c.steps = c.states
  valid : ValidListTrace S c.s0 c.steps
  safe0 : S.Safe c.s0
  passed_eq : gateColumn S c.s0 c.steps = c.passed
  executed_eq : execColumn S c.s0 c.steps = c.executed

/-- `Holds`, with the run pinned to start at `s0`. This is the form a case's certificate theorem
    states, with `s0` the case's own initial state. -/
structure TraceCertificate.HoldsAt (S : Spec σ α δ) (s0 : σ) (c : TraceCertificate σ α δ) :
    Prop where
  s0_eq : c.s0 = s0
  holds : c.Holds S

/-- `Holds` as a `Bool`, given deciders `vd` for `ValidDist` and `safeB` for `Safe`. -/
def TraceCertificate.checkB [DecidableEq σ] [DecidableEq α] (S : Spec σ α δ) (vd : δ → Bool)
    (safeB : σ → Bool) (c : TraceCertificate σ α δ) : Bool :=
  decide (listTrajectory S c.s0 c.steps = c.states) && validTraceB S vd c.s0 c.steps &&
    safeB c.s0 && decide (gateColumn S c.s0 c.steps = c.passed) &&
    decide (execColumn S c.s0 c.steps = c.executed)

/-- `HoldsAt` as a `Bool`. This is what a case's certificate theorem proves by `decide`. -/
def TraceCertificate.checkAtB [DecidableEq σ] [DecidableEq α] (S : Spec σ α δ)
    (vd : δ → Bool) (safeB : σ → Bool) (s0 : σ) (c : TraceCertificate σ α δ) : Bool :=
  decide (c.s0 = s0) && c.checkB S vd safeB

theorem TraceCertificate.checkB_sound [DecidableEq σ] [DecidableEq α] (S : Spec σ α δ)
    (vd : δ → Bool) (safeB : σ → Bool) (hvd : ∀ w, vd w = true → S.ValidDist w)
    (hsafe : ∀ s, safeB s = true → S.Safe s) (c : TraceCertificate σ α δ)
    (h : c.checkB S vd safeB = true) : c.Holds S := by
  simp only [checkB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hStates, hValid⟩, hSafe0⟩, hPassed⟩, hExec⟩ := h
  exact ⟨hStates, validTraceB_sound S vd hvd _ _ hValid, hsafe _ hSafe0, hPassed, hExec⟩

/-- The converse of `checkB_sound`, for deciders that accept every valid disturbance and every
    safe state. -/
theorem TraceCertificate.checkB_complete [DecidableEq σ] [DecidableEq α] (S : Spec σ α δ)
    (vd : δ → Bool) (safeB : σ → Bool) (hvd : ∀ w, S.ValidDist w → vd w = true)
    (hsafe : ∀ s, S.Safe s → safeB s = true) (c : TraceCertificate σ α δ)
    (h : c.Holds S) : c.checkB S vd safeB = true := by
  simp only [checkB, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨h.states_eq, validTraceB_complete S vd hvd _ _ h.valid⟩, hsafe _ h.safe0⟩,
    h.passed_eq⟩, h.executed_eq⟩

/-- `decide` proves `checkB … = false` for a bad literal by evaluation. With deciders that
    accept every valid disturbance and every safe state, that means the certificate does not
    hold. -/
theorem TraceCertificate.not_holds_of_checkB_eq_false [DecidableEq σ] [DecidableEq α]
    (S : Spec σ α δ) (vd : δ → Bool) (safeB : σ → Bool) (hvd : ∀ w, S.ValidDist w → vd w = true)
    (hsafe : ∀ s, S.Safe s → safeB s = true) (c : TraceCertificate σ α δ)
    (h : c.checkB S vd safeB = false) : ¬ c.Holds S := by
  intro hc
  rw [checkB_complete S vd safeB hvd hsafe c hc] at h
  exact Bool.noConfusion h

theorem TraceCertificate.checkAtB_sound [DecidableEq σ] [DecidableEq α] (S : Spec σ α δ)
    (vd : δ → Bool) (safeB : σ → Bool) (hvd : ∀ w, vd w = true → S.ValidDist w)
    (hsafe : ∀ s, safeB s = true → S.Safe s) (s0 : σ) (c : TraceCertificate σ α δ)
    (h : c.checkAtB S vd safeB s0 = true) : c.HoldsAt S s0 :=
  -- No `simp` here: it would add a generated `checkB.congr_simp` theorem, which the axiom
  -- report would count as an authored one.
  have h' := (Bool.and_eq_true _ _).mp h
  ⟨of_decide_eq_true h'.1, checkB_sound S vd safeB hvd hsafe c h'.2⟩

/-- The converse of `checkAtB_sound`, for deciders that accept every valid disturbance and
    every safe state. -/
theorem TraceCertificate.checkAtB_complete [DecidableEq σ] [DecidableEq α] (S : Spec σ α δ)
    (vd : δ → Bool) (safeB : σ → Bool) (hvd : ∀ w, S.ValidDist w → vd w = true)
    (hsafe : ∀ s, S.Safe s → safeB s = true) (s0 : σ) (c : TraceCertificate σ α δ)
    (h : c.HoldsAt S s0) : c.checkAtB S vd safeB s0 = true :=
  (Bool.and_eq_true _ _).mpr
    ⟨decide_eq_true h.s0_eq, checkB_complete S vd safeB hvd hsafe c h.holds⟩

/-- `not_holds_of_checkB_eq_false` for the pinned form. -/
theorem TraceCertificate.not_holdsAt_of_checkAtB_eq_false [DecidableEq σ] [DecidableEq α]
    (S : Spec σ α δ) (vd : δ → Bool) (safeB : σ → Bool) (hvd : ∀ w, S.ValidDist w → vd w = true)
    (hsafe : ∀ s, S.Safe s → safeB s = true) (s0 : σ) (c : TraceCertificate σ α δ)
    (h : c.checkAtB S vd safeB s0 = false) : ¬ c.HoldsAt S s0 := by
  intro hc
  rw [checkAtB_complete S vd safeB hvd hsafe s0 c hc] at h
  exact Bool.noConfusion h

/-! ## What a certificate proves -/

/-- Every claimed state is safe, given only a sound certificate. -/
theorem TraceCertificate.Holds.states_safe {S : Spec σ α δ} {c : TraceCertificate σ α δ}
    (h : c.Holds S) (hSound : CertSound S) : ∀ s ∈ c.states, S.Safe s := by
  rw [← h.states_eq]
  exact listTrajectory_safe_along S hSound c.s0 c.steps h.safe0 h.valid

theorem TraceCertificate.Holds.states_safe_of_certified {S : Spec σ α δ}
    {c : TraceCertificate σ α δ} {fallback : σ → α} (h : c.Holds S)
    (hC : Certified S fallback) : ∀ s ∈ c.states, S.Safe s :=
  h.states_safe hC.sound

end FormalCore.Shield
