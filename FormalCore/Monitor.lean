import FormalCore.CertCheck

/-
FormalCore.Monitor: a runtime check that the model explains what the plant did.

The core's safety theorems assume that every disturbance is valid (`hDist`), or that the true
plant's mismatch is absorbed by the envelope (`MismatchAbsorbed`). Nothing checks either
assumption at runtime. This module states the check. For one observed transition `(s, a, s')`,
the state, the executed action and the next state, `Explained S s a s'` says that some valid
disturbance takes `s` to `s'` under `a`. A `Bool` decider for it is the monitor, which fires
when the decider returns `false`.

* **Deciders.** `explainOfRecover` inverts the step: `recover s a s'` names the one disturbance
  that could have produced `s'`. `explainOfList` tries every disturbance in a list. Each has a
  soundness theorem (`ExplainSound`) and a completeness theorem (`ExplainComplete`).
  Completeness is what rules out false alarms: a complete decider never fires on a transition
  the model explains. The completeness theorem for `explainOfRecover` assumes `recover` is a
  left inverse of the step on valid disturbances, and the one for `explainOfList` assumes the
  list holds every valid disturbance. Both conditions are sufficient, not necessary.
* **No missed failures.** `explainB_false_of_unsafe`: from a safe state under a certified
  action, a sound decider fires on every unsafe next state. This is the contrapositive of
  `CertSound`. In the other direction, `explained_of_mismatchAbsorbed`: a true plant that
  satisfies `MismatchAbsorbed` makes only explained transitions on a gated step, so a complete
  decider never fires on them (`explainB_true_of_mismatchAbsorbed`).
* **Early warning.** `EarlyWarning S` says the monitor can fire while every state is still safe:
  a disturbance outside the envelope that the safety margin absorbed, or plant dynamics that
  depart from the model step. `EarlyWarning.fires`: a sound decider fires at the witness. Like
  `Permissive`, it is a non-vacuity check: the witness state may be unreachable, so it says
  nothing about any particular run. Conversely, if `¬ EarlyWarning S`, a complete decider fires
  on a gated step only at an unsafe next state (`not_safe_of_fires_of_not_earlyWarning`). Then a
  sound and complete decider's one-step verdict on a gated step is exactly a `Safe` check on the
  next state. That concerns one-step verdicts only; log certificates (below) need no early
  warning.
* **Logs.** A log row is `(proposal, fallback, observed next state)`; a log records no
  disturbance. `ExplainedLog` is `ValidListTrace` with each disturbance replaced by the
  observation it must explain, and `explainedLogB` is its `Bool` form. A `false` verdict means
  a transition the model does not explain, or a row whose fallback is not certified, which is a
  gate fault. The verdict does not say which. With a complete decider, a `false` verdict means
  the log is not explained (`not_explainedLog_of_explainedLogB_eq_false`).
  `ExplainedLog.exists_trace` turns an explained log
  into a valid triple trace with the same proposals, fallbacks, states and columns, so an
  explained log is a model run.
* **Log certificates.** `LogCertificate` mirrors `TraceCertificate`, with rows in place of steps.
  `Holds.toTrace` gives a `TraceCertificate` that `Holds`, with the same initial state, states,
  gate column and executed actions, so ADR 0006's payoff applies, and `Holds.states_safe`
  follows from `TraceCertificate.Holds.states_safe`. `checkB` and `checkAtB` are the `Bool`
  forms a case proves by `decide`; as in `FormalCore.CertCheck`, `= false` means `¬ HoldsAt`
  only for complete deciders (`not_holdsAt_of_checkAtB_eq_false`).

Everything is stated over finite lists. From `∀ t, ∃ d, …`, a `Nat`-indexed disturbance
sequence needs `Classical.choice`; over a list, the same existence follows by list induction
with no axiom. As in `FormalCore.Trace` and `FormalCore.CertCheck`, this module proves no safety
by induction of its own: its inductions relate each `Bool` check to its `Prop` and build the
trace that `exists_trace` returns.

**What it does not cover.**
* The monitor reads the true state exactly, as the core gate does. It does not cover sensor
  error. Combining it with `FormalCore.Bridge`'s pessimistic readings is future work.
* It detects a violating step after the step happens, and cannot prevent it. It warns before any
  state is unsafe only when the margin absorbs the violation.
* It checks one step at a time. It says nothing about whether the sequence of recovered
  disturbances is plausible over time.
* Where `ValidDist` is one-sided (gsai-01, fusion-01), `Explained` accepts disturbances
  the Python checkers reject, as `FormalCore.CertCheck` notes for certificates.
* There is no mode switch to a more conservative `Spec` when the monitor fires, and no Python
  monitor.
* `checkB` is only as strong as the deciders' soundness proofs. A decider that is not complete
  may fire on transitions the model explains.

Only `Init` is used. No `sorry`, `native_decide`, or custom axioms.
-/

namespace FormalCore.Shield

variable {σ α δ : Type}

/-! ## Explained transitions -/

/-- The observed transition `s → s'` under the executed action `a` is one the model can make:
    some valid disturbance takes `s` to `s'`. -/
def Explained (S : Spec σ α δ) (s : σ) (a : α) (s' : σ) : Prop :=
  ∃ d, S.ValidDist d ∧ S.step s a d = s'

/-- A `Bool` decider `e` accepts only explained transitions. -/
def ExplainSound (S : Spec σ α δ) (e : σ → α → σ → Bool) : Prop :=
  ∀ s a s', e s a s' = true → Explained S s a s'

/-- A `Bool` decider `e` accepts every explained transition. With a complete decider the
    monitor never fires on a transition the model explains. -/
def ExplainComplete (S : Spec σ α δ) (e : σ → α → σ → Bool) : Prop :=
  ∀ s a s', Explained S s a s' → e s a s' = true

/-! ## Deciders -/

/-- A decider for a step that can be inverted: `recover s a s'` names the one disturbance that
    could have produced `s'`, and the decider checks that it is valid and does produce `s'`. -/
def explainOfRecover [DecidableEq σ] (S : Spec σ α δ) (vd : δ → Bool)
    (recover : σ → α → σ → δ) : σ → α → σ → Bool :=
  fun s a s' => vd (recover s a s') && decide (S.step s a (recover s a s') = s')

theorem explainOfRecover_sound [DecidableEq σ] (S : Spec σ α δ) (vd : δ → Bool)
    (recover : σ → α → σ → δ) (hvd : ∀ w, vd w = true → S.ValidDist w) :
    ExplainSound S (explainOfRecover S vd recover) := by
  intro s a s' h
  have h' := (Bool.and_eq_true _ _).mp h
  exact ⟨recover s a s', hvd _ h'.1, of_decide_eq_true h'.2⟩

/-- Completeness, assuming `recover` is a left inverse of the step on valid disturbances. The
    condition is sufficient, not necessary: a `recover` that names, for each explained `s'`,
    some valid disturbance producing it is complete too, even where the step is not injective.
    A `recover` that names a disturbance that is invalid or does not produce `s'` makes the
    monitor fire on a transition the model explains. -/
theorem explainOfRecover_complete [DecidableEq σ] (S : Spec σ α δ) (vd : δ → Bool)
    (recover : σ → α → σ → δ) (hvd : ∀ w, S.ValidDist w → vd w = true)
    (hinv : ∀ s a d, S.ValidDist d → recover s a (S.step s a d) = d) :
    ExplainComplete S (explainOfRecover S vd recover) := by
  intro s a s' he
  obtain ⟨d, hd, rfl⟩ := he
  show (vd (recover s a (S.step s a d)) &&
    decide (S.step s a (recover s a (S.step s a d)) = S.step s a d)) = true
  rw [hinv s a d hd]
  exact (Bool.and_eq_true _ _).mpr ⟨hvd d hd, decide_eq_true rfl⟩

/-- A decider by enumeration: some disturbance in `ds` is valid and produces `s'`. -/
def explainOfList [DecidableEq σ] (S : Spec σ α δ) (vd : δ → Bool) (ds : List δ) :
    σ → α → σ → Bool :=
  fun s a s' => ds.any fun d => vd d && decide (S.step s a d = s')

theorem explainOfList_sound [DecidableEq σ] (S : Spec σ α δ) (vd : δ → Bool) (ds : List δ)
    (hvd : ∀ w, vd w = true → S.ValidDist w) : ExplainSound S (explainOfList S vd ds) := by
  intro s a s' h
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
  have hd' := (Bool.and_eq_true _ _).mp hd
  exact ⟨d, hvd d hd'.1, of_decide_eq_true hd'.2⟩

/-- Completeness, assuming `ds` lists every valid disturbance. The condition is sufficient, not
    necessary: it is enough that `ds` holds, for each explained transition, some valid
    disturbance that produces it. -/
theorem explainOfList_complete [DecidableEq σ] (S : Spec σ α δ) (vd : δ → Bool) (ds : List δ)
    (hvd : ∀ w, S.ValidDist w → vd w = true) (hds : ∀ d, S.ValidDist d → d ∈ ds) :
    ExplainComplete S (explainOfList S vd ds) := by
  intro s a s' he
  obtain ⟨d, hd, heq⟩ := he
  exact List.any_eq_true.mpr
    ⟨d, hds d hd, (Bool.and_eq_true _ _).mpr ⟨hvd d hd, decide_eq_true heq⟩⟩

/-! ## One-step facts -/

/-- A model transition under a valid disturbance is explained. -/
theorem explained_step (S : Spec σ α δ) {d : δ} (hd : S.ValidDist d) (s : σ) (a : α) :
    Explained S s a (S.step s a d) :=
  ⟨d, hd, rfl⟩

/-- From a safe state under a certified action, an explained next state is safe. -/
theorem explained_safe (S : Spec σ α δ) (hSound : CertSound S) {s : σ} {a : α} {s' : σ}
    (hs : S.Safe s) (hc : S.cert s a = true) (he : Explained S s a s') : S.Safe s' := by
  obtain ⟨d, hd, rfl⟩ := he
  exact (hSound s a hc).2 hs d hd

/-- The contrapositive of `explained_safe`: an unsafe next state, reached from a safe state
    under a certified action, is not explained. -/
theorem unexplained_of_unsafe (S : Spec σ α δ) (hSound : CertSound S) {s : σ} {a : α}
    {s' : σ} (hs : S.Safe s) (hc : S.cert s a = true) (hu : ¬ S.Safe s') :
    ¬ Explained S s a s' :=
  fun he => hu (explained_safe S hSound hs hc he)

/-- The monitor fires on every unsafe next state reached from a safe state under a certified
    action, for any sound decider. -/
theorem explainB_false_of_unsafe (S : Spec σ α δ) (e : σ → α → σ → Bool)
    (hE : ExplainSound S e) (hSound : CertSound S) {s : σ} {a : α} {s' : σ}
    (hs : S.Safe s) (hc : S.cert s a = true) (hu : ¬ S.Safe s') : e s a s' = false := by
  cases h : e s a s'
  · rfl
  · exact absurd (hE s a s' h) (unexplained_of_unsafe S hSound hs hc hu)

/-- A true plant whose mismatch the envelope absorbs makes only explained transitions on a
    gated step: from a safe state, under a certified action. -/
theorem explained_of_mismatchAbsorbed (S : Spec σ α δ) (trueStep : σ → α → δ → σ)
    (TrueDist : δ → Prop) (hAbs : MismatchAbsorbed S trueStep TrueDist) {s : σ} {a : α}
    {d : δ} (hs : S.Safe s) (hc : S.cert s a = true) (hd : TrueDist d) :
    Explained S s a (trueStep s a d) := by
  obtain ⟨d', hd', heq⟩ := hAbs s a d hs hc hd
  exact ⟨d', hd', heq.symm⟩

/-- With a complete decider, such a plant never trips the monitor on a gated step. -/
theorem explainB_true_of_mismatchAbsorbed (S : Spec σ α δ) (e : σ → α → σ → Bool)
    (hE : ExplainComplete S e) (trueStep : σ → α → δ → σ) (TrueDist : δ → Prop)
    (hAbs : MismatchAbsorbed S trueStep TrueDist) {s : σ} {a : α} {d : δ} (hs : S.Safe s)
    (hc : S.cert s a = true) (hd : TrueDist d) : e s a (trueStep s a d) = true :=
  hE _ _ _ (explained_of_mismatchAbsorbed S trueStep TrueDist hAbs hs hc hd)

/-! ## Early warning -/

/-- Some safe state, under a certified action, has a safe next state the model does not
    explain: a disturbance outside the envelope that the margin absorbed, or plant dynamics that
    depart from the model step. There a sound monitor fires (`EarlyWarning.fires`) while a `Safe`
    check on states sees nothing wrong. Like `Permissive`, this is a non-vacuity check on the
    monitor: the witness state may be unreachable, so it says nothing about any particular run.
    It separates the monitor from a `Safe` check; it does not imply `DistNonempty`, so it does
    not show that the model admits any transition. -/
def EarlyWarning (S : Spec σ α δ) : Prop :=
  ∃ s a s', S.Safe s ∧ S.cert s a = true ∧ S.Safe s' ∧ ¬ Explained S s a s'

/-- With early warning, the decider that accepts everything is not sound. This uses only the
    unexplained transition of the witness, not its safety; `EarlyWarning.fires` is the statement
    about `Safe`. -/
theorem EarlyWarning.not_sound_const_true {S : Spec σ α δ} (h : EarlyWarning S) :
    ¬ ExplainSound S (fun _ _ _ => true) := by
  intro hE
  obtain ⟨s, a, s', _, _, _, hne⟩ := h
  exact hne (hE s a s' rfl)

/-- A sound monitor fires at the early-warning witness: a gated step from a safe state to a safe
    next state. -/
theorem EarlyWarning.fires {S : Spec σ α δ} {e : σ → α → σ → Bool} (hE : ExplainSound S e)
    (h : EarlyWarning S) :
    ∃ s a s', S.Safe s ∧ S.cert s a = true ∧ S.Safe s' ∧ e s a s' = false := by
  obtain ⟨s, a, s', hs, hc, hs', hne⟩ := h
  refine ⟨s, a, s', hs, hc, hs', ?_⟩
  cases hb : e s a s'
  · rfl
  · exact absurd (hE s a s' hb) hne

/-- Without early warning, a complete monitor fires on a gated step only at an unsafe next
    state. With `explainB_false_of_unsafe`, a sound and complete monitor's one-step verdict on a
    gated step is then exactly a `Safe` check on the next state. This concerns one-step verdicts
    only: `LogCertificate.Holds.toTrace` does not need early warning. -/
theorem not_safe_of_fires_of_not_earlyWarning (S : Spec σ α δ) (e : σ → α → σ → Bool)
    (hE : ExplainComplete S e) (hN : ¬ EarlyWarning S) {s : σ} {a : α} {s' : σ}
    (hs : S.Safe s) (hc : S.cert s a = true) (hf : e s a s' = false) : ¬ S.Safe s' :=
  fun hs' => hN ⟨s, a, s', hs, hc, hs', fun he =>
    Bool.noConfusion ((hE s a s' he).symm.trans hf)⟩

/-! ## Logs

A log row is `(proposal, fallback, observed next state)`. A log records what a run proposed,
which fallback it carried and where the plant went, but no disturbance. -/

/-- The states a log visits: `s0`, then each row's observed next state. This is the shape of
    `listTrajectory`. -/
def logStates : σ → List (α × α × σ) → List σ
  | s0, [] => [s0]
  | s0, (_, _, s') :: rest => s0 :: logStates s' rest

/-- Each row's fallback is certified at the state it is applied in, and the model explains the
    row's observed next state under the gate's output. This is `ValidListTrace` with each
    disturbance replaced by the observation it must explain. -/
def ExplainedLog (S : Spec σ α δ) : σ → List (α × α × σ) → Prop
  | _, [] => True
  | s, (uProp, uFb, s') :: rest =>
    S.cert s uFb = true ∧ Explained S s (gate S s uProp uFb) s' ∧ ExplainedLog S s' rest

/-- `ExplainedLog` as a `Bool`, given a decider `e` for `Explained`. A `false` verdict means a
    transition the model does not explain, or a row whose fallback is not certified: a gate
    fault. -/
def explainedLogB (S : Spec σ α δ) (e : σ → α → σ → Bool) : σ → List (α × α × σ) → Bool
  | _, [] => true
  | s, (uProp, uFb, s') :: rest =>
    S.cert s uFb && e s (gate S s uProp uFb) s' && explainedLogB S e s' rest

theorem explainedLogB_sound (S : Spec σ α δ) (e : σ → α → σ → Bool) (hE : ExplainSound S e) :
    ∀ s0 rows, explainedLogB S e s0 rows = true → ExplainedLog S s0 rows := by
  intro s0 rows
  induction rows generalizing s0 with
  | nil => intro _; trivial
  | cons r rest ih =>
    obtain ⟨uProp, uFb, s'⟩ := r
    intro h
    have h' := (Bool.and_eq_true _ _).mp h
    have h'' := (Bool.and_eq_true _ _).mp h'.1
    exact ⟨h''.1, hE _ _ _ h''.2, ih _ h'.2⟩

/-- The converse of `explainedLogB_sound`, for a decider that accepts every explained
    transition. -/
theorem explainedLogB_complete (S : Spec σ α δ) (e : σ → α → σ → Bool)
    (hE : ExplainComplete S e) :
    ∀ s0 rows, ExplainedLog S s0 rows → explainedLogB S e s0 rows = true := by
  intro s0 rows
  induction rows generalizing s0 with
  | nil => intro _; rfl
  | cons r rest ih =>
    obtain ⟨uProp, uFb, s'⟩ := r
    intro h
    obtain ⟨hFb, he, hRest⟩ := h
    exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨hFb, hE _ _ _ he⟩, ih _ hRest⟩

/-- `decide` proves `explainedLogB … = false` for a bad log by evaluation. With a complete
    decider, that means the log is not explained. -/
theorem not_explainedLog_of_explainedLogB_eq_false (S : Spec σ α δ) (e : σ → α → σ → Bool)
    (hE : ExplainComplete S e) (s0 : σ) (rows : List (α × α × σ))
    (h : explainedLogB S e s0 rows = false) : ¬ ExplainedLog S s0 rows := by
  intro hl
  rw [explainedLogB_complete S e hE s0 rows hl] at h
  exact Bool.noConfusion h

/-- Whether the gate passed each row's proposal, at the state the row starts in. Aligned like
    `gateColumn`. -/
def logGateColumn (S : Spec σ α δ) : σ → List (α × α × σ) → List Bool
  | _, [] => []
  | s, (uProp, _, s') :: rest => S.cert s uProp :: logGateColumn S s' rest

/-- The action the gate executed at each row, at the state the row starts in. Aligned like
    `execColumn`. -/
def logExecColumn (S : Spec σ α δ) : σ → List (α × α × σ) → List α
  | _, [] => []
  | s, (uProp, uFb, s') :: rest => gate S s uProp uFb :: logExecColumn S s' rest

/-- An explained log is a model run: some valid triple trace, with the log's proposals and
    fallbacks, visits the log's states and has the log's gate and executed columns. Each
    disturbance is taken out of one row's `Explained`. The goal is a `Prop` and the log is a
    finite list, so this needs no `Classical.choice`; a `Nat`-indexed disturbance sequence
    would. -/
theorem ExplainedLog.exists_trace (S : Spec σ α δ) :
    ∀ s0 rows, ExplainedLog S s0 rows →
      ∃ tr : List (α × α × δ),
        tr.map (fun e => (e.1, e.2.1)) = rows.map (fun r => (r.1, r.2.1)) ∧
        ValidListTrace S s0 tr ∧ listTrajectory S s0 tr = logStates s0 rows ∧
        gateColumn S s0 tr = logGateColumn S s0 rows ∧
        execColumn S s0 tr = logExecColumn S s0 rows := by
  intro s0 rows
  induction rows generalizing s0 with
  | nil => intro _; exact ⟨[], rfl, trivial, rfl, rfl, rfl⟩
  | cons r rest ih =>
    obtain ⟨uProp, uFb, s'⟩ := r
    intro h
    obtain ⟨hFb, ⟨d, hd, rfl⟩, hRest⟩ := h
    obtain ⟨tr, hMap, hValid, hStates, hGate, hExec⟩ := ih _ hRest
    exact ⟨(uProp, uFb, d) :: tr, congrArg ((uProp, uFb) :: ·) hMap, ⟨hFb, hd, hValid⟩,
      congrArg (s0 :: ·) hStates, congrArg (S.cert s0 uProp :: ·) hGate,
      congrArg (gate S s0 uProp uFb :: ·) hExec⟩

/-- Every state of an explained log from a safe state is safe, given only a sound certificate.
    It goes through `exists_trace` and `listTrajectory_safe_along`, with no induction of its
    own. -/
theorem ExplainedLog.states_safe (S : Spec σ α δ) (hSound : CertSound S) {s0 : σ}
    {rows : List (α × α × σ)} (hInit : S.Safe s0) (h : ExplainedLog S s0 rows) :
    ∀ s ∈ logStates s0 rows, S.Safe s := by
  obtain ⟨tr, _, hValid, hStates, _, _⟩ := ExplainedLog.exists_trace S s0 rows h
  rw [← hStates]
  exact listTrajectory_safe_along S hSound s0 tr hInit hValid

/-! ## Log certificates -/

/-- A log certificate: the initial state, the log, and what the run claims. Unlike a
    `TraceCertificate`, it carries no disturbances and no states beyond the rows' observations. -/
structure LogCertificate (σ α : Type) where
  s0 : σ
  rows : List (α × α × σ)
  /-- Whether the gate passed each row's proposal: one per row. -/
  passed : List Bool
  /-- The action the gate executed at each row: one per row. -/
  executed : List α

/-- The certificate is an explained log from a safe state, with the gate's columns. -/
structure LogCertificate.Holds (S : Spec σ α δ) (c : LogCertificate σ α) : Prop where
  explained : ExplainedLog S c.s0 c.rows
  safe0 : S.Safe c.s0
  passed_eq : logGateColumn S c.s0 c.rows = c.passed
  executed_eq : logExecColumn S c.s0 c.rows = c.executed

/-- `Holds`, with the log pinned to start at `s0`. -/
structure LogCertificate.HoldsAt (S : Spec σ α δ) (s0 : σ) (c : LogCertificate σ α) : Prop where
  s0_eq : c.s0 = s0
  holds : c.Holds S

/-- `Holds` as a `Bool`, given a decider `e` for `Explained` and `safeB` for `Safe`. -/
def LogCertificate.checkB [DecidableEq α] (S : Spec σ α δ) (e : σ → α → σ → Bool)
    (safeB : σ → Bool) (c : LogCertificate σ α) : Bool :=
  explainedLogB S e c.s0 c.rows && safeB c.s0 &&
    decide (logGateColumn S c.s0 c.rows = c.passed) &&
    decide (logExecColumn S c.s0 c.rows = c.executed)

/-- `HoldsAt` as a `Bool`. This is what a case proves by `decide` about a log literal. -/
def LogCertificate.checkAtB [DecidableEq σ] [DecidableEq α] (S : Spec σ α δ)
    (e : σ → α → σ → Bool) (safeB : σ → Bool) (s0 : σ) (c : LogCertificate σ α) : Bool :=
  decide (c.s0 = s0) && c.checkB S e safeB

theorem LogCertificate.checkB_sound [DecidableEq α] (S : Spec σ α δ) (e : σ → α → σ → Bool)
    (safeB : σ → Bool) (hE : ExplainSound S e) (hsafe : ∀ s, safeB s = true → S.Safe s)
    (c : LogCertificate σ α) (h : c.checkB S e safeB = true) : c.Holds S :=
  -- No `simp` in this section: it can add a generated `congr_simp` theorem, which the axiom
  -- report would count as an authored one (see `TraceCertificate.checkAtB_sound`).
  have h1 := (Bool.and_eq_true _ _).mp h
  have h2 := (Bool.and_eq_true _ _).mp h1.1
  have h3 := (Bool.and_eq_true _ _).mp h2.1
  ⟨explainedLogB_sound S e hE _ _ h3.1, hsafe _ h3.2, of_decide_eq_true h2.2,
    of_decide_eq_true h1.2⟩

/-- The converse of `checkB_sound`, for deciders that accept every explained transition and
    every safe state. -/
theorem LogCertificate.checkB_complete [DecidableEq α] (S : Spec σ α δ)
    (e : σ → α → σ → Bool) (safeB : σ → Bool) (hE : ExplainComplete S e)
    (hsafe : ∀ s, S.Safe s → safeB s = true) (c : LogCertificate σ α) (h : c.Holds S) :
    c.checkB S e safeB = true :=
  (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
    ⟨explainedLogB_complete S e hE _ _ h.explained, hsafe _ h.safe0⟩,
    decide_eq_true h.passed_eq⟩, decide_eq_true h.executed_eq⟩

theorem LogCertificate.checkAtB_sound [DecidableEq σ] [DecidableEq α] (S : Spec σ α δ)
    (e : σ → α → σ → Bool) (safeB : σ → Bool) (hE : ExplainSound S e)
    (hsafe : ∀ s, safeB s = true → S.Safe s) (s0 : σ) (c : LogCertificate σ α)
    (h : c.checkAtB S e safeB s0 = true) : c.HoldsAt S s0 :=
  have h' := (Bool.and_eq_true _ _).mp h
  ⟨of_decide_eq_true h'.1, checkB_sound S e safeB hE hsafe c h'.2⟩

/-- The converse of `checkAtB_sound`, for deciders that accept every explained transition and
    every safe state. -/
theorem LogCertificate.checkAtB_complete [DecidableEq σ] [DecidableEq α] (S : Spec σ α δ)
    (e : σ → α → σ → Bool) (safeB : σ → Bool) (hE : ExplainComplete S e)
    (hsafe : ∀ s, S.Safe s → safeB s = true) (s0 : σ) (c : LogCertificate σ α)
    (h : c.HoldsAt S s0) : c.checkAtB S e safeB s0 = true :=
  (Bool.and_eq_true _ _).mpr
    ⟨decide_eq_true h.s0_eq, checkB_complete S e safeB hE hsafe c h.holds⟩

/-- `decide` proves `checkB … = false` for a bad literal by evaluation. With deciders that
    accept every explained transition and every safe state, that means the certificate does not
    hold. -/
theorem LogCertificate.not_holds_of_checkB_eq_false [DecidableEq α] (S : Spec σ α δ)
    (e : σ → α → σ → Bool) (safeB : σ → Bool) (hE : ExplainComplete S e)
    (hsafe : ∀ s, S.Safe s → safeB s = true) (c : LogCertificate σ α)
    (h : c.checkB S e safeB = false) : ¬ c.Holds S := by
  intro hc
  rw [checkB_complete S e safeB hE hsafe c hc] at h
  exact Bool.noConfusion h

/-- `not_holds_of_checkB_eq_false` for the pinned form. -/
theorem LogCertificate.not_holdsAt_of_checkAtB_eq_false [DecidableEq σ] [DecidableEq α]
    (S : Spec σ α δ) (e : σ → α → σ → Bool) (safeB : σ → Bool) (hE : ExplainComplete S e)
    (hsafe : ∀ s, S.Safe s → safeB s = true) (s0 : σ) (c : LogCertificate σ α)
    (h : c.checkAtB S e safeB s0 = false) : ¬ c.HoldsAt S s0 := by
  intro hc
  rw [checkAtB_complete S e safeB hE hsafe s0 c hc] at h
  exact Bool.noConfusion h

/-! ## What a log certificate proves -/

/-- A log certificate that holds is a trajectory certificate that holds, for the same initial
    state, states and columns, so ADR 0006's results apply to it. -/
theorem LogCertificate.Holds.toTrace {S : Spec σ α δ} {c : LogCertificate σ α} (h : c.Holds S) :
    ∃ t : TraceCertificate σ α δ, t.Holds S ∧ t.s0 = c.s0 ∧ t.states = logStates c.s0 c.rows ∧
      t.passed = c.passed ∧ t.executed = c.executed := by
  obtain ⟨tr, _, hValid, hStates, hGate, hExec⟩ :=
    ExplainedLog.exists_trace S c.s0 c.rows h.explained
  exact ⟨⟨c.s0, tr, logStates c.s0 c.rows, c.passed, c.executed⟩,
    ⟨hStates, hValid, h.safe0, hGate.trans h.passed_eq, hExec.trans h.executed_eq⟩,
    rfl, rfl, rfl, rfl⟩

/-- Every state of the log is safe, given only a sound certificate. -/
theorem LogCertificate.Holds.states_safe {S : Spec σ α δ} {c : LogCertificate σ α}
    (h : c.Holds S) (hSound : CertSound S) : ∀ s ∈ logStates c.s0 c.rows, S.Safe s := by
  obtain ⟨t, ht, _, hStates, _, _⟩ := h.toTrace
  rw [← hStates]
  exact ht.states_safe hSound

end FormalCore.Shield
