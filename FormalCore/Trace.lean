import FormalCore.Shield

/-
FormalCore.Trace: finite traces and finite horizons, read through the core's one induction.

The core's loops run over `Nat`-indexed sequences. A case may run its loop over a finite
`List` instead, or assume valid disturbances only before a horizon `T`. This module connects
those loops to the core's one induction, `controlledTrajectory_safe_along`. It proves no
safety by induction of its own: every safety result here is a corollary of
`controlledTrajectory_safe_along` or `controlledTrajectory_safe`. The inductions below only
show that two loops visit the same states, or that a padded sequence is valid.

* `controlledTrajectory_succ` peels the first step off a controlled loop.
* **Finite horizons.** `controlledTrajectory_safe_upTo` takes a controller certified at every
  safe state, and valid disturbances only before step `T`. It concludes safety and
  admissibility up to `T`. It is `controlledTrajectory_safe_along` with the global hypothesis.
* **Triple traces.** Each step carries its own proposal, its own fallback and a disturbance.
  `listTrajectory` lists the states the gate visits. `ValidListTrace` asks that each step's
  fallback is certified at the state it is applied in, and that each disturbance is valid.
  That is weaker than `Viable`: the step's fallback need not be certified anywhere else.
  `traceController` makes the trace a controller certified at every safe state: it falls back
  to a viable `fallback` where the step's own fallback is not certified, and past the end of
  the trace. On a valid trace it agrees with the list loop (`mem_listTrajectory`), so
  `listTrajectory_safe` follows.
* **Pair traces.** Each step carries a proposal and a disturbance, and one fallback policy
  serves every step. `pairTrajectory` lists the states the gate visits, and `pairRun` is the
  state it ends in. `pairController` plays the trace's proposals, then the fallback past the
  end. `pairTrajectory_safe` needs a viable fallback and valid disturbances along the trace.

The padding is a proof device in both list forms. `fallback` past the end of the trace and the
padded disturbance are never executed by the list loop. A non-empty trace is padded with its
own first disturbance, which is valid, and an empty trace visits only its initial state. So
neither list theorem needs `DistNonempty`.

Only `Init` is used. No `sorry`, `native_decide`, or custom axioms.
-/

namespace FormalCore.Shield

variable {σ α δ : Type}

/-- One step of the controlled loop, then the shifted controller and disturbances. -/
theorem controlledTrajectory_succ (S : Spec σ α δ) (κ : Nat → σ → α) (d : Nat → δ) (s0 : σ) :
    ∀ t, controlledTrajectory S κ d s0 (t + 1) =
      controlledTrajectory S (fun t => κ (t + 1)) (fun t => d (t + 1))
        (S.step s0 (κ 0 s0) (d 0)) t := by
  intro t
  induction t with
  | zero => rfl
  | succ k ih => exact congrArg (fun s => S.step s (κ (k + 1) s) (d (k + 1))) ih

/-! ## Finite horizons -/

/-- Finite-horizon form of `controlledTrajectory_safe`: disturbances need only be valid before
    `T`. Then every step up to `T` is safe and executes an admissible action. The case `T = 0`
    needs no valid disturbance at all. -/
theorem controlledTrajectory_safe_upTo (S : Spec σ α δ) (hSound : CertSound S)
    (κ : Nat → σ → α) (hκ : ∀ t s, S.Safe s → S.cert s (κ t s) = true)
    (d : Nat → δ) (s0 : σ) (hSafe0 : S.Safe s0) (T : Nat)
    (hDist : ∀ t, t < T → S.ValidDist (d t)) :
    ∀ t, t ≤ T → S.Safe (controlledTrajectory S κ d s0 t) ∧
      S.Admissible (κ t (controlledTrajectory S κ d s0 t)) := by
  intro t ht
  have hSafe := (controlledTrajectory_safe_along S hSound κ d s0 hSafe0 T
    (fun k _ hs => hκ k _ hs) hDist t ht).1
  exact ⟨hSafe, (hSound _ _ (hκ t _ hSafe)).1⟩

/-! ## Triple traces: `(proposal, fallback, disturbance)` -/

/-- The Simplex gate run over a finite list of `(proposal, fallback, disturbance)` steps. The
    result lists every visited state, the initial one included. -/
def listTrajectory (S : Spec σ α δ) : σ → List (α × α × δ) → List σ
  | s0, [] => [s0]
  | s0, (uProp, uFb, w) :: rest => s0 :: listTrajectory S (S.step s0 (gate S s0 uProp uFb) w) rest

/-- Each step's fallback is certified at the state it is applied in, and each disturbance is
    valid. -/
def ValidListTrace (S : Spec σ α δ) : σ → List (α × α × δ) → Prop
  | _, [] => True
  | s0, (uProp, uFb, w) :: rest =>
    S.cert s0 uFb = true ∧ S.ValidDist w ∧
      ValidListTrace S (S.step s0 (gate S s0 uProp uFb) w) rest

/-- The list loop's gate as a controller. At step `t` it gates the step's proposal against the
    step's fallback, and uses `fallback` only when the step's own fallback is not certified.
    Past the end of the trace it plays `fallback`. -/
def traceController (S : Spec σ α δ) (fallback : σ → α) (tr : List (α × α × δ)) :
    Nat → σ → α :=
  fun t s => match tr[t]? with
    | some e => gate S s e.1 (gate S s e.2.1 (fallback s))
    | none => fallback s

/-- The list loop's disturbances, then `d0` past the end of the trace. -/
def traceDist (d0 : δ) (tr : List (α × α × δ)) : Nat → δ :=
  fun t => match tr[t]? with
    | some e => e.2.2
    | none => d0

/-- With a viable `fallback`, the trace controller is certified at every safe state, whatever
    the trace. -/
theorem traceController_cert (S : Spec σ α δ) (fallback : σ → α)
    (hViable : Viable S fallback) (tr : List (α × α × δ)) :
    ∀ t s, S.Safe s → S.cert s (traceController S fallback tr t s) = true := by
  intro t s hs
  unfold traceController
  split
  · exact gate_cert S s _ _ (gate_cert S s _ _ (hViable s hs))
  · exact hViable s hs

/-- On a valid trace, with a valid `d0`, every disturbance of the trace loop is valid. -/
theorem traceDist_valid (S : Spec σ α δ) (d0 : δ) (hd0 : S.ValidDist d0) (s0 : σ)
    (tr : List (α × α × δ)) (hValid : ValidListTrace S s0 tr) :
    ∀ t, S.ValidDist (traceDist d0 tr t) := by
  induction tr generalizing s0 with
  | nil => exact fun _ => hd0
  | cons e rest ih =>
    obtain ⟨uProp, uFb, w⟩ := e
    obtain ⟨_, hw, hRest⟩ := hValid
    intro t
    cases t with
    | zero => exact hw
    | succ t => exact ih _ hRest t

/-- On a valid trace, every state of the list loop is a state of the controlled loop under
    `traceController`. -/
theorem mem_listTrajectory (S : Spec σ α δ) (fallback : σ → α) (d0 : δ) (s0 : σ)
    (tr : List (α × α × δ)) (hValid : ValidListTrace S s0 tr) :
    ∀ s ∈ listTrajectory S s0 tr,
      ∃ t, s = controlledTrajectory S (traceController S fallback tr) (traceDist d0 tr) s0 t := by
  induction tr generalizing s0 with
  | nil =>
    intro s hs
    change s ∈ [s0] at hs
    exact ⟨0, List.mem_singleton.mp hs⟩
  | cons e rest ih =>
    obtain ⟨uProp, uFb, w⟩ := e
    obtain ⟨hFb, _, hRest⟩ := hValid
    intro s hs
    change s ∈ s0 :: listTrajectory S (S.step s0 (gate S s0 uProp uFb) w) rest at hs
    rcases List.mem_cons.mp hs with h | h
    · exact ⟨0, h⟩
    · obtain ⟨t, ht⟩ := ih _ hRest s h
      refine ⟨t + 1, ?_⟩
      have h0 : traceController S fallback ((uProp, uFb, w) :: rest) 0 s0 =
          gate S s0 uProp uFb := by
        show gate S s0 uProp (gate S s0 uFb (fallback s0)) = gate S s0 uProp uFb
        rw [gate_passes_certified S s0 uFb (fallback s0) hFb]
      rw [controlledTrajectory_succ, h0]
      exact ht

/-- Every state of the list loop is safe, on a valid trace from a safe state. Derived from
    `controlledTrajectory_safe`. The viable `fallback` is a proof device: on a valid trace the
    loop never plays it. -/
theorem listTrajectory_safe (S : Spec σ α δ) (hSound : CertSound S) (fallback : σ → α)
    (hViable : Viable S fallback) (s0 : σ) (tr : List (α × α × δ)) (hInit : S.Safe s0)
    (hValid : ValidListTrace S s0 tr) :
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
    obtain ⟨t, rfl⟩ := mem_listTrajectory S fallback e.2.2 s0 (e :: rest) hValid s hs
    exact (controlledTrajectory_safe S hSound (traceController S fallback (e :: rest))
      (traceController_cert S fallback hViable (e :: rest)) (traceDist e.2.2 (e :: rest))
      (traceDist_valid S e.2.2 hw s0 (e :: rest) hValid) s0 hInit t).1

/-! ## Pair traces: `(proposal, disturbance)` with one fallback policy -/

/-- The Simplex gate run over a finite list of `(proposal, disturbance)` steps, against the
    fallback policy `fallback`. The result lists every visited state, the initial one
    included. -/
def pairTrajectory (S : Spec σ α δ) (fallback : σ → α) : σ → List (α × δ) → List σ
  | s0, [] => [s0]
  | s0, (uProp, w) :: rest =>
    s0 :: pairTrajectory S fallback (S.step s0 (gate S s0 uProp (fallback s0)) w) rest

/-- The state the pair loop ends in. -/
def pairRun (S : Spec σ α δ) (fallback : σ → α) : σ → List (α × δ) → σ
  | s0, [] => s0
  | s0, (uProp, w) :: rest => pairRun S fallback (S.step s0 (gate S s0 uProp (fallback s0)) w) rest

/-- The pair loop's gate as a controller: the trace's proposals, then `fallback` past the end
    of the trace. -/
def pairController (S : Spec σ α δ) (fallback : σ → α) (tr : List (α × δ)) : Nat → σ → α :=
  fun t s => match tr[t]? with
    | some e => gate S s e.1 (fallback s)
    | none => fallback s

/-- The pair loop's disturbances, then `d0` past the end of the trace. -/
def pairDist (d0 : δ) (tr : List (α × δ)) : Nat → δ :=
  fun t => match tr[t]? with
    | some e => e.2
    | none => d0

/-- The final state is one of the visited states. -/
theorem pairRun_mem (S : Spec σ α δ) (fallback : σ → α) (s0 : σ) (tr : List (α × δ)) :
    pairRun S fallback s0 tr ∈ pairTrajectory S fallback s0 tr := by
  induction tr generalizing s0 with
  | nil => exact (List.mem_singleton.mpr rfl : s0 ∈ [s0])
  | cons e rest ih =>
    obtain ⟨uProp, w⟩ := e
    show pairRun S fallback (S.step s0 (gate S s0 uProp (fallback s0)) w) rest ∈
      s0 :: pairTrajectory S fallback (S.step s0 (gate S s0 uProp (fallback s0)) w) rest
    exact List.mem_cons_of_mem _ (ih _)

/-- With a viable `fallback`, the pair controller is certified at every safe state, whatever
    the trace. -/
theorem pairController_cert (S : Spec σ α δ) (fallback : σ → α)
    (hViable : Viable S fallback) (tr : List (α × δ)) :
    ∀ t s, S.Safe s → S.cert s (pairController S fallback tr t s) = true := by
  intro t s hs
  unfold pairController
  split
  · exact gate_cert S s _ _ (hViable s hs)
  · exact hViable s hs

/-- With valid disturbances along the trace and a valid `d0`, every disturbance of the pair
    loop is valid. -/
theorem pairDist_valid (S : Spec σ α δ) (d0 : δ) (hd0 : S.ValidDist d0) (tr : List (α × δ))
    (hDist : ∀ e ∈ tr, S.ValidDist e.2) : ∀ t, S.ValidDist (pairDist d0 tr t) := by
  induction tr with
  | nil => exact fun _ => hd0
  | cons e rest ih =>
    intro t
    cases t with
    | zero => exact hDist e List.mem_cons_self
    | succ t => exact ih (fun e' he' => hDist e' (List.mem_cons_of_mem _ he')) t

/-- Every state of the pair loop is a state of the controlled loop under `pairController`. -/
theorem mem_pairTrajectory (S : Spec σ α δ) (fallback : σ → α) (d0 : δ) (s0 : σ)
    (tr : List (α × δ)) :
    ∀ s ∈ pairTrajectory S fallback s0 tr,
      ∃ t, s = controlledTrajectory S (pairController S fallback tr) (pairDist d0 tr) s0 t := by
  induction tr generalizing s0 with
  | nil =>
    intro s hs
    change s ∈ [s0] at hs
    exact ⟨0, List.mem_singleton.mp hs⟩
  | cons e rest ih =>
    obtain ⟨uProp, w⟩ := e
    intro s hs
    change s ∈ s0 :: pairTrajectory S fallback (S.step s0 (gate S s0 uProp (fallback s0)) w) rest
      at hs
    rcases List.mem_cons.mp hs with h | h
    · exact ⟨0, h⟩
    · obtain ⟨t, ht⟩ := ih _ s h
      refine ⟨t + 1, ?_⟩
      rw [controlledTrajectory_succ]
      exact ht

/-- Every state of the pair loop is safe, from a safe state, with a viable fallback and valid
    disturbances along the trace. Derived from `controlledTrajectory_safe`. -/
theorem pairTrajectory_safe (S : Spec σ α δ) (hSound : CertSound S) (fallback : σ → α)
    (hViable : Viable S fallback) (s0 : σ) (tr : List (α × δ)) (hInit : S.Safe s0)
    (hDist : ∀ e ∈ tr, S.ValidDist e.2) :
    ∀ s ∈ pairTrajectory S fallback s0 tr, S.Safe s := by
  cases tr with
  | nil =>
    intro s hs
    change s ∈ [s0] at hs
    rw [List.mem_singleton.mp hs]
    exact hInit
  | cons e rest =>
    intro s hs
    obtain ⟨t, rfl⟩ := mem_pairTrajectory S fallback e.2 s0 (e :: rest) s hs
    exact (controlledTrajectory_safe S hSound (pairController S fallback (e :: rest))
      (pairController_cert S fallback hViable (e :: rest)) (pairDist e.2 (e :: rest))
      (pairDist_valid S e.2 (hDist e List.mem_cons_self) (e :: rest) hDist) s0 hInit t).1

end FormalCore.Shield
