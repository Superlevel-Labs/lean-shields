import FormalCore.Shield

/-
FormalCore.Bridge: when the gate may decide on a reading of the state instead of the state.

The core's gate reads the true state. A runtime gate reads telemetry: an interval around each
input, which an interval bridge rounds outward to integers. This module states when a
decision made on such a reading is conservative for the true state, so that the true closed loop
stays safe.

* **Monotone barriers.** A case splits its safe set and its certificate into barriers indexed by
  `ι` (`MonotoneBarriers`). Each barrier `i` has a pessimism order: `Pess i r s` says the reading
  `r` is at least as pessimistic as the true state `s` for barrier `i`. A barrier that rises with
  an input (a margin) needs that input rounded down; one that falls with it (a load or a
  disturbance) needs it rounded up. The case proves that barrier `i`'s safety predicate and its
  certificate are monotone along `Pess i`: if they pass at the reading, they pass at the true
  state. Each order must be reflexive (`pess_refl`), so an exact reading is always allowed and an
  empty order cannot discharge the structure vacuously. Equality is then the smallest order a case
  can choose, and it admits exact readings only. Which roundings a case's order admits is the
  case's own claim; that the bridge's rounding lands inside it is a separate obligation, the run
  theorems' `hObs`.
* **Corners.** One input can enter two barriers with opposite signs. Then rounding it either way
  is optimistic for one of them, and no single reading is pessimistic for every barrier unless
  that input is read exactly. fusion-01's plasma current raises its Greenwald and beta barriers
  and lowers its q95 barrier. So each barrier is checked at its own corner of the interval box,
  `r i`, and `cert_of_corners` and `safe_of_corners` combine the barriers. When every input enters
  every barrier with one sign, the corners can coincide: `cert_of_reading`, `safe_of_reading`.
* **Steps and runs.** `step_safe_of_corners` takes one step on corners, and `gate_on_reading_step`
  one step of the gate on a reading. `controlledTrajectory_safe_of_corners` covers a run under any
  controller whose action, at each safe state the run visits, passes each barrier's certificate at
  that barrier's corner or is certified at the true state. A gate that checks the proposal at the
  corners is one, if its fallback is certified at the true state whenever the gate executes it.
  The single-reading Simplex gate is `observedTrajectory`, covered by
  `observedTrajectory_safe_along`. Both run theorems follow from `controlledTrajectory_safe_along`,
  so the induction is still the core's one. Their hypotheses are run-local: they concern only the
  states one run visits before a horizon `T`.
* **The fallback.** The gate does not check its fallback; it executes it when the proposal fails
  at the reading. `observedTrajectory_safe_along` assumes that the fallback the gate computes is
  certified at the true state at every safe state the run visits, including steps where the
  proposal passes and the fallback is not executed; `gate_on_reading_step` assumes it for its one
  step, whether or not the gate executes it. That is what soundness needs when nothing is assumed
  about the proposal. It is not the strictly minimal per-step form, which asks only that the
  executed action be certified at the true state, and these theorems do not take that form. The
  core's `controlledTrajectory_safe_along` takes it, and `controlledTrajectory_safe_of_corners` a
  corner version of it: with the gate as the controller and the reading as every barrier's corner,
  it needs the fallback certified at the true state only at the steps where the gate executes it.
  `Viable` gives the gate theorems' hypothesis whenever the fallback picks the same action from the
  reading as from the true state: a constant fallback, or one that reads only inputs the bridge
  reads exactly (`observedTrajectory_safe_of_viable`). Certifying the fallback at the reading is a
  sufficient condition a runtime can check (`observedTrajectory_safe_along_of_reading`). It is not
  necessary, and `Viable` does not imply it: a pessimistic reading of a safe state can be unsafe.
* **Rounding roles.** `Role` names how a bridge rounds one integer input: down for a margin, up
  for a load. A case can build each barrier's `Pess` from a table of `RoleField`s
  (`RoleField.PessAll`), so that the table a tool prints is the order the case proves.
  `not_pess_of_cert` and `not_pess_of_unsafe_step` turn one decided witness into a refutation of
  every discharge that admits the opposite rounding.

This is generic. A case's bridge is covered only when all of the following hold. In this tree
gsai-01 meets the first, in `FormalInstances.Bridge.Gsai01`, and fusion-01 does not yet:
1. the case discharges `MonotoneBarriers` for its `Spec`, with whatever side conditions that
   needs (gsai-01's certificate can fail to be monotone in its state when `alphaNum < 0`, which
   its `CertSound` proof allows);
2. the bridge's rounding of each input lands inside each barrier's `Pess` (`hObs`), which the
   bridge's own rounding roles must match;
3. the runtime gate evaluates the case's Lean `cert` on the same variables, which this module
   does not prove; a runtime gate with barriers the Lean `Spec` lacks is not covered
   by any discharge for that `Spec`;
4. the fallback is certified at the true state wherever the gate executes it; the `hFb` of
   `observedTrajectory_safe_along` asks this at every safe state the run visits.
How a floating-point interval becomes an integer reading (floor and ceil at a scale) is not stated
here.

Only `Init` is used. No `sorry`, `native_decide`, or custom axioms.
-/

namespace FormalCore.Shield

variable {σ α δ : Type}

/-- `S`'s safe set and certificate, split into barriers indexed by `ι`. `Pess i r s`: the reading
    `r` is at least as pessimistic as the true state `s` for barrier `i`. Each order is reflexive,
    and each barrier's safety predicate and certificate are monotone along its own order: passing
    at `r` means passing at `s`. -/
structure MonotoneBarriers (S : Spec σ α δ) (ι : Type) where
  SafeI : ι → σ → Prop
  certI : ι → σ → α → Bool
  safe_iff : ∀ s, S.Safe s ↔ ∀ i, SafeI i s
  cert_iff : ∀ s a, S.cert s a = true ↔ ∀ i, certI i s a = true
  Pess : ι → σ → σ → Prop
  pess_refl : ∀ i s, Pess i s s
  safe_mono : ∀ i r s, Pess i r s → SafeI i r → SafeI i s
  cert_mono : ∀ i r s a, Pess i r s → certI i r a = true → certI i s a = true

namespace MonotoneBarriers

variable {S : Spec σ α δ} {ι : Type}

/-- Every barrier is safe at its own pessimistic corner `r i`, so the true state is safe. -/
theorem safe_of_corners (M : MonotoneBarriers S ι) (r : ι → σ) (s : σ)
    (hP : ∀ i, M.Pess i (r i) s) (h : ∀ i, M.SafeI i (r i)) : S.Safe s :=
  (M.safe_iff s).2 fun i => M.safe_mono i _ _ (hP i) (h i)

/-- Every barrier certifies `a` at its own pessimistic corner `r i`, so `S` certifies `a` at the
    true state. -/
theorem cert_of_corners (M : MonotoneBarriers S ι) (r : ι → σ) (s : σ) (a : α)
    (hP : ∀ i, M.Pess i (r i) s) (h : ∀ i, M.certI i (r i) a = true) : S.cert s a = true :=
  (M.cert_iff s a).2 fun i => M.cert_mono i _ _ a (hP i) (h i)

/-- One reading, pessimistic for every barrier: if it is safe, so is the true state. This is how a
    run's safe initial state can come from a reading. -/
theorem safe_of_reading (M : MonotoneBarriers S ι) (r s : σ)
    (hP : ∀ i, M.Pess i r s) (h : S.Safe r) : S.Safe s :=
  M.safe_of_corners (fun _ => r) s hP ((M.safe_iff r).1 h)

/-- One reading, pessimistic for every barrier: if it certifies `a`, so does the true state. -/
theorem cert_of_reading (M : MonotoneBarriers S ι) (r s : σ) (a : α)
    (hP : ∀ i, M.Pess i r s) (h : S.cert r a = true) : S.cert s a = true :=
  M.cert_of_corners (fun _ => r) s a hP ((M.cert_iff r a).1 h)

end MonotoneBarriers

/-- One step on corners. The true state `s` is safe, each `r i` is pessimistic for barrier `i`, and
    `a` passes each barrier's certificate at that barrier's corner. Then `a` is admissible and the
    true next state is safe under every valid disturbance. -/
theorem step_safe_of_corners (S : Spec σ α δ) (hSound : CertSound S) {ι : Type}
    (M : MonotoneBarriers S ι) (r : ι → σ) (s : σ) (hP : ∀ i, M.Pess i (r i) s)
    (hs : S.Safe s) (a : α) (hc : ∀ i, M.certI i (r i) a = true) (d : δ)
    (hd : S.ValidDist d) : S.Admissible a ∧ S.Safe (S.step s a d) :=
  have hcs := M.cert_of_corners r s a hP hc
  ⟨(hSound _ _ hcs).1, (hSound _ _ hcs).2 hs d hd⟩

/-- The gate on a reading `r` executes an action certified at the true state `s`. If the proposal
    passes at `r`, it passes at `s`, because `r` is pessimistic for every barrier. Otherwise the
    gate executes `uFb`. The lemma assumes nothing about the proposal, so it takes `uFb` certified
    at `s` whether or not the gate executes it. -/
theorem gate_cert_of_reading (S : Spec σ α δ) {ι : Type} (M : MonotoneBarriers S ι) (r s : σ)
    (hP : ∀ i, M.Pess i r s) (uProp uFb : α) (hFb : S.cert s uFb = true) :
    S.cert s (gate S r uProp uFb) = true := by
  unfold gate
  cases h : S.cert r uProp with
  | true => exact M.cert_of_reading r s uProp hP h
  | false => exact hFb

/-- One step of the gate evaluated on a reading `r` of the true state `s`. Hypotheses: `s` is safe,
    `r` is pessimistic for every barrier, the fallback `uFb` is certified at `s` (whether or not the
    gate executes it), and the disturbance is valid. Then the executed action is admissible and the
    true next state is safe.
    A fallback certified at `r` is certified at `s` by `cert_of_reading`. -/
theorem gate_on_reading_step (S : Spec σ α δ) (hSound : CertSound S) {ι : Type}
    (M : MonotoneBarriers S ι) (r s : σ) (hP : ∀ i, M.Pess i r s) (hs : S.Safe s)
    (uProp uFb : α) (hFb : S.cert s uFb = true) (d : δ) (hd : S.ValidDist d) :
    S.Admissible (gate S r uProp uFb) ∧ S.Safe (S.step s (gate S r uProp uFb) d) :=
  have hc := gate_cert_of_reading S M r s hP uProp uFb hFb
  ⟨(hSound _ _ hc).1, (hSound _ _ hc).2 hs d hd⟩

/-- Safety along one run whose controller decides on per-barrier corners, up to a horizon `T`.
    `obs t s i` is barrier `i`'s reading at step `t` when the true state is `s`. It may ignore `s`,
    as a recorded reading does, so it need be pessimistic only at the states the run visits. At each
    safe state the run visits before `T`, the controller's action must pass each barrier's
    certificate at that barrier's corner, or be certified at the true state. A gate on corners
    meets this when its check implies every corner certificate and its fallback is certified at the
    true state at the steps where the gate executes it. Then every true state up to `T` is safe,
    and every action before `T` is admissible. -/
theorem controlledTrajectory_safe_of_corners (S : Spec σ α δ) (hSound : CertSound S) {ι : Type}
    (M : MonotoneBarriers S ι) (κ : Nat → σ → α) (obs : Nat → σ → ι → σ) (d : Nat → δ) (s0 : σ)
    (hSafe0 : S.Safe s0) (T : Nat)
    (hObs : ∀ t, t < T → ∀ i,
      M.Pess i (obs t (controlledTrajectory S κ d s0 t) i) (controlledTrajectory S κ d s0 t))
    (hκ : ∀ t, t < T → S.Safe (controlledTrajectory S κ d s0 t) →
      (∀ i, M.certI i (obs t (controlledTrajectory S κ d s0 t) i)
        (κ t (controlledTrajectory S κ d s0 t)) = true) ∨
      S.cert (controlledTrajectory S κ d s0 t) (κ t (controlledTrajectory S κ d s0 t)) = true)
    (hDist : ∀ t, t < T → S.ValidDist (d t)) :
    ∀ t, t ≤ T → S.Safe (controlledTrajectory S κ d s0 t) ∧
      (t < T → S.Admissible (κ t (controlledTrajectory S κ d s0 t))) :=
  controlledTrajectory_safe_along S hSound κ d s0 hSafe0 T
    (fun t ht hs => (hκ t ht hs).elim (M.cert_of_corners _ _ _ (hObs t ht)) id) hDist

/-- Closed loop in which the Simplex gate sees the reading `obs t s` of the true state `s`, not `s`.
    The gate's decision and the fallback are both computed from the reading; the plant steps the
    true state. -/
def observedTrajectory (S : Spec σ α δ) (obs : Nat → σ → σ) (uProp : Nat → α)
    (fallback : σ → α) (d : Nat → δ) (s0 : σ) : Nat → σ :=
  controlledTrajectory S (fun t s => gate S (obs t s) (uProp t) (fallback (obs t s))) d s0

/-- Safety along one run of the gate on readings, up to a horizon `T`. Before `T`, each reading is
    pessimistic for every barrier at the state the run visits, and at each safe state the run
    visits, the fallback the gate computes from the reading is certified at that true state. Both
    hypotheses are run-local, as in `controlledTrajectory_safe_along`. Then every true state up to
    `T` is safe, and every executed action before `T` is admissible.
    `hFb` is asked also at steps where the proposal passes and the fallback is not executed. For a
    run whose fallback is certified only where the gate executes it, apply
    `controlledTrajectory_safe_of_corners` to the gate, with the reading as every barrier's
    corner. -/
theorem observedTrajectory_safe_along (S : Spec σ α δ) (hSound : CertSound S) {ι : Type}
    (M : MonotoneBarriers S ι) (obs : Nat → σ → σ) (uProp : Nat → α) (fallback : σ → α)
    (d : Nat → δ) (s0 : σ) (hSafe0 : S.Safe s0) (T : Nat)
    (hObs : ∀ t, t < T → ∀ i,
      M.Pess i (obs t (observedTrajectory S obs uProp fallback d s0 t))
        (observedTrajectory S obs uProp fallback d s0 t))
    (hFb : ∀ t, t < T → S.Safe (observedTrajectory S obs uProp fallback d s0 t) →
      S.cert (observedTrajectory S obs uProp fallback d s0 t)
        (fallback (obs t (observedTrajectory S obs uProp fallback d s0 t))) = true)
    (hDist : ∀ t, t < T → S.ValidDist (d t)) :
    ∀ t, t ≤ T → S.Safe (observedTrajectory S obs uProp fallback d s0 t) ∧
      (t < T → S.Admissible (gate S (obs t (observedTrajectory S obs uProp fallback d s0 t))
        (uProp t) (fallback (obs t (observedTrajectory S obs uProp fallback d s0 t))))) :=
  controlledTrajectory_safe_along S hSound
    (fun t s => gate S (obs t s) (uProp t) (fallback (obs t s))) d s0 hSafe0 T
    (fun t ht hs => gate_cert_of_reading S M _ _ (hObs t ht) _ _ (hFb t ht hs)) hDist

/-- `observedTrajectory_safe_along` with the fallback certified at the reading instead: a condition
    a runtime can check, since it sees only the reading. It implies the true-state hypothesis by
    `cert_of_reading`, but it is stronger than soundness needs: near the boundary a pessimistic
    reading of a safe state can be unsafe, and a viable fallback need not be certified there. -/
theorem observedTrajectory_safe_along_of_reading (S : Spec σ α δ) (hSound : CertSound S)
    {ι : Type} (M : MonotoneBarriers S ι) (obs : Nat → σ → σ) (uProp : Nat → α)
    (fallback : σ → α) (d : Nat → δ) (s0 : σ) (hSafe0 : S.Safe s0) (T : Nat)
    (hObs : ∀ t, t < T → ∀ i,
      M.Pess i (obs t (observedTrajectory S obs uProp fallback d s0 t))
        (observedTrajectory S obs uProp fallback d s0 t))
    (hFbRead : ∀ t, t < T → S.Safe (observedTrajectory S obs uProp fallback d s0 t) →
      S.cert (obs t (observedTrajectory S obs uProp fallback d s0 t))
        (fallback (obs t (observedTrajectory S obs uProp fallback d s0 t))) = true)
    (hDist : ∀ t, t < T → S.ValidDist (d t)) :
    ∀ t, t ≤ T → S.Safe (observedTrajectory S obs uProp fallback d s0 t) ∧
      (t < T → S.Admissible (gate S (obs t (observedTrajectory S obs uProp fallback d s0 t))
        (uProp t) (fallback (obs t (observedTrajectory S obs uProp fallback d s0 t))))) :=
  observedTrajectory_safe_along S hSound M obs uProp fallback d s0 hSafe0 T hObs
    (fun t ht hs => M.cert_of_reading _ _ _ (hObs t ht) (hFbRead t ht hs)) hDist

/-- `observedTrajectory_safe_along` from `Viable`, for a fallback that picks the same action from
    the reading as from the true state along the run: a constant fallback, or one that reads only
    inputs the bridge reads exactly. No hypothesis about the readings' own safety is needed. -/
theorem observedTrajectory_safe_of_viable (S : Spec σ α δ) (hSound : CertSound S) {ι : Type}
    (M : MonotoneBarriers S ι) (obs : Nat → σ → σ) (uProp : Nat → α) (fallback : σ → α)
    (hViable : Viable S fallback) (d : Nat → δ) (s0 : σ) (hSafe0 : S.Safe s0) (T : Nat)
    (hObs : ∀ t, t < T → ∀ i,
      M.Pess i (obs t (observedTrajectory S obs uProp fallback d s0 t))
        (observedTrajectory S obs uProp fallback d s0 t))
    (hFbObs : ∀ t, t < T →
      fallback (obs t (observedTrajectory S obs uProp fallback d s0 t)) =
        fallback (observedTrajectory S obs uProp fallback d s0 t))
    (hDist : ∀ t, t < T → S.ValidDist (d t)) :
    ∀ t, t ≤ T → S.Safe (observedTrajectory S obs uProp fallback d s0 t) ∧
      (t < T → S.Admissible (gate S (obs t (observedTrajectory S obs uProp fallback d s0 t))
        (uProp t) (fallback (obs t (observedTrajectory S obs uProp fallback d s0 t))))) :=
  observedTrajectory_safe_along S hSound M obs uProp fallback d s0 hSafe0 T hObs
    (fun t ht hs => by rw [hFbObs t ht]; exact hViable _ hs) hDist

/-! ## Rounding roles

The bridge rounds each integer input outward, in one of two directions. A case can define each
barrier's `Pess` from a table of `RoleField`s, one role per field, through `RoleField.PessAll`.
Then the table a tool prints is the order the case proves its barriers monotone along, on the
state's `Int` fields. A case may conjoin to it that other fields are read exactly;
the table does not print that part. A table holds one role per field, so a field
that enters barriers with opposite signs (fusion-01's plasma current) needs one table per barrier,
each read at its barrier's corner. No discharge in `FormalInstances.Bridge` needs that yet. -/

/-- How a bridge rounds one integer input. `lowerSafe`: the floor of the interval's low end, so the
    reading is at most the true value; this is the pessimistic side of a margin. `upperSafe`: the
    ceiling of the interval's high end, so the reading is at least the true value; this is the
    pessimistic side of a load. An exact reading satisfies both. -/
inductive Role where
  | lowerSafe
  | upperSafe
  deriving DecidableEq, Repr

/-- The order a role puts a reading `r` in against the true value `s`. -/
def Role.Pess : Role → Int → Int → Prop
  | .lowerSafe, r, s => r ≤ s
  | .upperSafe, r, s => s ≤ r

/-- An exact reading meets every role's order. -/
theorem Role.pess_refl (ρ : Role) (x : Int) : ρ.Pess x x := by
  cases ρ
  · exact Int.le_refl x
  · exact Int.le_refl x

/-- One integer input of a state `σ`: the name a tool prints, the role its reading must have, and
    how to read it from a state. -/
structure RoleField (σ : Type) where
  name : String
  role : Role
  get : σ → Int

/-- The reading `r` is pessimistic for the true state `s` on every field of the table. A case that
    sets a barrier's `Pess` to this proves that barrier monotone along exactly the table. -/
def RoleField.PessAll (fs : List (RoleField σ)) (r s : σ) : Prop :=
  ∀ f ∈ fs, f.role.Pess (f.get r) (f.get s)

/-- A table's order is reflexive, as `MonotoneBarriers.pess_refl` requires. -/
theorem RoleField.pessAll_refl (fs : List (RoleField σ)) (s : σ) : RoleField.PessAll fs s s :=
  fun f _ => f.role.pess_refl (f.get s)

namespace MonotoneBarriers

variable {S : Spec σ α δ} {ι : Type}

/-- A certificate that passes `a` at `r` and fails it at `s` refutes every discharge in which `r`
    is pessimistic for `s` on every barrier, since `cert_of_reading` would carry the pass to `s`. -/
theorem not_pess_of_cert (M : MonotoneBarriers S ι) (r s : σ) (a : α)
    (hr : S.cert r a = true) (hs : S.cert s a = false) : ¬ ∀ i, M.Pess i r s := fun hP => by
  have := M.cert_of_reading r s a hP hr
  rw [hs] at this
  exact Bool.false_ne_true this

/-- An unsafe step from a reading. The true state `s` is safe, the certificate passes `a` at the
    reading `r`, and a valid disturbance takes the true state out of the safe set. Then no
    discharge for a sound `S` has `r` pessimistic for `s` on every barrier: `a` would be certified
    at `s`, and `CertSound` would keep the next state safe. So one decided witness shows that a
    rounding direction is unsound for every discharge, not only for the one a case commits. -/
theorem not_pess_of_unsafe_step (hSound : CertSound S) (M : MonotoneBarriers S ι) (r s : σ)
    (a : α) (d : δ) (hs : S.Safe s) (hr : S.cert r a = true) (hd : S.ValidDist d)
    (hu : ¬ S.Safe (S.step s a d)) : ¬ ∀ i, M.Pess i r s := fun hP =>
  hu ((hSound s a (M.cert_of_reading r s a hP hr)).2 hs d hd)

end MonotoneBarriers

end FormalCore.Shield
