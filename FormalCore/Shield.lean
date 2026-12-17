/-
FormalCore.Shield: the one Simplex runtime-shield argument the portfolio's cases share.

A case supplies a `Spec`: a plant `step`, a safe set, an admissibility predicate, a
disturbance envelope, and the runtime check `cert`. It then discharges `Certified`:

* `CertSound`: a certified action is admissible, at every state. At a safe state, it also
  keeps every valid next state safe. Next-state safety is only required from safe states,
  which is what discrete control-barrier certificates guarantee.
* `Viable`: the fallback is certified at every safe state.
* `Permissive`: some safe state certifies an action that differs from the fallback in effect.
  The two actions lead to different next states under some valid disturbance. This is a
  non-vacuity check on the certificate: it rules out a `cert` that accepts only the fallback,
  or only no-ops equivalent to it, everywhere. It does not show that any particular run
  executes a non-fallback action, because the witness state may be unreachable. For a
  run-level statement, use `PermissiveAt` at the run's initial state.
* `DistNonempty`: the disturbance envelope is inhabited. Without it, the trajectory
  theorems hold vacuously, since no disturbance sequence satisfies their hypotheses.

From these, `controlledTrajectory_safe` gives safety and admissibility at every step of
the closed loop under any controller that outputs certified actions at safe states. The
induction lives here once, instead of once per case, in `controlledTrajectory_safe_along`;
every other safety theorem in the core follows from it. The Simplex gate (`trajectory`) is
one such controller. Decentralized gates, where each agent falls back independently, are
others.

`controlledTrajectory_safe_along` also takes a weaker, run-local hypothesis: the controller
need only be certified at the safe states one run visits before a horizon `T`. That is a
weaker guarantee than `Viable`, because viability becomes a property of one run, not a check
on the fallback. It is kept separate from `Certified`.

`MismatchAbsorbed` and `trueTrajectory_safe` handle a true plant that differs from the
shield's model. Suppose every true transition the gate can produce (from a safe state, under
a certified action) equals a model transition under a disturbance the certificate covers.
Then the true closed loop stays safe. The gate still reads the true state, so this covers
dynamics mismatch, such as an unmodeled source or bounded gain error. It does not cover
sensor error, which needs an observation map. `FormalCore.Bridge` supplies one: there the gate
decides on readings that are pessimistic for each barrier.

Only `Init` is used. No `sorry`, `native_decide`, or custom axioms.
-/

namespace FormalCore.Shield

/-- A discrete-time plant together with the shield's safety specification.
    `cert s a = true` is the check the runtime gate evaluates. -/
structure Spec (σ α δ : Type) where
  step : σ → α → δ → σ
  Safe : σ → Prop
  Admissible : α → Prop
  ValidDist : δ → Prop
  cert : σ → α → Bool

variable {σ α δ : Type}

/-- Certificate soundness: a certified action is admissible at every state. At a safe
    state, it also keeps the next state safe under every valid disturbance. -/
def CertSound (S : Spec σ α δ) : Prop :=
  ∀ s a, S.cert s a = true →
    S.Admissible a ∧ (S.Safe s → ∀ d, S.ValidDist d → S.Safe (S.step s a d))

/-- Fallback viability: the fallback is certified at every safe state. -/
def Viable (S : Spec σ α δ) (fallback : σ → α) : Prop :=
  ∀ s, S.Safe s → S.cert s (fallback s) = true

/-- `a` is certified at `s` and differs from the fallback in effect: under some valid
    disturbance it leads to a different next state. -/
def PassesNonFallback (S : Spec σ α δ) (fallback : σ → α) (s : σ) (a : α) : Prop :=
  S.cert s a = true ∧ ∃ d, S.ValidDist d ∧ S.step s a d ≠ S.step s (fallback s) d

/-- Permissiveness: some safe state certifies an action that differs from the fallback in effect. -/
def Permissive (S : Spec σ α δ) (fallback : σ → α) : Prop :=
  ∃ s a, S.Safe s ∧ PassesNonFallback S fallback s a

/-- Permissiveness at a given state. Unlike `Permissive`, this pins the witness to a state a
    run actually visits, here its initial state. -/
def PermissiveAt (S : Spec σ α δ) (fallback : σ → α) (s0 : σ) : Prop :=
  S.Safe s0 ∧ ∃ a, PassesNonFallback S fallback s0 a

/-- The disturbance envelope is inhabited, so the trajectory theorems are not vacuous. -/
def DistNonempty (S : Spec σ α δ) : Prop :=
  ∃ d, S.ValidDist d

/-- The obligations a case discharges to be an instance of this shield. -/
structure Certified (S : Spec σ α δ) (fallback : σ → α) : Prop where
  sound : CertSound S
  viable : Viable S fallback
  permissive : Permissive S fallback
  dist_nonempty : DistNonempty S

/-- Simplex gate: pass the proposal when it is certified, otherwise use the fallback. -/
def gate (S : Spec σ α δ) (s : σ) (uProp uFb : α) : α :=
  if S.cert s uProp then uProp else uFb

/-- Closed loop under an arbitrary controller `κ t s`. -/
def controlledTrajectory (S : Spec σ α δ) (κ : Nat → σ → α) (d : Nat → δ) (s0 : σ) :
    Nat → σ
  | 0 => s0
  | t + 1 =>
    let s := controlledTrajectory S κ d s0 t
    S.step s (κ t s) (d t)

/-- Shielded closed loop: the Simplex gate is re-evaluated at every step. -/
def trajectory (S : Spec σ α δ) (uProp : Nat → α) (fallback : σ → α)
    (d : Nat → δ) (s0 : σ) : Nat → σ :=
  controlledTrajectory S (fun t s => gate S s (uProp t) (fallback s)) d s0

theorem gate_passes_certified (S : Spec σ α δ) (s : σ) (uProp uFb : α)
    (h : S.cert s uProp = true) : gate S s uProp uFb = uProp := by
  simp [gate, h]

theorem gate_cert (S : Spec σ α δ) (s : σ) (uProp uFb : α)
    (hFb : S.cert s uFb = true) : S.cert s (gate S s uProp uFb) = true := by
  unfold gate
  by_cases h : S.cert s uProp = true
  · simp [h]
  · simp [h, hFb]

/-- With a certified fallback, the gate's output is admissible, at any state. -/
theorem gate_admissible (S : Spec σ α δ) (hSound : CertSound S) (s : σ) (uProp uFb : α)
    (hFb : S.cert s uFb = true) : S.Admissible (gate S s uProp uFb) :=
  (hSound _ _ (gate_cert S s uProp uFb hFb)).1

/-- One step: at a safe state with a certified fallback, the gate's output is admissible
    and safe. -/
theorem gate_step_safe (S : Spec σ α δ) (hSound : CertSound S) (s : σ) (hs : S.Safe s)
    (uProp uFb : α) (d : δ) (hFb : S.cert s uFb = true) (hd : S.ValidDist d) :
    S.Admissible (gate S s uProp uFb) ∧ S.Safe (S.step s (gate S s uProp uFb) d) := by
  have hc := gate_cert S s uProp uFb hFb
  exact ⟨(hSound _ _ hc).1, (hSound _ _ hc).2 hs d hd⟩

/-- Safety along one run, up to a horizon `T`. The controller need only be certified at the
    safe states this run visits before `T`, and the disturbances need only be valid before
    `T`. Then every step up to `T` is safe, and every step before `T` executes an admissible
    action. This is the induction every case used to repeat, stated once.
    The hypothesis is run-local and finite-horizon. That is a weaker guarantee than `Viable`:
    viability becomes a property of one run, not a check on the fallback. It is kept separate
    from `Certified`. -/
theorem controlledTrajectory_safe_along (S : Spec σ α δ) (hSound : CertSound S)
    (κ : Nat → σ → α) (d : Nat → δ) (s0 : σ) (hSafe0 : S.Safe s0) (T : Nat)
    (hκ : ∀ t, t < T → S.Safe (controlledTrajectory S κ d s0 t) →
      S.cert (controlledTrajectory S κ d s0 t) (κ t (controlledTrajectory S κ d s0 t)) = true)
    (hDist : ∀ t, t < T → S.ValidDist (d t)) :
    ∀ t, t ≤ T → S.Safe (controlledTrajectory S κ d s0 t) ∧
      (t < T → S.Admissible (κ t (controlledTrajectory S κ d s0 t))) := by
  have hSafe : ∀ t, t ≤ T → S.Safe (controlledTrajectory S κ d s0 t) := by
    intro t
    induction t with
    | zero => intro _; exact hSafe0
    | succ k ih =>
      intro hk
      have hk' : k < T := Nat.lt_of_succ_le hk
      have ihk := ih (Nat.le_of_lt hk')
      exact (hSound _ _ (hκ k hk' ihk)).2 ihk (d k) (hDist k hk')
  intro t ht
  exact ⟨hSafe t ht, fun htT => (hSound _ _ (hκ t htT (hSafe t ht))).1⟩

/-- Every step of the closed loop under a controller that outputs certified actions at safe
    states is safe and executes an admissible action. It follows from
    `controlledTrajectory_safe_along` at horizon `t + 1`. -/
theorem controlledTrajectory_safe (S : Spec σ α δ) (hSound : CertSound S)
    (κ : Nat → σ → α) (hκ : ∀ t s, S.Safe s → S.cert s (κ t s) = true)
    (d : Nat → δ) (hDist : ∀ t, S.ValidDist (d t)) (s0 : σ) (hSafe0 : S.Safe s0) :
    ∀ t, S.Safe (controlledTrajectory S κ d s0 t) ∧
      S.Admissible (κ t (controlledTrajectory S κ d s0 t)) := by
  intro t
  have h := controlledTrajectory_safe_along S hSound κ d s0 hSafe0 (t + 1)
    (fun k _ hs => hκ k _ hs) (fun k _ => hDist k) t (Nat.le_succ t)
  exact ⟨h.1, h.2 (Nat.lt_succ_self t)⟩

/-- Every step of the shielded closed loop is safe and executes an admissible action. -/
theorem trajectory_safe (S : Spec σ α δ) (hSound : CertSound S)
    (uProp : Nat → α) (fallback : σ → α) (hViable : Viable S fallback)
    (d : Nat → δ) (hDist : ∀ t, S.ValidDist (d t)) (s0 : σ) (hSafe0 : S.Safe s0) :
    ∀ t, S.Safe (trajectory S uProp fallback d s0 t) ∧
      S.Admissible (gate S (trajectory S uProp fallback d s0 t) (uProp t)
        (fallback (trajectory S uProp fallback d s0 t))) :=
  controlledTrajectory_safe S hSound (fun t s => gate S s (uProp t) (fallback s))
    (fun t s hs => gate_cert S s (uProp t) (fallback s) (hViable s hs)) d hDist s0 hSafe0

theorem Certified.trajectory_safe {S : Spec σ α δ} {fallback : σ → α}
    (hC : Certified S fallback) (uProp : Nat → α)
    (d : Nat → δ) (hDist : ∀ t, S.ValidDist (d t)) (s0 : σ) (hSafe0 : S.Safe s0) :
    ∀ t, S.Safe (trajectory S uProp fallback d s0 t) ∧
      S.Admissible (gate S (trajectory S uProp fallback d s0 t) (uProp t)
        (fallback (trajectory S uProp fallback d s0 t))) :=
  FormalCore.Shield.trajectory_safe S hC.sound uProp fallback hC.viable d hDist s0 hSafe0

/-- With a constant valid disturbance, the hypotheses of `trajectory_safe` are satisfiable,
    so the conclusion is not vacuous for a `Certified` spec. -/
theorem Certified.exists_valid_disturbance_sequence {S : Spec σ α δ} {fallback : σ → α}
    (hC : Certified S fallback) : ∃ d : Nat → δ, ∀ t, S.ValidDist (d t) := by
  obtain ⟨d0, hd0⟩ := hC.dist_nonempty
  exact ⟨fun _ => d0, fun _ => hd0⟩

/-- The permissiveness witness is passed through by the gate, not overridden. -/
theorem Certified.passes_witness {S : Spec σ α δ} {fallback : σ → α}
    (hC : Certified S fallback) :
    ∃ s a, S.Safe s ∧ gate S s a (fallback s) = a ∧ a ≠ fallback s := by
  obtain ⟨s, a, hs, hc, d, _, hne⟩ := hC.permissive
  refine ⟨s, a, hs, gate_passes_certified S s a (fallback s) hc, ?_⟩
  intro heq
  exact hne (by rw [heq])

/-- Run-level permissiveness. Suppose the run starts at a `PermissiveAt` state and proposes
    the witness first. Then the closed loop's first transition is the witness's, and under
    the witnessing disturbance it differs from the transition the fallback would have made. -/
theorem first_step_passes (S : Spec σ α δ) (fallback : σ → α) (s0 : σ)
    (h : PermissiveAt S fallback s0) :
    ∃ a d0, S.ValidDist d0 ∧
      ∀ uProp : Nat → α, ∀ d : Nat → δ, uProp 0 = a → d 0 = d0 →
        trajectory S uProp fallback d s0 1 = S.step s0 a d0 ∧
        trajectory S uProp fallback d s0 1 ≠ S.step s0 (fallback s0) d0 := by
  obtain ⟨_, a, hc, d0, hd0, hne⟩ := h
  refine ⟨a, d0, hd0, fun uProp d hu hd => ?_⟩
  have h1 : trajectory S uProp fallback d s0 1 = S.step s0 a d0 := by
    show S.step s0 (gate S s0 (uProp 0) (fallback s0)) (d 0) = S.step s0 a d0
    rw [hu, hd, gate_passes_certified S s0 a (fallback s0) hc]
  exact ⟨h1, by rw [h1]; exact hne⟩

/-! ## Plant mismatch -/

/-- Every true-plant transition the gate can produce, from a safe state under a certified
    action, equals a model transition under some disturbance the certificate covers.
    Restricting to certified actions keeps this satisfiable for bounded gain error even
    when the action type is unbounded. -/
def MismatchAbsorbed (S : Spec σ α δ) (trueStep : σ → α → δ → σ) (TrueDist : δ → Prop) :
    Prop :=
  ∀ s a d, S.Safe s → S.cert s a = true → TrueDist d →
    ∃ d', S.ValidDist d' ∧ trueStep s a d = S.step s a d'

/-- Closed loop on the true plant, with the same gate and fallback as `trajectory`. -/
def trueTrajectory (S : Spec σ α δ) (trueStep : σ → α → δ → σ) (uProp : Nat → α)
    (fallback : σ → α) (d : Nat → δ) (s0 : σ) : Nat → σ
  | 0 => s0
  | t + 1 =>
    let s := trueTrajectory S trueStep uProp fallback d s0 t
    trueStep s (gate S s (uProp t) (fallback s)) (d t)

/-- If the mismatch is absorbed by the certified envelope, every step of the true closed
    loop is safe and executes an admissible action. The true plant, with `TrueDist` as its
    disturbance envelope and the same certificate, is itself a sound `Spec`, so this follows
    from `controlledTrajectory_safe` on it. -/
theorem trueTrajectory_safe (S : Spec σ α δ) (hSound : CertSound S)
    (trueStep : σ → α → δ → σ) (TrueDist : δ → Prop)
    (hAbs : MismatchAbsorbed S trueStep TrueDist)
    (uProp : Nat → α) (fallback : σ → α) (hViable : Viable S fallback)
    (d : Nat → δ) (hDist : ∀ t, TrueDist (d t)) (s0 : σ) (hSafe0 : S.Safe s0) :
    ∀ t, S.Safe (trueTrajectory S trueStep uProp fallback d s0 t) ∧
      S.Admissible (gate S (trueTrajectory S trueStep uProp fallback d s0 t) (uProp t)
        (fallback (trueTrajectory S trueStep uProp fallback d s0 t))) := by
  let S' : Spec σ α δ := { S with step := trueStep, ValidDist := TrueDist }
  have hSound' : CertSound S' := by
    intro s a hc
    refine ⟨(hSound s a hc).1, fun hs w hw => ?_⟩
    obtain ⟨w', hw', heq⟩ := hAbs s a w hs hc hw
    show S.Safe (trueStep s a w)
    rw [heq]
    exact (hSound s a hc).2 hs w' hw'
  have hEq : ∀ t, trueTrajectory S trueStep uProp fallback d s0 t =
      controlledTrajectory S' (fun t s => gate S s (uProp t) (fallback s)) d s0 t := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      exact congrArg (fun s => trueStep s (gate S s (uProp k) (fallback s)) (d k)) ih
  intro t
  rw [hEq]
  exact controlledTrajectory_safe S' hSound' (fun t s => gate S s (uProp t) (fallback s))
    (fun t s hs => gate_cert S s (uProp t) (fallback s) (hViable s hs)) d hDist s0 hSafe0 t

end FormalCore.Shield
