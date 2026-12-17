import FormalVariants.Gsai01.Base

/-!
The H2-Lean calibration set for gsai-01.

Eight cosmetic rewrites of the reference certificate, each proved equal to it at every state and
action. They are the kind of change that should not count as a new variant: the same check with
its operands swapped, a comparison flipped, a subterm named. `tools/variants/metrics.py calibrate`
measures the H2-Lean distance of each to the reference; the largest is the threshold a variant
must exceed (`tools/variants/calibration/gsai01.json`).

This module is authored, is committed before any variant is generated, and is never shown to the
model.

* `c01`: an eta-expanded wrapper around `certificateValid standardWorld`.
* `c02`: the operands of `&&` and of the `∧` commuted.
* `c03`: each `a ≤ b` written as `¬ (b < a)`.
* `c04`: subterms lifted into `let`.
* `c05`: `≥` written as `≤` with the sides swapped.
* `c06`: literals in place of the `standardWorld` fields.
* `c07`: the arithmetic re-associated (`x + (u - d)` for `x + u - d`).
* `c08`: `decide (p ∧ q)` written as `decide p && decide q`.
-/

namespace FormalVariants.Gsai01.Calibration

open FormalSafeguardedAI.SimplexShield (certificateValid AdmissibleAction BarrierCertCondition barrier step standardWorld)

/-- What the reference certificate decides, with the default parameters written out. -/
theorem refCert_iff (s a : Int) :
    refCert s a = true ↔ (-20 ≤ a ∧ a ≤ 20) ∧ (s + a - 5 - 100) * 2 ≥ (2 - 1) * (s - 100) := by
  show (decide (-20 ≤ a ∧ a ≤ 20) && decide ((s + a - 5 - 100) * 2 ≥ (2 - 1) * (s - 100))) = true ↔ _
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]

/-- A certificate that decides the same proposition as the reference equals it. -/
theorem eq_refCert_of_iff (c : Int → Int → Bool)
    (h : ∀ s a, c s a = true ↔ (-20 ≤ a ∧ a ≤ 20) ∧ (s + a - 5 - 100) * 2 ≥ (2 - 1) * (s - 100)) :
    ∀ s a, c s a = refCert s a :=
  fun s a => Bool.eq_iff_iff.mpr ((h s a).trans (refCert_iff s a).symm)

/-- An eta-expanded wrapper. -/
def c01 (x u : Int) : Bool := certificateValid standardWorld x u

theorem c01_eq : ∀ s a, c01 s a = refCert s a := fun _ _ => rfl

/-- The operands of `&&` and of the `∧` commuted. -/
def c02 (x u : Int) : Bool :=
  decide (barrier standardWorld (step x u standardWorld.dWorst) * standardWorld.alphaDen ≥
    (standardWorld.alphaDen - standardWorld.alphaNum) * barrier standardWorld x) &&
  decide (u ≤ standardWorld.uMax ∧ standardWorld.uMin ≤ u)

theorem c02_eq : ∀ s a, c02 s a = refCert s a :=
  eq_refCert_of_iff c02 fun s a => by
    show (decide ((s + a - 5 - 100) * 2 ≥ (2 - 1) * (s - 100)) && decide (a ≤ 20 ∧ -20 ≤ a)) = true ↔ _
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨fun h => ⟨⟨h.2.2, h.2.1⟩, h.1⟩, fun h => ⟨h.2, h.1.2, h.1.1⟩⟩

/-- Each `a ≤ b` written as `¬ (b < a)`. -/
def c03 (x u : Int) : Bool :=
  decide (¬ (u < standardWorld.uMin) ∧ ¬ (standardWorld.uMax < u)) &&
  decide (¬ (barrier standardWorld (step x u standardWorld.dWorst) * standardWorld.alphaDen <
    (standardWorld.alphaDen - standardWorld.alphaNum) * barrier standardWorld x))

theorem c03_eq : ∀ s a, c03 s a = refCert s a :=
  eq_refCert_of_iff c03 fun s a => by
    show (decide (¬ (a < -20) ∧ ¬ (20 < a)) &&
      decide (¬ ((s + a - 5 - 100) * 2 < (2 - 1) * (s - 100)))) = true ↔ _
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · intro h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · omega
      · omega
      · omega
    · intro h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · omega
      · omega
      · omega

/-- Subterms lifted into `let`. -/
def c04 (x u : Int) : Bool :=
  let next := step x u standardWorld.dWorst
  let lhs := barrier standardWorld next * standardWorld.alphaDen
  let rhs := (standardWorld.alphaDen - standardWorld.alphaNum) * barrier standardWorld x
  let inBox := decide (standardWorld.uMin ≤ u ∧ u ≤ standardWorld.uMax)
  inBox && decide (lhs ≥ rhs)

theorem c04_eq : ∀ s a, c04 s a = refCert s a := fun _ _ => rfl

/-- `≥` written as `≤` with the sides swapped. -/
def c05 (x u : Int) : Bool :=
  decide (standardWorld.uMin ≤ u ∧ u ≤ standardWorld.uMax) &&
  decide ((standardWorld.alphaDen - standardWorld.alphaNum) * barrier standardWorld x ≤
    barrier standardWorld (step x u standardWorld.dWorst) * standardWorld.alphaDen)

theorem c05_eq : ∀ s a, c05 s a = refCert s a := fun _ _ => rfl

/-- Literals in place of the `standardWorld` fields. -/
def c06 (x u : Int) : Bool :=
  decide (-20 ≤ u ∧ u ≤ 20) && decide ((x + u - 5 - 100) * 2 ≥ (2 - 1) * (x - 100))

theorem c06_eq : ∀ s a, c06 s a = refCert s a := fun _ _ => rfl

/-- The arithmetic re-associated: `x + (u - d)` for `x + u - d`. -/
def c07 (x u : Int) : Bool :=
  decide (standardWorld.uMin ≤ u ∧ u ≤ standardWorld.uMax) &&
  decide ((x + (u - standardWorld.dWorst) - standardWorld.bMin) * standardWorld.alphaDen ≥
    (standardWorld.alphaDen - standardWorld.alphaNum) * (x - standardWorld.bMin))

theorem c07_eq : ∀ s a, c07 s a = refCert s a :=
  eq_refCert_of_iff c07 fun s a => by
    show (decide (-20 ≤ a ∧ a ≤ 20) && decide ((s + (a - 5) - 100) * 2 ≥ (2 - 1) * (s - 100))) = true ↔ _
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · intro h
      obtain ⟨hBox, h3⟩ := h
      refine ⟨hBox, ?_⟩
      omega
    · intro h
      obtain ⟨hBox, h3⟩ := h
      refine ⟨hBox, ?_⟩
      omega

/-- `decide (p ∧ q)` written as `decide p && decide q`. -/
def c08 (x u : Int) : Bool :=
  (decide (standardWorld.uMin ≤ u) && decide (u ≤ standardWorld.uMax)) &&
  BarrierCertCondition standardWorld x u

theorem c08_eq : ∀ s a, c08 s a = refCert s a :=
  eq_refCert_of_iff c08 fun s a => by
    show ((decide (-20 ≤ a) && decide (a ≤ 20)) &&
      decide ((s + a - 5 - 100) * 2 ≥ (2 - 1) * (s - 100))) = true ↔ _
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]

end FormalVariants.Gsai01.Calibration
