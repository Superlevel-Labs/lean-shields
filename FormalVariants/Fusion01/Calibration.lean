import FormalVariants.Fusion01.Base

/-!
The H2-Lean calibration set for fusion-01.

Eight cosmetic rewrites of the reference certificate, each proved equal to it at every state and
actuator command. They are the eight kinds of change written for gsai-01, applied
to this case's certificate: the same check with its operands swapped, a comparison flipped, a
subterm named. `tools/variants/metrics.py calibrate` measures the H2-Lean distance of each to the
reference; the largest is the threshold a variant must exceed
(`tools/variants/calibration/fusion01.json`).

This module is authored, is committed before any fusion-01 variant is generated, and is never shown
to the model. Where the reference has a conjunction of six or of four where gsai-01's has one of
two, a rewrite changes every operand, not one: every `∧` is commuted, every `≤` is flipped.

* `c01`: an eta-expanded wrapper around `jointCertValid defaultTokamak`.
* `c02`: the operands of `&&` and of every `∧` commuted.
* `c03`: each `a ≤ b` written as `¬ (b < a)`.
* `c04`: subterms lifted into `let`.
* `c05`: each `a ≤ b` written as `b ≥ a`.
* `c06`: literals in place of the `defaultTokamak` fields.
* `c07`: the arithmetic re-associated (`ne + (dFuel + d)` for `ne + dFuel + d`, and likewise for
  the heat and for `q0`).
* `c08`: each `decide (p ∧ q)` written as `decide p && decide q`.
-/

namespace FormalVariants.Fusion01.Calibration

open FormalFusion.ToraxCbfShield (ToraxState ToraxActuator jointCertValid AdmissibleActuator WorstCaseSafeNext
  bGreenwald bBeta bQ0 bQ95 step worstDisturbance defaultTokamak)

/-- What the reference certificate decides, with the default parameters written out: the actuator
    box, and the four barriers at the next state under the worst-case disturbance. -/
def Decides (s : ToraxState) (u : ToraxActuator) : Prop :=
  (-15 ≤ u.dFuel ∧ u.dFuel ≤ 15 ∧ -20 ≤ u.dHeat ∧ u.dHeat ≤ 20 ∧ -10 ≤ u.dIp ∧ u.dIp ≤ 10) ∧
  (0 ≤ 1 * (s.ip + u.dIp) - (s.ne + u.dFuel + 3) - 2 ∧
   0 ≤ 2 * (s.ip + u.dIp) - (s.wTh + u.dHeat + 4) - 10 ∧
   0 ≤ s.q0 - u.dIp - 2 - 100 ∧
   0 ≤ 400 - 2 * (s.ip + u.dIp) - 200)

theorem refCert_iff (s : ToraxState) (u : ToraxActuator) : refCert s u = true ↔ Decides s u := by
  show (decide (-15 ≤ u.dFuel ∧ u.dFuel ≤ 15 ∧ -20 ≤ u.dHeat ∧ u.dHeat ≤ 20 ∧ -10 ≤ u.dIp ∧ u.dIp ≤ 10) &&
    decide (0 ≤ 1 * (s.ip + u.dIp) - (s.ne + u.dFuel + 3) - 2 ∧
      0 ≤ 2 * (s.ip + u.dIp) - (s.wTh + u.dHeat + 4) - 10 ∧
      0 ≤ s.q0 - u.dIp - 2 - 100 ∧
      0 ≤ 400 - 2 * (s.ip + u.dIp) - 200)) = true ↔ _
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  exact Iff.rfl

/-- A certificate that decides the same proposition as the reference equals it. -/
theorem eq_refCert_of_iff (c : ToraxState → ToraxActuator → Bool) (h : ∀ s u, c s u = true ↔ Decides s u) :
    ∀ s u, c s u = refCert s u :=
  fun s u => Bool.eq_iff_iff.mpr ((h s u).trans (refCert_iff s u).symm)

/-- An eta-expanded wrapper. -/
def c01 (s : ToraxState) (u : ToraxActuator) : Bool := jointCertValid defaultTokamak s u

theorem c01_eq : ∀ s u, c01 s u = refCert s u := fun _ _ => rfl

/-- The operands of `&&` and of every `∧` commuted. -/
def c02 (s : ToraxState) (u : ToraxActuator) : Bool :=
  decide (((0 ≤ bQ95 defaultTokamak (step s u (worstDisturbance defaultTokamak)) ∧
      0 ≤ bQ0 defaultTokamak (step s u (worstDisturbance defaultTokamak))) ∧
      0 ≤ bBeta defaultTokamak (step s u (worstDisturbance defaultTokamak))) ∧
      0 ≤ bGreenwald defaultTokamak (step s u (worstDisturbance defaultTokamak))) &&
  decide (((((u.dIp ≤ defaultTokamak.dIpMax ∧ defaultTokamak.dIpMin ≤ u.dIp) ∧
      u.dHeat ≤ defaultTokamak.dHeatMax) ∧ defaultTokamak.dHeatMin ≤ u.dHeat) ∧
      u.dFuel ≤ defaultTokamak.dFuelMax) ∧ defaultTokamak.dFuelMin ≤ u.dFuel)

theorem c02_eq : ∀ s u, c02 s u = refCert s u :=
  eq_refCert_of_iff c02 fun s u => by
    show (decide (((0 ≤ 400 - 2 * (s.ip + u.dIp) - 200 ∧ 0 ≤ s.q0 - u.dIp - 2 - 100) ∧
        0 ≤ 2 * (s.ip + u.dIp) - (s.wTh + u.dHeat + 4) - 10) ∧
        0 ≤ 1 * (s.ip + u.dIp) - (s.ne + u.dFuel + 3) - 2) &&
      decide (((((u.dIp ≤ 10 ∧ -10 ≤ u.dIp) ∧ u.dHeat ≤ 20) ∧ -20 ≤ u.dHeat) ∧ u.dFuel ≤ 15) ∧ -15 ≤ u.dFuel)) = true ↔ _
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · intro h
      obtain ⟨⟨⟨⟨b4, b3⟩, b2⟩, b1⟩, ⟨⟨⟨⟨a6, a5⟩, a4⟩, a3⟩, a2⟩, a1⟩ := h
      exact ⟨⟨a1, a2, a3, a4, a5, a6⟩, b1, b2, b3, b4⟩
    · intro h
      obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, b1, b2, b3, b4⟩ := h
      exact ⟨⟨⟨⟨b4, b3⟩, b2⟩, b1⟩, ⟨⟨⟨⟨a6, a5⟩, a4⟩, a3⟩, a2⟩, a1⟩

/-- Each `a ≤ b` written as `¬ (b < a)`. -/
def c03 (s : ToraxState) (u : ToraxActuator) : Bool :=
  decide (¬ (u.dFuel < defaultTokamak.dFuelMin) ∧ ¬ (defaultTokamak.dFuelMax < u.dFuel) ∧
      ¬ (u.dHeat < defaultTokamak.dHeatMin) ∧ ¬ (defaultTokamak.dHeatMax < u.dHeat) ∧
      ¬ (u.dIp < defaultTokamak.dIpMin) ∧ ¬ (defaultTokamak.dIpMax < u.dIp)) &&
  decide (¬ (bGreenwald defaultTokamak (step s u (worstDisturbance defaultTokamak)) < 0) ∧
      ¬ (bBeta defaultTokamak (step s u (worstDisturbance defaultTokamak)) < 0) ∧
      ¬ (bQ0 defaultTokamak (step s u (worstDisturbance defaultTokamak)) < 0) ∧
      ¬ (bQ95 defaultTokamak (step s u (worstDisturbance defaultTokamak)) < 0))

theorem c03_eq : ∀ s u, c03 s u = refCert s u :=
  eq_refCert_of_iff c03 fun s u => by
    show (decide (¬ (u.dFuel < -15) ∧ ¬ (15 < u.dFuel) ∧ ¬ (u.dHeat < -20) ∧ ¬ (20 < u.dHeat) ∧
        ¬ (u.dIp < -10) ∧ ¬ (10 < u.dIp)) &&
      decide (¬ (1 * (s.ip + u.dIp) - (s.ne + u.dFuel + 3) - 2 < 0) ∧
        ¬ (2 * (s.ip + u.dIp) - (s.wTh + u.dHeat + 4) - 10 < 0) ∧
        ¬ (s.q0 - u.dIp - 2 - 100 < 0) ∧
        ¬ (400 - 2 * (s.ip + u.dIp) - 200 < 0))) = true ↔ _
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · intro h
      obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, b1, b2, b3, b4⟩ := h
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> omega
    · intro h
      obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, b1, b2, b3, b4⟩ := h
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Subterms lifted into `let`. -/
def c04 (s : ToraxState) (u : ToraxActuator) : Bool :=
  let next := step s u (worstDisturbance defaultTokamak)
  let greenwald := bGreenwald defaultTokamak next
  let beta := bBeta defaultTokamak next
  let q0 := bQ0 defaultTokamak next
  let q95 := bQ95 defaultTokamak next
  let inBox := decide (defaultTokamak.dFuelMin ≤ u.dFuel ∧ u.dFuel ≤ defaultTokamak.dFuelMax ∧
    defaultTokamak.dHeatMin ≤ u.dHeat ∧ u.dHeat ≤ defaultTokamak.dHeatMax ∧
    defaultTokamak.dIpMin ≤ u.dIp ∧ u.dIp ≤ defaultTokamak.dIpMax)
  inBox && decide (0 ≤ greenwald ∧ 0 ≤ beta ∧ 0 ≤ q0 ∧ 0 ≤ q95)

theorem c04_eq : ∀ s u, c04 s u = refCert s u := fun _ _ => rfl

/-- Each `a ≤ b` written as `b ≥ a`. -/
def c05 (s : ToraxState) (u : ToraxActuator) : Bool :=
  decide (u.dFuel ≥ defaultTokamak.dFuelMin ∧ defaultTokamak.dFuelMax ≥ u.dFuel ∧
      u.dHeat ≥ defaultTokamak.dHeatMin ∧ defaultTokamak.dHeatMax ≥ u.dHeat ∧
      u.dIp ≥ defaultTokamak.dIpMin ∧ defaultTokamak.dIpMax ≥ u.dIp) &&
  decide (bGreenwald defaultTokamak (step s u (worstDisturbance defaultTokamak)) ≥ 0 ∧
      bBeta defaultTokamak (step s u (worstDisturbance defaultTokamak)) ≥ 0 ∧
      bQ0 defaultTokamak (step s u (worstDisturbance defaultTokamak)) ≥ 0 ∧
      bQ95 defaultTokamak (step s u (worstDisturbance defaultTokamak)) ≥ 0)

theorem c05_eq : ∀ s u, c05 s u = refCert s u := fun _ _ => rfl

/-- Literals in place of the `defaultTokamak` fields. -/
def c06 (s : ToraxState) (u : ToraxActuator) : Bool :=
  decide (-15 ≤ u.dFuel ∧ u.dFuel ≤ 15 ∧ -20 ≤ u.dHeat ∧ u.dHeat ≤ 20 ∧ -10 ≤ u.dIp ∧ u.dIp ≤ 10) &&
  decide (0 ≤ 1 * (s.ip + u.dIp) - (s.ne + u.dFuel + 3) - 2 ∧
    0 ≤ 2 * (s.ip + u.dIp) - (s.wTh + u.dHeat + 4) - 10 ∧
    0 ≤ s.q0 - u.dIp - 2 - 100 ∧
    0 ≤ 400 - 2 * (s.ip + u.dIp) - 200)

theorem c06_eq : ∀ s u, c06 s u = refCert s u := fun _ _ => rfl

/-- The arithmetic re-associated: `ne + (dFuel + d)` for `ne + dFuel + d`, and likewise for the
    heat and for `q0`. -/
def c07 (s : ToraxState) (u : ToraxActuator) : Bool :=
  decide (defaultTokamak.dFuelMin ≤ u.dFuel ∧ u.dFuel ≤ defaultTokamak.dFuelMax ∧
      defaultTokamak.dHeatMin ≤ u.dHeat ∧ u.dHeat ≤ defaultTokamak.dHeatMax ∧
      defaultTokamak.dIpMin ≤ u.dIp ∧ u.dIp ≤ defaultTokamak.dIpMax) &&
  decide (0 ≤ defaultTokamak.kGreenwald * (s.ip + u.dIp) - (s.ne + (u.dFuel + defaultTokamak.dNeWorst)) -
        defaultTokamak.marginNe ∧
      0 ≤ defaultTokamak.kBeta * (s.ip + u.dIp) - (s.wTh + (u.dHeat + defaultTokamak.dWThWorst)) -
        defaultTokamak.marginBeta ∧
      0 ≤ s.q0 - (u.dIp + defaultTokamak.dQ0Worst) - defaultTokamak.q0Min ∧
      0 ≤ (defaultTokamak.q95Base - defaultTokamak.kQ95 * (s.ip + u.dIp)) - defaultTokamak.q95Min)

theorem c07_eq : ∀ s u, c07 s u = refCert s u :=
  eq_refCert_of_iff c07 fun s u => by
    show (decide (-15 ≤ u.dFuel ∧ u.dFuel ≤ 15 ∧ -20 ≤ u.dHeat ∧ u.dHeat ≤ 20 ∧ -10 ≤ u.dIp ∧ u.dIp ≤ 10) &&
      decide (0 ≤ 1 * (s.ip + u.dIp) - (s.ne + (u.dFuel + 3)) - 2 ∧
        0 ≤ 2 * (s.ip + u.dIp) - (s.wTh + (u.dHeat + 4)) - 10 ∧
        0 ≤ s.q0 - (u.dIp + 2) - 100 ∧
        0 ≤ 400 - 2 * (s.ip + u.dIp) - 200)) = true ↔ _
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · intro h
      obtain ⟨hBox, b1, b2, b3, b4⟩ := h
      refine ⟨hBox, ?_, ?_, ?_, ?_⟩ <;> omega
    · intro h
      obtain ⟨hBox, b1, b2, b3, b4⟩ := h
      refine ⟨hBox, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Each `decide (p ∧ q)` written as `decide p && decide q`. -/
def c08 (s : ToraxState) (u : ToraxActuator) : Bool :=
  (decide (defaultTokamak.dFuelMin ≤ u.dFuel) && decide (u.dFuel ≤ defaultTokamak.dFuelMax) &&
    decide (defaultTokamak.dHeatMin ≤ u.dHeat) && decide (u.dHeat ≤ defaultTokamak.dHeatMax) &&
    decide (defaultTokamak.dIpMin ≤ u.dIp) && decide (u.dIp ≤ defaultTokamak.dIpMax)) &&
  (decide (0 ≤ bGreenwald defaultTokamak (step s u (worstDisturbance defaultTokamak))) &&
    decide (0 ≤ bBeta defaultTokamak (step s u (worstDisturbance defaultTokamak))) &&
    decide (0 ≤ bQ0 defaultTokamak (step s u (worstDisturbance defaultTokamak))) &&
    decide (0 ≤ bQ95 defaultTokamak (step s u (worstDisturbance defaultTokamak))))

theorem c08_eq : ∀ s u, c08 s u = refCert s u :=
  eq_refCert_of_iff c08 fun s u => by
    show ((decide (-15 ≤ u.dFuel) && decide (u.dFuel ≤ 15) && decide (-20 ≤ u.dHeat) && decide (u.dHeat ≤ 20) &&
        decide (-10 ≤ u.dIp) && decide (u.dIp ≤ 10)) &&
      (decide (0 ≤ 1 * (s.ip + u.dIp) - (s.ne + u.dFuel + 3) - 2) &&
        decide (0 ≤ 2 * (s.ip + u.dIp) - (s.wTh + u.dHeat + 4) - 10) &&
        decide (0 ≤ s.q0 - u.dIp - 2 - 100) &&
        decide (0 ≤ 400 - 2 * (s.ip + u.dIp) - 200))) = true ↔ _
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, ⟨⟨b1, b2⟩, b3⟩, b4⟩ := h
      exact ⟨⟨a1, a2, a3, a4, a5, a6⟩, b1, b2, b3, b4⟩
    · intro h
      obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, b1, b2, b3, b4⟩ := h
      exact ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, ⟨⟨b1, b2⟩, b3⟩, b4⟩

end FormalVariants.Fusion01.Calibration
