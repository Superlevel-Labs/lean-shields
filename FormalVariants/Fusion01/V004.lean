import FormalCore.Shield
import FormalFusion.ToraxCbfShield
import FormalInstances.Fusion01

/-!
FormalVariants.Fusion01.V004: a Tier P variant of the fusion-01 shield.

The certificate is an *approach-rate-limited headroom* certificate. It is organised around
headroom values rather than next-state barrier values:

* the current ramp `dIp` is screened first against the ramp room, the smaller of the q0
  headroom and the q95 headroom at the current state;
* only then are the inventory increments compared with the fueling and heating room left at
  the ramped current.

Every increment that moves toward a limit is *taxed*: an increment `x > 0` is charged
`x + x / 2` against the room, so a proposal may use only about two thirds of the headroom in
one step. Moves away from a limit are untaxed. The actuator box is checked through a
magnitude function. The protective fallback is untaxed on every axis and keeps every margin,
so it is certified at every safe state. The variant rejects proposals that land close to a
limit in one step while the reference accepts them (`differs_from_reference`).
-/

namespace FormalVariants.Fusion01.V004

open FormalCore.Shield
open FormalFusion.ToraxCbfShield (ToraxState ToraxActuator ToraxDisturbance SafeEnvelope
  AdmissibleActuator ValidDisturbance WorstCaseSafeNext jointCertValid worstDisturbance
  bGreenwald bBeta bQ0 bQ95 defaultTokamak defaultProtectiveFallback)

/-- Magnitude of an integer increment. -/
def mag (x : Int) : Int := if x < 0 then -x else x

/-- Positive part of an integer increment. -/
def posPart (x : Int) : Int := if 0 < x then x else 0

/-- Approach tax: an increment toward a limit is charged half again its size. -/
def taxed (x : Int) : Int := x + posPart x / 2

/-- Ramp room at the current state: the smaller of the q0 headroom and the q95 headroom,
    both expressed as the largest current ramp they tolerate under worst-case drift. -/
def rampRoom (s : ToraxState) : Int :=
  if s.q0 - 102 ≤ 100 - s.ip then s.q0 - 102 else 100 - s.ip

/-- Fueling room at the ramped current: Greenwald ceiling minus worst-case density load. -/
def fuelRoom (s : ToraxState) (u : ToraxActuator) : Int :=
  (s.ip + u.dIp - 2) - (s.ne + 3)

/-- Heating room at the ramped current: Troyon ceiling minus worst-case thermal load. -/
def heatRoom (s : ToraxState) (u : ToraxActuator) : Int :=
  (2 * (s.ip + u.dIp) - 10) - (s.wTh + 4)

/-- Approach-rate-limited headroom certificate: screen the ramp against the ramp room,
    then charge the taxed inventory increments against the room at the ramped current. -/
def cert (s : ToraxState) (u : ToraxActuator) : Bool :=
  if rampRoom s < taxed u.dIp then false
  else decide (mag u.dFuel ≤ 15 ∧ mag u.dHeat ≤ 20 ∧ mag u.dIp ≤ 10 ∧
               taxed u.dFuel ≤ fuelRoom s u ∧ taxed u.dHeat ≤ heatRoom s u)

def fallback : ToraxState → ToraxActuator := fun _ => defaultProtectiveFallback

def spec : Spec ToraxState ToraxActuator ToraxDisturbance :=
  { FormalInstances.Fusion01.spec defaultTokamak with cert := cert }

/-! ## Helper lemmas -/

theorem mag_bound (x n : Int) (h : mag x ≤ n) : -n ≤ x ∧ x ≤ n := by
  unfold mag at h
  by_cases hx : x < 0
  · simp only [hx, ↓reduceIte] at h
    constructor <;> omega
  · simp only [hx, ↓reduceIte] at h
    constructor <;> omega

theorem le_taxed (x : Int) : x ≤ taxed x := by
  unfold taxed posPart
  by_cases hx : 0 < x
  · simp only [hx, ↓reduceIte] <;> omega
  · simp only [hx, ↓reduceIte] <;> omega

theorem rampRoom_le_q0 (s : ToraxState) : rampRoom s ≤ s.q0 - 102 := by
  unfold rampRoom
  by_cases h : s.q0 - 102 ≤ 100 - s.ip
  · simp only [h, ↓reduceIte] <;> omega
  · simp only [h, ↓reduceIte] <;> omega

theorem rampRoom_le_ip (s : ToraxState) : rampRoom s ≤ 100 - s.ip := by
  unfold rampRoom
  by_cases h : s.q0 - 102 ≤ 100 - s.ip
  · simp only [h, ↓reduceIte] <;> omega
  · simp only [h, ↓reduceIte] <;> omega

theorem le_rampRoom (s : ToraxState) (a : Int) (h1 : a ≤ s.q0 - 102) (h2 : a ≤ 100 - s.ip) :
    a ≤ rampRoom s := by
  unfold rampRoom
  by_cases h : s.q0 - 102 ≤ 100 - s.ip
  · simp only [h, ↓reduceIte] <;> omega
  · simp only [h, ↓reduceIte] <;> omega

/-- What a certified proposal satisfies. -/
theorem cert_spec (s : ToraxState) (u : ToraxActuator) (h : cert s u = true) :
    taxed u.dIp ≤ rampRoom s ∧ mag u.dFuel ≤ 15 ∧ mag u.dHeat ≤ 20 ∧ mag u.dIp ≤ 10 ∧
    taxed u.dFuel ≤ fuelRoom s u ∧ taxed u.dHeat ≤ heatRoom s u := by
  unfold cert at h
  by_cases hlt : rampRoom s < taxed u.dIp
  · exfalso
    simp only [hlt, ↓reduceIte] at h <;> exact absurd h Bool.false_ne_true
  · simp only [hlt, ↓reduceIte, decide_eq_true_eq] at h
    exact ⟨by omega, h⟩

/-- Sufficient conditions for certification. -/
theorem cert_of (s : ToraxState) (u : ToraxActuator) (hr : taxed u.dIp ≤ rampRoom s)
    (hbox : mag u.dFuel ≤ 15 ∧ mag u.dHeat ≤ 20 ∧ mag u.dIp ≤ 10)
    (hf : taxed u.dFuel ≤ fuelRoom s u) (hh : taxed u.dHeat ≤ heatRoom s u) :
    cert s u = true := by
  unfold cert
  have hlt : ¬ rampRoom s < taxed u.dIp := by omega
  simp only [hlt, ↓reduceIte, decide_eq_true_eq]
  exact ⟨hbox.1, hbox.2.1, hbox.2.2, hf, hh⟩

theorem cert_sound (s : ToraxState) (u : ToraxActuator) (h : cert s u = true) :
    AdmissibleActuator defaultTokamak u = true ∧
    (SafeEnvelope defaultTokamak s → ∀ d, ValidDisturbance defaultTokamak d →
      SafeEnvelope defaultTokamak (FormalFusion.ToraxCbfShield.step s u d)) := by
  obtain ⟨hr, hf, hh, hi, hF, hH⟩ := cert_spec s u h
  obtain ⟨hf1, hf2⟩ := mag_bound _ _ hf
  obtain ⟨hh1, hh2⟩ := mag_bound _ _ hh
  obtain ⟨hi1, hi2⟩ := mag_bound _ _ hi
  have tI := le_taxed u.dIp
  have tF := le_taxed u.dFuel
  have tH := le_taxed u.dHeat
  have r1 := rampRoom_le_q0 s
  have r2 := rampRoom_le_ip s
  unfold fuelRoom at hF
  unfold heatRoom at hH
  refine ⟨?_, fun _ d hd => ?_⟩
  · unfold AdmissibleActuator
    rw [decide_eq_true_eq]
    unfold defaultTokamak
    dsimp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · simp only [ValidDisturbance, defaultTokamak] at hd
    obtain ⟨d1, d2, d3⟩ := hd
    simp only [SafeEnvelope, bGreenwald, bBeta, bQ0, bQ95, FormalFusion.ToraxCbfShield.step,
      defaultTokamak]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- The protective fallback is untaxed on every axis and keeps every margin, so it is
    certified at every safe state. -/
theorem fallback_cert (s : ToraxState) (hs : SafeEnvelope defaultTokamak s) :
    cert s defaultProtectiveFallback = true := by
  simp only [SafeEnvelope, bGreenwald, bBeta, bQ0, bQ95, defaultTokamak] at hs
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have t2 : taxed (-2) = -2 := by decide
  have t5 : taxed (-5) = -5 := by decide
  have t8 : taxed (-8) = -8 := by decide
  refine cert_of s defaultProtectiveFallback ?_ (by decide) ?_ ?_
  · show taxed (-2) ≤ rampRoom s
    rw [t2]
    exact le_rampRoom s (-2) (by omega) (by omega)
  · show taxed (-5) ≤ (s.ip + -2 - 2) - (s.ne + 3)
    rw [t5]
    omega
  · show taxed (-8) ≤ (2 * (s.ip + -2) - 10) - (s.wTh + 4)
    rw [t8]
    omega

/-! ## The four obligations -/

theorem sound : CertSound spec :=
  fun s u h => cert_sound s u h

theorem viable : Viable spec fallback :=
  fun s hs => fallback_cert s hs

def witnessState : ToraxState := ⟨50, 100, 80, 150⟩

def zeroAction : ToraxActuator := ⟨0, 0, 0⟩

def zeroDist : ToraxDisturbance := ⟨0, 0, 0⟩

theorem permissiveAt : PermissiveAt spec fallback witnessState :=
  ⟨(by decide : SafeEnvelope defaultTokamak witnessState), zeroAction,
    (by decide : cert witnessState zeroAction = true),
    zeroDist, (by decide : ValidDisturbance defaultTokamak zeroDist),
    (by decide : FormalFusion.ToraxCbfShield.step witnessState zeroAction zeroDist ≠
      FormalFusion.ToraxCbfShield.step witnessState (fallback witnessState) zeroDist)⟩

theorem permissive : Permissive spec fallback := by
  obtain ⟨hs, a, ha⟩ := permissiveAt
  exact ⟨_, a, hs, ha⟩

theorem dist_nonempty : DistNonempty spec :=
  ⟨zeroDist, (by decide : ValidDisturbance defaultTokamak zeroDist)⟩

theorem certified : Certified spec fallback :=
  ⟨sound, viable, permissive, dist_nonempty⟩

/-! ## Relation to the reference certificate -/

/-- At safe states the variant only ever accepts what the reference accepts. -/
theorem cert_le_reference (s : ToraxState) (u : ToraxActuator)
    (hs : SafeEnvelope defaultTokamak s) (h : cert s u = true) :
    jointCertValid defaultTokamak s u = true := by
  obtain ⟨hA, hS⟩ := cert_sound s u h
  have hw := hS hs (worstDisturbance defaultTokamak)
    (by decide : ValidDisturbance defaultTokamak (worstDisturbance defaultTokamak))
  unfold jointCertValid
  rw [Bool.and_eq_true]
  refine ⟨hA, ?_⟩
  unfold WorstCaseSafeNext
  rw [decide_eq_true_eq]
  exact hw

/-- Safe state with Greenwald margin 8: fueling room 5 at constant current. -/
def midGreenwaldState : ToraxState := ⟨70, 100, 80, 150⟩

/-- Fueling that lands exactly on the Greenwald limit under worst-case drift. -/
def fullFuel : ToraxActuator := ⟨5, 0, 0⟩

/-- Safe state two units below the Greenwald limit. -/
def nearGreenwaldState : ToraxState := ⟨76, 100, 80, 150⟩

/-- A pure current ramp-up with no fueling. -/
def pureRampUp : ToraxActuator := ⟨0, 0, 5⟩

/-- The taxed increment refuses a boundary-landing fueling that the reference accepts, while
    a ramp-up that rebuilds the Greenwald margin passes both certificates. -/
theorem differs_from_reference :
    SafeEnvelope defaultTokamak midGreenwaldState ∧
    jointCertValid defaultTokamak midGreenwaldState fullFuel = true ∧
    cert midGreenwaldState fullFuel = false ∧
    SafeEnvelope defaultTokamak nearGreenwaldState ∧
    jointCertValid defaultTokamak nearGreenwaldState pureRampUp = true ∧
    cert nearGreenwaldState pureRampUp = true := by
  decide

/-- Closed-loop safety and admissibility at every step, from the generic theorem. -/
theorem shielded_trajectory_safe (uProp : Nat → ToraxActuator) (d : Nat → ToraxDisturbance)
    (hDist : ∀ t, ValidDisturbance defaultTokamak (d t)) (s0 : ToraxState)
    (hSafe0 : SafeEnvelope defaultTokamak s0) :
    ∀ t, SafeEnvelope defaultTokamak (trajectory spec uProp fallback d s0 t) ∧
      AdmissibleActuator defaultTokamak
        (gate spec (trajectory spec uProp fallback d s0 t) (uProp t)
          (fallback (trajectory spec uProp fallback d s0 t))) = true :=
  certified.trajectory_safe uProp d hDist s0 hSafe0

end FormalVariants.Fusion01.V004
