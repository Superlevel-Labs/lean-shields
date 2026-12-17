import FormalCore.Shield
import FormalFusion.ToraxCbfShield
import FormalInstances.Fusion01

/-!
# fusion-01, Tier P variant V003: a staged, ramp-aware headroom certificate

The reference certificate forms the worst-case next state and evaluates the four barriers
there. This variant never forms a next state. It is a decision tree:

1. three magnitude gates on the actuator (`natAbs` bounds); any failure rejects at once;
2. a branch on the sign of the current ramp `dIp`:
   * ramp-up (`0 < dIp`): the proposal pays for `q0` and `q95`, but gets **no credit** for the
     Greenwald and Troyon ceilings the extra current would buy; the density and heat
     headroom must cover the fueling/heating plus the worst disturbance on their own;
   * hold or ramp-down (`dIp ≤ 0`): exact headroom accounting for the three barriers that can
     move, with the `q95` check dropped since `ip` cannot increase.

At safe states it certifies a subset of what the reference certifies, differing exactly on
ramp-up proposals that lean on the current-coupling credit near the Greenwald or beta
boundary (`differs_from_reference`). The default protective fallback is ramp-down with zero
net headroom consumption, so it is certified at every safe state.
-/

namespace FormalVariants.Fusion01.V003

open FormalCore.Shield
open FormalFusion.ToraxCbfShield (ToraxState ToraxActuator ToraxDisturbance
  SafeEnvelope AdmissibleActuator ValidDisturbance jointCertValid
  bGreenwald bBeta bQ0 bQ95 defaultTokamak defaultProtectiveFallback)

/-- Staged certificate: magnitude gates, then a ramp-sign branch with headroom accounting. -/
def cert (s : ToraxState) (u : ToraxActuator) : Bool :=
  if 15 < u.dFuel.natAbs then false
  else if 20 < u.dHeat.natAbs then false
  else if 10 < u.dIp.natAbs then false
  else if 0 < u.dIp then
    decide (u.dFuel + 5 ≤ s.ip - s.ne ∧
            u.dHeat + 14 ≤ 2 * s.ip - s.wTh ∧
            u.dIp + 102 ≤ s.q0 ∧
            2 * (s.ip + u.dIp) ≤ 200)
  else
    decide (u.dFuel - u.dIp + 5 ≤ s.ip - s.ne ∧
            u.dHeat - 2 * u.dIp + 14 ≤ 2 * s.ip - s.wTh ∧
            u.dIp + 102 ≤ s.q0)

def fallback : ToraxState → ToraxActuator := fun _ => defaultProtectiveFallback

def spec : Spec ToraxState ToraxActuator ToraxDisturbance :=
  { FormalInstances.Fusion01.spec defaultTokamak with cert := cert }

/-- What a certified command satisfies: the actuator box, exact headroom for `q0`, `ne`
    and `wTh`, and the `q95` headroom whenever the current ramps up. -/
theorem cert_spec (s : ToraxState) (u : ToraxActuator) (h : cert s u = true) :
    (-15 ≤ u.dFuel ∧ u.dFuel ≤ 15 ∧ -20 ≤ u.dHeat ∧ u.dHeat ≤ 20 ∧
      -10 ≤ u.dIp ∧ u.dIp ≤ 10) ∧
    u.dIp + 102 ≤ s.q0 ∧
    u.dFuel - u.dIp + 5 ≤ s.ip - s.ne ∧
    u.dHeat - 2 * u.dIp + 14 ≤ 2 * s.ip - s.wTh ∧
    (0 < u.dIp → 2 * (s.ip + u.dIp) ≤ 200) := by
  unfold cert at h
  by_cases hF : 15 < u.dFuel.natAbs
  · simp only [hF, ↓reduceIte, Bool.false_eq_true] at h
  by_cases hH : 20 < u.dHeat.natAbs
  · simp only [hF, hH, ↓reduceIte, Bool.false_eq_true] at h
  by_cases hI : 10 < u.dIp.natAbs
  · simp only [hF, hH, hI, ↓reduceIte, Bool.false_eq_true] at h
  by_cases hpos : 0 < u.dIp
  · simp only [hF, hH, hI, hpos, ↓reduceIte, decide_eq_true_eq] at h
    obtain ⟨hG, hB, hQ0, hQ95⟩ := h
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, fun _ => ?_⟩ <;> omega
  · simp only [hF, hH, hI, hpos, ↓reduceIte, decide_eq_true_eq] at h
    obtain ⟨hG, hB, hQ0⟩ := h
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, fun hp => ?_⟩ <;> omega

/-- Sufficient conditions for certification, stated on the raw fields. -/
theorem cert_of (s : ToraxState) (u : ToraxActuator)
    (hF : u.dFuel.natAbs ≤ 15) (hH : u.dHeat.natAbs ≤ 20) (hI : u.dIp.natAbs ≤ 10)
    (hQ0 : u.dIp + 102 ≤ s.q0)
    (hG : u.dFuel - u.dIp + 5 ≤ s.ip - s.ne)
    (hB : u.dHeat - 2 * u.dIp + 14 ≤ 2 * s.ip - s.wTh)
    (hG' : 0 < u.dIp → u.dFuel + 5 ≤ s.ip - s.ne)
    (hB' : 0 < u.dIp → u.dHeat + 14 ≤ 2 * s.ip - s.wTh)
    (hQ95 : 0 < u.dIp → 2 * (s.ip + u.dIp) ≤ 200) :
    cert s u = true := by
  unfold cert
  by_cases hF' : 15 < u.dFuel.natAbs
  · exfalso
    omega
  by_cases hH' : 20 < u.dHeat.natAbs
  · exfalso
    omega
  by_cases hI' : 10 < u.dIp.natAbs
  · exfalso
    omega
  by_cases hpos : 0 < u.dIp
  · simp only [hF', hH', hI', hpos, ↓reduceIte]
    exact decide_eq_true ⟨hG' hpos, hB' hpos, hQ0, hQ95 hpos⟩
  · simp only [hF', hH', hI', hpos, ↓reduceIte]
    exact decide_eq_true ⟨hG, hB, hQ0⟩

theorem cert_sound : CertSound spec := by
  intro s u hc
  have hc' : cert s u = true := hc
  obtain ⟨hBox, hQ0, hG, hB, hQ95⟩ := cert_spec s u hc'
  refine ⟨?_, fun hs d hd => ?_⟩
  · show AdmissibleActuator defaultTokamak u = true
    unfold AdmissibleActuator
    rw [decide_eq_true_eq]
    exact hBox
  · have hs' : SafeEnvelope defaultTokamak s := hs
    have hd' : ValidDisturbance defaultTokamak d := hd
    clear hs hd hc hc'
    show SafeEnvelope defaultTokamak (FormalFusion.ToraxCbfShield.step s u d)
    obtain ⟨hsG, hsB, hsQ0, hsQ95⟩ := hs'
    obtain ⟨hdNe, hdWTh, hdQ0⟩ := hd'
    simp only [SafeEnvelope, bGreenwald, bBeta, bQ0, bQ95, FormalFusion.ToraxCbfShield.step,
      defaultTokamak] at hsG hsB hsQ0 hsQ95 hdNe hdWTh hdQ0 ⊢
    have hq95 : 2 * (s.ip + u.dIp) ≤ 200 := by
      by_cases hpos : 0 < u.dIp
      · exact hQ95 hpos
      · omega
    clear hQ95
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem fallback_viable : Viable spec fallback := by
  intro s hs
  have hs' : SafeEnvelope defaultTokamak s := hs
  clear hs
  show cert s defaultProtectiveFallback = true
  obtain ⟨hG, hB, hQ0, hQ95⟩ := hs'
  simp only [bGreenwald, bBeta, bQ0, bQ95, defaultTokamak] at hG hB hQ0 hQ95
  refine cert_of s defaultProtectiveFallback (by decide) (by decide) (by decide) ?_ ?_ ?_
    (fun hpos => absurd hpos (by decide)) (fun hpos => absurd hpos (by decide))
    (fun hpos => absurd hpos (by decide)) <;>
    simp only [defaultProtectiveFallback] <;>
    omega

def witnessState : ToraxState := ⟨50, 100, 80, 150⟩

def zeroAction : ToraxActuator := ⟨0, 0, 0⟩

def zeroDist : ToraxDisturbance := ⟨0, 0, 0⟩

/-- At a safe state, zero actuation is certified and, under zero disturbance, leads to a
    different next state than the fallback. -/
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
  ⟨cert_sound, fallback_viable, permissive, dist_nonempty⟩

/-- Safe state two units below the Greenwald limit. -/
def nearGreenwaldState : ToraxState := ⟨76, 100, 80, 150⟩

/-- A pure current ramp-up with no fueling. -/
def pureRampUp : ToraxActuator := ⟨0, 0, 5⟩

/-- Behavioural difference from the reference: at `nearGreenwaldState`, the reference credits
    the ramp with a higher Greenwald ceiling and accepts `pureRampUp`; this certificate
    takes no credit for the ramp and rejects it. -/
theorem differs_from_reference :
    SafeEnvelope defaultTokamak nearGreenwaldState ∧
    jointCertValid defaultTokamak nearGreenwaldState pureRampUp = true ∧
    cert nearGreenwaldState pureRampUp = false := by
  decide

end FormalVariants.Fusion01.V003
