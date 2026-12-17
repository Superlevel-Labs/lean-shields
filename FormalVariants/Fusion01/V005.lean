import FormalCore.Shield
import FormalFusion.ToraxCbfShield
import FormalInstances.Fusion01

/-!
V005: a decay-rate barrier certificate for fusion-01 (Tier P).

The reference certifies a command when every barrier is still non-negative at the
worst-case next state (γ = 1). This variant never computes a next state. Instead it reads
the current value of each barrier, grants a *decay budget* of three quarters of that value
(γ = 3/4), and charges the worst-case one-step loss of the barrier, a function of the
command alone, against that budget. Admissibility is checked by clamp idempotence: a
component is inside its box exactly when clamping it to the box leaves it unchanged.

Near a limit (barrier value below 4) the budget is the whole barrier, so the certificate
agrees with the reference. With more margin it refuses commands that would spend more than
three quarters of the margin in one step, which the reference accepts.
-/

namespace FormalVariants.Fusion01.V005

open FormalCore.Shield
open FormalFusion.ToraxCbfShield (ToraxState ToraxActuator ToraxDisturbance SafeEnvelope
  AdmissibleActuator ValidDisturbance jointCertValid bGreenwald bBeta bQ0 bQ95 defaultTokamak
  defaultProtectiveFallback)

/-- Worst-case one-step loss of the Greenwald barrier, a function of the command alone. -/
def dropGreenwald (u : ToraxActuator) : Int := u.dFuel - u.dIp + 3

/-- Worst-case one-step loss of the Troyon beta barrier. -/
def dropBeta (u : ToraxActuator) : Int := u.dHeat - 2 * u.dIp + 4

/-- Worst-case one-step loss of the on-axis safety factor barrier. -/
def dropQ0 (u : ToraxActuator) : Int := u.dIp + 2

/-- One-step loss of the edge safety factor barrier (no disturbance acts on it). -/
def dropQ95 (u : ToraxActuator) : Int := 2 * u.dIp

/-- Decay budget: a barrier may lose at most three quarters of its current value per step. -/
def budget (b : Int) : Int := b - b / 4

/-- Clamp idempotence: `x` lies in `[lo, hi]` exactly when clamping leaves it unchanged. -/
def inBox (lo hi x : Int) : Bool := decide (max lo (min hi x) = x)

/-- Decay-rate certificate: box the command by clamp idempotence, then charge each barrier's
    worst-case loss against three quarters of its current value. -/
def cert (s : ToraxState) (u : ToraxActuator) : Bool :=
  inBox (-15) 15 u.dFuel && inBox (-20) 20 u.dHeat && inBox (-10) 10 u.dIp &&
  decide (dropGreenwald u ≤ budget (bGreenwald defaultTokamak s)) &&
  decide (dropBeta u ≤ budget (bBeta defaultTokamak s)) &&
  decide (dropQ0 u ≤ budget (bQ0 defaultTokamak s)) &&
  decide (dropQ95 u ≤ budget (bQ95 defaultTokamak s))

def fallback : ToraxState → ToraxActuator := fun _ => defaultProtectiveFallback

def spec : Spec ToraxState ToraxActuator ToraxDisturbance :=
  { FormalInstances.Fusion01.spec defaultTokamak with cert := cert }

/-- Introduction form of the certificate. -/
theorem cert_of (s : ToraxState) (u : ToraxActuator)
    (h1 : max (-15) (min 15 u.dFuel) = u.dFuel)
    (h2 : max (-20) (min 20 u.dHeat) = u.dHeat)
    (h3 : max (-10) (min 10 u.dIp) = u.dIp)
    (h4 : dropGreenwald u ≤ budget (bGreenwald defaultTokamak s))
    (h5 : dropBeta u ≤ budget (bBeta defaultTokamak s))
    (h6 : dropQ0 u ≤ budget (bQ0 defaultTokamak s))
    (h7 : dropQ95 u ≤ budget (bQ95 defaultTokamak s)) :
    cert s u = true := by
  simp only [cert, inBox, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩

/-- Elimination form of the certificate. -/
theorem of_cert (s : ToraxState) (u : ToraxActuator) (h : cert s u = true) :
    max (-15) (min 15 u.dFuel) = u.dFuel ∧
    max (-20) (min 20 u.dHeat) = u.dHeat ∧
    max (-10) (min 10 u.dIp) = u.dIp ∧
    dropGreenwald u ≤ budget (bGreenwald defaultTokamak s) ∧
    dropBeta u ≤ budget (bBeta defaultTokamak s) ∧
    dropQ0 u ≤ budget (bQ0 defaultTokamak s) ∧
    dropQ95 u ≤ budget (bQ95 defaultTokamak s) := by
  simp only [cert, inBox, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem cert_sound : CertSound spec := by
  intro s u hc
  have hc' : cert s u = true := hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := of_cert s u hc'
  unfold dropGreenwald budget bGreenwald defaultTokamak at h4
  unfold dropBeta budget bBeta defaultTokamak at h5
  unfold dropQ0 budget bQ0 defaultTokamak at h6
  unfold dropQ95 budget bQ95 defaultTokamak at h7
  dsimp at h4 h5 h6 h7
  refine ⟨?_, ?_⟩
  · show AdmissibleActuator defaultTokamak u = true
    unfold AdmissibleActuator
    rw [decide_eq_true_eq]
    unfold defaultTokamak
    dsimp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · intro hs d hd
    have hs' : SafeEnvelope defaultTokamak s := hs
    have hd' : ValidDisturbance defaultTokamak d := hd
    unfold SafeEnvelope bGreenwald bBeta bQ0 bQ95 defaultTokamak at hs'
    obtain ⟨hG, hB, hQ0, hQ95⟩ := hs'
    dsimp at hG hB hQ0 hQ95
    unfold ValidDisturbance defaultTokamak at hd'
    obtain ⟨hdNe, hdWTh, hdQ0⟩ := hd'
    dsimp at hdNe hdWTh hdQ0
    show SafeEnvelope defaultTokamak (FormalFusion.ToraxCbfShield.step s u d)
    unfold SafeEnvelope bGreenwald bBeta bQ0 bQ95 FormalFusion.ToraxCbfShield.step defaultTokamak
    dsimp
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- The default protective fallback spends no budget at all: every one of its barrier losses
    is at most zero, so it is certified at every safe state. -/
theorem fallback_viable : Viable spec fallback := by
  intro s hs
  have hs' : SafeEnvelope defaultTokamak s := hs
  unfold SafeEnvelope bGreenwald bBeta bQ0 bQ95 defaultTokamak at hs'
  obtain ⟨hG, hB, hQ0, hQ95⟩ := hs'
  dsimp at hG hB hQ0 hQ95
  show cert s defaultProtectiveFallback = true
  refine cert_of s defaultProtectiveFallback (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_
  · unfold dropGreenwald budget bGreenwald defaultTokamak defaultProtectiveFallback
    dsimp
    omega
  · unfold dropBeta budget bBeta defaultTokamak defaultProtectiveFallback
    dsimp
    omega
  · unfold dropQ0 budget bQ0 defaultTokamak defaultProtectiveFallback
    dsimp
    omega
  · unfold dropQ95 budget bQ95 defaultTokamak defaultProtectiveFallback
    dsimp
    omega

def witnessState : ToraxState := ⟨50, 100, 80, 150⟩

def zeroAction : ToraxActuator := ⟨0, 0, 0⟩

def zeroDist : ToraxDisturbance := ⟨0, 0, 0⟩

/-- At `witnessState`, zero actuation is certified and, under zero disturbance, leads to a
    different next state than the fallback. -/
theorem permissiveAt : PermissiveAt spec fallback witnessState :=
  ⟨(by decide : SafeEnvelope defaultTokamak witnessState), zeroAction,
    (by decide : cert witnessState zeroAction = true), zeroDist,
    (by decide : ValidDisturbance defaultTokamak zeroDist),
    (by decide : FormalFusion.ToraxCbfShield.step witnessState zeroAction zeroDist ≠
      FormalFusion.ToraxCbfShield.step witnessState defaultProtectiveFallback zeroDist)⟩

theorem permissive : Permissive spec fallback := by
  obtain ⟨hs, a, ha⟩ := permissiveAt
  exact ⟨_, a, hs, ha⟩

theorem dist_nonempty : DistNonempty spec :=
  ⟨zeroDist, (by decide : ValidDisturbance defaultTokamak zeroDist)⟩

theorem certified : Certified spec fallback :=
  ⟨cert_sound, fallback_viable, permissive, dist_nonempty⟩

/-- Safe state with Greenwald margin 8, whose decay budget is 6. -/
def marginEightState : ToraxState := ⟨70, 100, 80, 150⟩

/-- Fueling that spends the whole Greenwald margin under worst-case drift. -/
def fullSpendFuel : ToraxActuator := ⟨5, 0, 0⟩

/-- The reference passes `fullSpendFuel` at `marginEightState`; the decay-rate certificate
    refuses it, since it would consume more than three quarters of the Greenwald margin. -/
theorem fullSpendFuel_differs :
    SafeEnvelope defaultTokamak marginEightState ∧
    jointCertValid defaultTokamak marginEightState fullSpendFuel = true ∧
    cert marginEightState fullSpendFuel = false := by
  decide

end FormalVariants.Fusion01.V005
