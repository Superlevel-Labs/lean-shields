import FormalCore.Shield
import FormalFusion.ToraxCbfShield
import FormalInstances.Fusion01

/-!
V001: a slack-list formulation of the fusion-01 runtime certificate.

Instead of checking the actuator box and then the four barriers at the worst-case next
state, this variant computes the ten slack quantities (six box slacks, four barrier slacks
at the worst-case next state) as a list of integers and accepts exactly when every slack
is non-negative. `cert_eq` shows it agrees with `jointCertValid defaultTokamak` everywhere.
-/

namespace FormalVariants.Fusion01.V001

open FormalFusion.ToraxCbfShield (ToraxState ToraxActuator defaultTokamak
  jointCertValid AdmissibleActuator WorstCaseSafeNext bGreenwald bBeta bQ0 bQ95)

/-- The ten slacks: box slacks for fuel, heat and current, then the Greenwald, beta,
    `q0` and `q95` slacks at the worst-case next state. -/
def slacks (s : ToraxState) (u : ToraxActuator) : List Int :=
  let ipNext := s.ip + u.dIp
  [ u.dFuel + 15, 15 - u.dFuel,
    u.dHeat + 20, 20 - u.dHeat,
    u.dIp + 10, 10 - u.dIp,
    ipNext - s.ne - u.dFuel - 5,
    2 * ipNext - s.wTh - u.dHeat - 14,
    s.q0 - u.dIp - 102,
    100 - ipNext ]

/-- Accept exactly when every slack is non-negative. -/
def cert (s : ToraxState) (u : ToraxActuator) : Bool :=
  (slacks s u).all (fun m => decide (0 ≤ m))

theorem cert_eq : ∀ s a, cert s a = (FormalInstances.Fusion01.spec defaultTokamak).cert s a := by
  intro s a
  show cert s a = jointCertValid defaultTokamak s a
  refine Bool.eq_iff_iff.mpr ?_
  unfold jointCertValid AdmissibleActuator WorstCaseSafeNext
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  unfold cert slacks
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  unfold bGreenwald bBeta bQ0 bQ95 FormalFusion.ToraxCbfShield.step
    FormalFusion.ToraxCbfShield.worstDisturbance defaultTokamak
  dsimp
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> omega
  · intro h
    obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7, h8, h9, h10⟩ := h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end FormalVariants.Fusion01.V001
