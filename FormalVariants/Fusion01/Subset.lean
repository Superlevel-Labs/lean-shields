import FormalVariants.Fusion01.Base

/-!
A property that every sound certificate of the fusion-01 case has (variants pilot; authored, not a
variant; added on 2026-11-10 after the review of the pilot at `93b3bcd`, which wrote the proof).

At a safe state, a certificate that is sound for the reference's plant, safe envelope, admissible
commands and disturbance envelope passes only commands that the reference certificate passes. The
reference, `jointCertValid`, accepts exactly the admissible commands whose next state is safe
under the worst disturbance. Soundness gives admissibility, and at a safe state it gives a safe
next state under every valid disturbance, of which the worst is one.

So a Tier P variant of this case can differ from the reference, at safe states, only by refusing
more. The theorem uses nothing about a particular variant: `FormalVariants.Fusion01.V004` proves
the same statement of itself (`cert_le_reference`), and this is that proof with the variant's
soundness replaced by a hypothesis. No variant module imports this one, and none was changed for
it. It says nothing at an unsafe state, where soundness asks only for an admissible command.
-/

namespace FormalVariants.Fusion01

open FormalCore.Shield
open FormalFusion.ToraxCbfShield (ToraxState ToraxActuator SafeEnvelope ValidDisturbance defaultTokamak jointCertValid
  worstDisturbance WorstCaseSafeNext)

/-- At a safe state, a sound certificate of the case passes only what the reference passes. -/
theorem cert_le_reference_of_sound (c : ToraxState → ToraxActuator → Bool) (sound : CertSound (withCert c))
    (s : ToraxState) (u : ToraxActuator) (hs : SafeEnvelope defaultTokamak s) (hc : c s u = true) :
    jointCertValid defaultTokamak s u = true := by
  obtain ⟨ha, hnext⟩ := sound s u hc
  have hw := hnext hs (worstDisturbance defaultTokamak)
    (by decide : ValidDisturbance defaultTokamak (worstDisturbance defaultTokamak))
  unfold jointCertValid
  rw [Bool.and_eq_true]
  refine ⟨ha, ?_⟩
  unfold WorstCaseSafeNext
  rw [decide_eq_true_eq]
  exact hw

end FormalVariants.Fusion01
