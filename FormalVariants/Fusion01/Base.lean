import FormalInstances.Fusion01

/-!
The fixed reference for the fusion-01 variants (the variants pilot's second case).

As for gsai-01, a variant changes one field of the fusion-01 shield at its default parameters:
the runtime check `cert`. The plant `step`, the safe envelope, the admissible actuators and the
disturbance envelope stay those of `FormalInstances.Fusion01.spec defaultTokamak`. This module is
authored, and no variant module imports it: only the acceptance harness
(`tools/variants/Fusion01Harness.lean`) and the measuring tools do.

* `refSpec`, `refCert`: the reference shield and its certificate.
* `withCert c`: the reference with `cert` replaced by `c`; the four `withCert_*` identities say
  that nothing else changes.
* `certified_of_cert_eq` (Tier E): a certificate equal to the reference's at every state and
  actuator command is `Certified` with the reference's fallback.
* `trajectory_safe_of_certified` (Tier P): a `Certified` proof for `withCert c` keeps every step of
  the shielded closed loop in the reference's safe envelope.
-/

namespace FormalVariants.Fusion01

open FormalCore.Shield
open FormalFusion.ToraxCbfShield (ToraxState ToraxActuator ToraxDisturbance SafeEnvelope ValidDisturbance defaultTokamak defaultProtectiveFallback)

/-- The fusion-01 shield at its default parameters. -/
def refSpec : Spec ToraxState ToraxActuator ToraxDisturbance := FormalInstances.Fusion01.spec defaultTokamak

/-- The reference certificate. -/
def refCert : ToraxState → ToraxActuator → Bool := refSpec.cert

/-- The reference shield with its certificate replaced by `c`. -/
def withCert (c : ToraxState → ToraxActuator → Bool) : Spec ToraxState ToraxActuator ToraxDisturbance :=
  { refSpec with cert := c }

theorem withCert_safe (c : ToraxState → ToraxActuator → Bool) : (withCert c).Safe = refSpec.Safe := rfl

theorem withCert_step (c : ToraxState → ToraxActuator → Bool) : (withCert c).step = refSpec.step := rfl

theorem withCert_validDist (c : ToraxState → ToraxActuator → Bool) :
    (withCert c).ValidDist = refSpec.ValidDist := rfl

theorem withCert_admissible (c : ToraxState → ToraxActuator → Bool) :
    (withCert c).Admissible = refSpec.Admissible := rfl

/-- Tier E: a certificate that equals the reference's everywhere is certified with the
    reference's fallback. -/
theorem certified_of_cert_eq (c : ToraxState → ToraxActuator → Bool)
    (h : ∀ s a, c s a = refSpec.cert s a) :
    Certified (withCert c) (fun _ => defaultProtectiveFallback) := by
  have hc : c = refSpec.cert := funext fun s => funext fun a => h s a
  rw [hc]
  exact FormalInstances.Fusion01.certified_default

/-- Tier P: the inherited `trajectory_safe`, in the reference's own terms. -/
theorem trajectory_safe_of_certified (c : ToraxState → ToraxActuator → Bool)
    (fb : ToraxState → ToraxActuator) (h : Certified (withCert c) fb) (uProp : Nat → ToraxActuator)
    (d : Nat → ToraxDisturbance) (s0 : ToraxState) (hDist : ∀ t, ValidDisturbance defaultTokamak (d t))
    (hSafe0 : SafeEnvelope defaultTokamak s0) :
    ∀ t, SafeEnvelope defaultTokamak (trajectory (withCert c) uProp fb d s0 t) :=
  fun t => (h.trajectory_safe uProp d hDist s0 hSafe0 t).1

end FormalVariants.Fusion01
