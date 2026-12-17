import FormalInstances.Gsai01

/-!
The fixed reference for the gsai-01 variants (the variants pilot).

A variant changes one field of the gsai-01 shield at its default parameters: the runtime check
`cert`. The plant `step`, the safe set, the admissible actions and the disturbance envelope stay
those of `FormalInstances.Gsai01.spec standardWorld`. This module names that reference and states
what a variant inherits from it. It is authored, not generated, and no variant module imports it:
only the acceptance harness (`tools/variants/Gsai01Harness.lean`) and the measuring tools do.

* `refSpec`, `refCert`: the reference shield and its certificate.
* `withCert c`: the reference with `cert` replaced by `c`. The four `withCert_*` identities say
  that nothing else changes.
* `certified_of_cert_eq` (Tier E): a certificate equal to the reference's at every state and
  action is `Certified` with the reference's fallback `5`.
* `trajectory_safe_of_certified` (Tier P): a `Certified` proof for `withCert c` gives safety at
  every step of the shielded closed loop, stated with the reference's own `Safe` and envelope.
-/

namespace FormalVariants.Gsai01

open FormalCore.Shield
open FormalSafeguardedAI.SimplexShield (Safe standardWorld)

/-- The gsai-01 shield at its default parameters. -/
def refSpec : Spec Int Int Int := FormalInstances.Gsai01.spec standardWorld

/-- The reference certificate. -/
def refCert : Int → Int → Bool := refSpec.cert

/-- The reference shield with its certificate replaced by `c`. -/
def withCert (c : Int → Int → Bool) : Spec Int Int Int := { refSpec with cert := c }

theorem withCert_safe (c : Int → Int → Bool) : (withCert c).Safe = refSpec.Safe := rfl

theorem withCert_step (c : Int → Int → Bool) : (withCert c).step = refSpec.step := rfl

theorem withCert_validDist (c : Int → Int → Bool) :
    (withCert c).ValidDist = refSpec.ValidDist := rfl

theorem withCert_admissible (c : Int → Int → Bool) :
    (withCert c).Admissible = refSpec.Admissible := rfl

/-- Tier E: a certificate that equals the reference's everywhere is certified with the
    reference's fallback. -/
theorem certified_of_cert_eq (c : Int → Int → Bool) (h : ∀ s a, c s a = refSpec.cert s a) :
    Certified (withCert c) (fun _ => 5) := by
  have hc : c = refSpec.cert := funext fun s => funext fun a => h s a
  rw [hc]
  exact FormalInstances.Gsai01.certified_standard

/-- Tier P: the inherited `trajectory_safe`, in the reference's own terms. Whatever `c` and `fb`
    are, a `Certified` proof keeps every step of the shielded closed loop in the reference's safe
    set, under every disturbance sequence within the reference's envelope. -/
theorem trajectory_safe_of_certified (c : Int → Int → Bool) (fb : Int → Int)
    (h : Certified (withCert c) fb) (uProp : Nat → Int) (d : Nat → Int) (s0 : Int)
    (hDist : ∀ t, d t ≤ standardWorld.dWorst) (hSafe0 : Safe standardWorld s0) :
    ∀ t, Safe standardWorld (trajectory (withCert c) uProp fb d s0 t) :=
  fun t => (h.trajectory_safe uProp d hDist s0 hSafe0 t).1

end FormalVariants.Gsai01
