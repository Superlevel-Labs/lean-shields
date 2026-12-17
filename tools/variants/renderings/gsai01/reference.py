"""The gsai-01 reference shield at its default parameters, in the renderings' Python subset.

Authored by hand from `FormalSafeguardedAI.SimplexShield.certificateValid standardWorld` and the
reference's fallback. It is the control of the differential check (it must agree with Lean's
reference at every point) and the reference of H2-Py. It is never shown to the model.
"""


def barrier(x):
    return x - 100


def cert(x, u):
    in_box = -20 <= u and u <= 20
    return in_box and barrier(x + u - 5) * 2 >= (2 - 1) * barrier(x)


def fallback(x):
    return 5
