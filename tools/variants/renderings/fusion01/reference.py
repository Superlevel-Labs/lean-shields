"""The fusion-01 reference shield at its default parameters, in the renderings' Python subset.

Authored by hand from `FormalFusion.ToraxCbfShield.jointCertValid defaultTokamak` and
`defaultProtectiveFallback`. It is the control of the differential check (it must agree with
Lean's reference at every point) and the reference of H2-Py. It is never shown to the model.
"""


def admissible(d_fuel, d_heat, d_ip):
    return -15 <= d_fuel and d_fuel <= 15 and -20 <= d_heat and d_heat <= 20 and -10 <= d_ip and d_ip <= 10


def worst_case_safe_next(ne, w_th, ip, q0, d_fuel, d_heat, d_ip):
    ne_next = ne + d_fuel + 3
    w_th_next = w_th + d_heat + 4
    ip_next = ip + d_ip
    q0_next = q0 - d_ip - 2
    greenwald = 1 * ip_next - ne_next - 2
    beta = 2 * ip_next - w_th_next - 10
    q95 = 400 - 2 * ip_next - 200
    return 0 <= greenwald and 0 <= beta and 0 <= q0_next - 100 and 0 <= q95


def cert(ne, w_th, ip, q0, d_fuel, d_heat, d_ip):
    return admissible(d_fuel, d_heat, d_ip) and worst_case_safe_next(ne, w_th, ip, q0, d_fuel, d_heat, d_ip)


def fallback(ne, w_th, ip, q0):
    return (-5, -8, -2)
