"""Transliteration of FormalVariants.Fusion01.V005 (fusion-01 decay-rate barrier certificate)."""


def b_greenwald(ne, w_th, ip, q0):
    return 1 * ip - ne - 2


def b_beta(ne, w_th, ip, q0):
    return 2 * ip - w_th - 10


def b_q0(ne, w_th, ip, q0):
    return q0 - 100


def b_q95(ne, w_th, ip, q0):
    return (400 - 2 * ip) - 200


def drop_greenwald(d_fuel, d_heat, d_ip):
    return d_fuel - d_ip + 3


def drop_beta(d_fuel, d_heat, d_ip):
    return d_heat - 2 * d_ip + 4


def drop_q0(d_fuel, d_heat, d_ip):
    return d_ip + 2


def drop_q95(d_fuel, d_heat, d_ip):
    return 2 * d_ip


def budget(b):
    return b - b // 4


def in_box(lo, hi, x):
    return max(lo, min(hi, x)) == x


def cert(ne, w_th, ip, q0, d_fuel, d_heat, d_ip):
    c1 = in_box(-15, 15, d_fuel)
    c2 = in_box(-20, 20, d_heat)
    c3 = in_box(-10, 10, d_ip)
    c4 = drop_greenwald(d_fuel, d_heat, d_ip) <= budget(b_greenwald(ne, w_th, ip, q0))
    c5 = drop_beta(d_fuel, d_heat, d_ip) <= budget(b_beta(ne, w_th, ip, q0))
    c6 = drop_q0(d_fuel, d_heat, d_ip) <= budget(b_q0(ne, w_th, ip, q0))
    c7 = drop_q95(d_fuel, d_heat, d_ip) <= budget(b_q95(ne, w_th, ip, q0))
    return c1 and c2 and c3 and c4 and c5 and c6 and c7


def fallback(ne, w_th, ip, q0):
    return (-5, -8, -2)
