"""Transliteration of FormalVariants.Fusion01.V004 (fusion-01 shield, Tier P variant)."""


def mag(x):
    if x < 0:
        return -x
    else:
        return x


def pos_part(x):
    if 0 < x:
        return x
    else:
        return 0


def taxed(x):
    return x + pos_part(x) // 2


def ramp_room(ne, w_th, ip, q0):
    if q0 - 102 <= 100 - ip:
        return q0 - 102
    else:
        return 100 - ip


def fuel_room(ne, w_th, ip, q0, d_fuel, d_heat, d_ip):
    return (ip + d_ip - 2) - (ne + 3)


def heat_room(ne, w_th, ip, q0, d_fuel, d_heat, d_ip):
    return (2 * (ip + d_ip) - 10) - (w_th + 4)


def cert(ne, w_th, ip, q0, d_fuel, d_heat, d_ip):
    if ramp_room(ne, w_th, ip, q0) < taxed(d_ip):
        return False
    else:
        return (mag(d_fuel) <= 15 and mag(d_heat) <= 20 and mag(d_ip) <= 10 and
                taxed(d_fuel) <= fuel_room(ne, w_th, ip, q0, d_fuel, d_heat, d_ip) and
                taxed(d_heat) <= heat_room(ne, w_th, ip, q0, d_fuel, d_heat, d_ip))


def fallback(ne, w_th, ip, q0):
    return (-5, -8, -2)
