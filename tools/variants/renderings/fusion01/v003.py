"""Transliteration of FormalVariants.Fusion01.V003 (fusion-01, Tier P)."""


def cert(ne, w_th, ip, q0, d_fuel, d_heat, d_ip):
    if 15 < abs(d_fuel):
        return False
    if 20 < abs(d_heat):
        return False
    if 10 < abs(d_ip):
        return False
    if 0 < d_ip:
        return (d_fuel + 5 <= ip - ne
                and d_heat + 14 <= 2 * ip - w_th
                and d_ip + 102 <= q0
                and 2 * (ip + d_ip) <= 200)
    return (d_fuel - d_ip + 5 <= ip - ne
            and d_heat - 2 * d_ip + 14 <= 2 * ip - w_th
            and d_ip + 102 <= q0)


def fallback(ne, w_th, ip, q0):
    return (-5, -8, -2)
