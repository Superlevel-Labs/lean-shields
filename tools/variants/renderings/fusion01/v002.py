"""Transliteration of FormalVariants.Fusion01.V002 (Tier E) at defaultTokamak."""


def in_range(lo, hi, x):
    return (lo <= x) and (x <= hi)


def fuel_ceiling(ne, w_th, ip, q0, d_fuel, d_heat, d_ip):
    return min(15, ip + d_ip - ne - 5)


def heat_ceiling(ne, w_th, ip, q0, d_fuel, d_heat, d_ip):
    return min(20, 2 * (ip + d_ip) - w_th - 14)


def ip_ceiling(ne, w_th, ip, q0):
    return min(10, min(q0 - 102, 100 - ip))


def cert(ne, w_th, ip, q0, d_fuel, d_heat, d_ip):
    c1 = in_range(-15, fuel_ceiling(ne, w_th, ip, q0, d_fuel, d_heat, d_ip), d_fuel)
    c2 = in_range(-20, heat_ceiling(ne, w_th, ip, q0, d_fuel, d_heat, d_ip), d_heat)
    c3 = in_range(-10, ip_ceiling(ne, w_th, ip, q0), d_ip)
    return c1 and c2 and c3
