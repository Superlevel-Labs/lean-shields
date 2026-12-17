"""Transliteration of FormalVariants.Fusion01.V001: slack-list certificate."""


def slacks(ne, w_th, ip, q0, d_fuel, d_heat, d_ip):
    ip_next = ip + d_ip
    return [d_fuel + 15, 15 - d_fuel,
            d_heat + 20, 20 - d_heat,
            d_ip + 10, 10 - d_ip,
            ip_next - ne - d_fuel - 5,
            2 * ip_next - w_th - d_heat - 14,
            q0 - d_ip - 102,
            100 - ip_next]


def cert(ne, w_th, ip, q0, d_fuel, d_heat, d_ip):
    s1, s2, s3, s4, s5, s6, s7, s8, s9, s10 = slacks(ne, w_th, ip, q0, d_fuel, d_heat, d_ip)
    return all([0 <= s1, 0 <= s2, 0 <= s3, 0 <= s4, 0 <= s5,
                0 <= s6, 0 <= s7, 0 <= s8, 0 <= s9, 0 <= s10])
