"""Tier E variant V003 of the gsai-01 runtime certificate (sign-split check)."""


def to_nat(v):
    if v < 0:
        return 0
    else:
        return v


def cert_of_nat(x, n):
    return n <= 20 and to_nat(110 - x) <= 2 * n


def cert_neg_succ(x, n):
    return n <= 19 and 2 * (n + 1) + 110 <= x


def cert(x, u):
    if u >= 0:
        return cert_of_nat(x, u)
    else:
        return cert_neg_succ(x, -u - 1)
