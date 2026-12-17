"""Transliteration of FormalVariants.Gsai01.V008 (gsai-01 quantized budget certificate)."""


def barrier(x):
    return x - 100


def quantized(u):
    return u % 5 == 0


def admissible_low(u):
    return -20 <= u


def admissible_high(u):
    return u <= 20


def budget_ok(x, u):
    return 5 <= u + barrier(x) // 4


def cert(x, u):
    return quantized(u) and admissible_low(u) and admissible_high(u) and budget_ok(x, u)


def fallback(x):
    return 5
