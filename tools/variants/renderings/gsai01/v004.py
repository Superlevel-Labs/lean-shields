"""Transliteration of FormalVariants.Gsai01.V004 (gsai-01 shield, Tier P variant)."""


def cert(x, u):
    return (-20 <= u) and (u <= 20) and (105 <= x + u)


def fallback(x):
    return 5
