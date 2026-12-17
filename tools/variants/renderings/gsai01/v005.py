"""Transliteration of FormalVariants.Gsai01.V005 (gsai-01 runtime shield variant)."""


def cert(x, u):
    if 125 <= x:
        return -20 <= u and u <= 20
    else:
        return 5 <= u and u <= 20


def fallback(x):
    return 5
