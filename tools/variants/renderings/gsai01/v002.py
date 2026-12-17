"""Transliteration of FormalVariants.Gsai01.V002 cert."""


def cert(x, u):
    return (abs(u) <= 20) and (2 * (5 - u) <= x - 100)
