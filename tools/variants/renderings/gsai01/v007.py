"""Transliteration of FormalVariants.Gsai01.V007 (table-driven menu certificate)."""


def row_hit(action, threshold, x, u):
    return action == u and threshold <= x


def cert(x, u):
    return (row_hit(5, 100, x, u)
            or row_hit(0, 110, x, u)
            or row_hit(10, 100, x, u)
            or row_hit(-5, 120, x, u)
            or row_hit(20, 100, x, u))


def fallback(x):
    return 5
