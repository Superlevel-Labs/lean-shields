"""Transliteration of FormalVariants.Gsai01.V001 (Tier E) at standardWorld."""


def cert(x, u):
    if u < -20:
        return False
    else:
        if 20 < u:
            return False
        else:
            return x + 2 * u >= 110
