"""Transliteration of FormalVariants.Gsai01.V006 (gsai-01 shield, Tier P)."""


def upperBound(u):
    return u <= 20


def lowerBound(u):
    return -20 <= u


def slackDrift(x, u):
    return 115 <= x + 3 * u


def cert(x, u):
    c1 = upperBound(u)
    c2 = lowerBound(u)
    c3 = slackDrift(x, u)
    if c1 and c2 and c3:
        return True
    else:
        return False


def fallback(x):
    return 5
