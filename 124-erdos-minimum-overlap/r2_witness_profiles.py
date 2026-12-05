"""Check every distinct lag inequality in the shipped LP on exact step profiles."""

from fractions import Fraction as F
from functools import lru_cache
from math import lcm


def cases(row):
    return {tuple(t) for piece in row["pieces"] for t, _ in piece["flows"]}


def test(values, row, tags):
    m = len(values)
    n = 500
    L = row["L"]
    P = row["P"]
    den = lcm(*(x.denominator for x in values))
    f = [int(q * den) for q in values]
    # Even overlap knots scaled by m*den^2. The omitted scale is positive.
    y = [
        sum(f[i] * (den - f[i + k]) + f[i + k] * (den - f[i]) for i in range(m - k))
        for k in range(m + 1)
    ]

    def val(k):
        return y[abs(k)] if abs(k) <= m else 0

    def tent(t, w):
        k = t // 1
        z = val(k) + (t - k) * (val(k + 1) - val(k))
        # Averaging a kink (x-a)_+ adds (w-|x-a|)_+^3/(6w^2).
        for a in range((t - w) // 1, (t + w) // 1 + 1):
            d = w - abs(t - a)
            if d > 0:
                z += (val(a + 1) + val(a - 1) - 2 * val(a)) * d**3 / (6 * w * w)
        return z

    d = F(m, n * L)
    raw = [tent(j * d, d) for j in range(P + 1)]
    grid = lcm(*(q.denominator for q in raw))
    fine = [int(q * grid) for q in raw]

    @lru_cache(maxsize=None)
    def weighted(j, w):
        return sum((w - abs(r)) * fine[abs(j * w + r)] for r in range(1 - w, w))

    for j in range(row["J"] + 1):
        if F(weighted(j, L), grid * L * L) != tent(j * L * d, L * d):
            raise ValueError("actual certificate refinement fails")
    for typ, *a in tags:
        if typ == "triangle":
            j, k = a
            ok = fine[j + k] <= fine[j] + fine[k]
        elif typ == "small":
            (j,) = a
            ok = fine[j] <= 3 * j * fine[0]
        elif typ == "dilate":
            j, w, k = a
            ok = weighted(j, w * k) <= k**3 * weighted(j, w)
        else:
            raise ValueError("unrecognized witness family")
        if not ok:
            raise ValueError("physical counterexample to " + str((typ, *a)))
