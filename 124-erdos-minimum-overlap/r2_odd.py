"""Transfer paired cap deficits on the source grid to odd moments on a coarser grid."""

from fractions import Fraction as F
from r2_rebase import baseline
from r2_algebra import require


def envelope(leaf, rec, cap, hmax):
    n = leaf["n"]
    mu = list(map(F, leaf["mu"]))
    N = sum(max(0, x) * (F(1, 2) if i in (0, 2 * n) else 1) for i, x in enumerate(mu))
    budget = N * cap - baseline(leaf, rec, F(0), hmax)
    w = [F(0)] + [n * max(0, min(mu[n + j], mu[n - j])) for j in range(1, n)] + [F(0)]
    return budget, w


def minimum(w, x, y):
    # w interpolates W linearly at x=2j/N.
    N = len(w) - 1
    a = x * N / 2
    b = y * N / 2

    def at(t):
        j = t // 1
        return w[j] + (w[j + 1] - w[j]) * (t - j) if j < N else w[j]

    return min(
        [at(a), at(b)]
        + w[a // 1 + 1 : (b.numerator + b.denominator - 1) // b.denominator]
    )


def ramp(n, j, k):
    require(
        type(j) is int and type(k) is int and 0 <= j < j + k <= n // 2,
        "odd ramp interval",
    )

    def left(i):
        return F(max(0, min(k, j + k - i)), k)

    return [left(i) - left(n - i) for i in range(n + 1)]


def bound(n, j, k, budget, w):
    m = minimum(w, F(2 * j, n), F(2 * (j + k), n))
    if m <= 0:
        return None
    # Mean bound follows from integral of the antisymmetric part, variance from TV=2.
    a = budget * n * n / (k * m)
    return F(1, 3) + a * a
