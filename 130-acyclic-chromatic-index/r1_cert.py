#!/usr/bin/env python3
"""Exact certificates for Track 130. No graph-record constant is assumed."""

from fractions import Fraction as Q
from math import comb, factorial


# Integer Euler product for a multiset of children with prescribed sizes.
def tree_counts(nmax):
    counts = [0] * (nmax + 1)
    # Coefficients by total size and number of children. Insert size classes
    # immediately after deriving their cardinalities from smaller size classes.
    multisets = [{0: 1}] + [{} for _ in range(nmax)]
    for n in range(1, nmax + 1):
        a = sum(
            v for d, v in multisets[n - 1].items() if d == 0 or d >= 4 and d % 2 == 0
        )
        counts[n] = a
        if not a:
            continue
        for size in range(nmax - n, -1, -1):
            if not multisets[size]:
                continue
            for copies in range(1, (nmax - size) // n + 1):
                factor = comb(a + copies - 1, copies)
                dest = multisets[size + copies * n]
                for d, v in multisets[size].items():
                    dest[d + copies] = dest.get(d + copies, 0) + v * factor
    return counts


# All interval endpoints are integers in units of 2^-100. Each rounding is
# directed using integer floor or ceiling, including signed arithmetic.
UNIT = 1 << 100


def ceil_div(a, b):
    return -((-a) // b)


class Interval:
    def __init__(self, lo, hi=None):
        self.lo, self.hi = lo, lo if hi is None else hi
        assert self.lo <= self.hi

    @classmethod
    def q(cls, x):
        x = Q(x) * UNIT
        return cls(x.numerator // x.denominator, ceil_div(x.numerator, x.denominator))

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Interval(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other):
        products = [a * b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Interval(min(products) // UNIT, ceil_div(max(products), UNIT))

    def div(self, positive_integer):
        assert positive_integer > 0
        return Interval(
            self.lo // positive_integer, ceil_div(self.hi, positive_integer)
        )

    def __pow__(self, n):
        assert n >= 0
        result = Interval.q(1)
        base = self
        while n:
            if n % 2:
                result = result * base
            base = base * base
            n //= 2
        return result


def exp_bound(x):
    assert 0 <= x.lo and x.hi <= 8 * UNIT
    one = Interval.q(1)
    total = term = one
    for k in range(1, 81):
        term = (term * x).div(k)
        total = total + term
    # Ratios of successive terms after the first omitted term are <=8/82<1/2.
    tail = (term * x).div(81)
    return Interval(total.lo, total.hi + 2 * tail.hi)


def reciprocal(x):
    assert x.lo > 0
    return Interval(UNIT**2 // x.hi, ceil_div(UNIT**2, x.lo))


def q_interval(gamma):
    return Interval.q(1) - reciprocal(exp_bound(Interval.q(1 / Q(gamma))))


def off_diagonal(x, counts, jmax=64):
    """Bounds E=sum even p_j/j and O=sum odd j>=3 p_j/j, and p_2."""
    nmax = len(counts) - 1
    error = (2 * x**2) ** (nmax + 1) / (1 - 2 * x**2)
    # T(t) <= t/(1-2t) for all these arguments.
    tail = x ** (jmax + 1) / ((1 - x) * (1 - 2 * x ** (jmax + 1)))
    even = odd = Interval.q(0)
    for j in range(2, jmax + 1):
        base = Interval.q(x**j)
        # Horner evaluation for the odd-power polynomial.
        poly = Interval.q(0)
        for k in reversed(range(1, nmax + 1, 2)):
            poly = poly * (base * base) + Interval.q(counts[k])
        value = poly * base + Interval(0, Interval.q(error).hi)
        if j == 2:
            second = value
        if j % 2 == 0:
            even = even + value.div(j)
        else:
            odd = odd + value.div(j)
    rem = Interval(0, Interval.q(tail).hi)
    return even + rem, odd + rem, second


def root_map(x, w, diagonal):
    even, odd, second = diagonal
    pos = exp_bound(w + odd)
    neg = reciprocal(pos)
    e = exp_bound(even)
    f = Interval.q(x) * (e * (pos + neg) - w * w - second).div(2)
    df = Interval.q(x) * (e * (pos - neg).div(2) - w)
    return f, df


def radius_certificate():
    counts = tree_counts(191)
    for x, lower in [(Q(6677, 10000), True), (Q(6678, 10000), False)]:
        diagonal = off_diagonal(x, counts)
        # Locate a rational test point with derivative near 1. Only the two
        # inequalities below certify the conclusion, independently of selection.
        a, b = Q(1), Q(3)
        for _ in range(22):
            mid = (a + b) / 2
            _, df = root_map(x, Interval.q(mid), diagonal)
            if df.lo > UNIT:
                b = mid
            else:
                a = mid
        w = Interval.q((a + b) / 2)
        f, df = root_map(x, w, diagonal)
        gap = f - w
        if lower:
            assert gap.hi < 0 and Interval.q(x).hi < w.lo <= w.hi < 3 * UNIT
        else:
            curvature = x**3 / 2
            slope_error = Q(max(abs(df.lo - UNIT), abs(df.hi - UNIT)), UNIT)
            assert Q(gap.lo, UNIT) > slope_error**2 / (2 * curvature)
    print("Ordinary unordered tree radius lies in [6677/10000, 6678/10000].")


def weight_barriers():
    # For <=gamma=1 all node weights are at least their gamma=1 values.
    q = q_interval(Q(1))
    low = Q(q.lo, UNIT)
    b = low**3 / (1 - low**2)
    assert sum(low ** (h - 1) for h in range(4, 21, 2)) > Q(5, 12)
    assert b > Q(5, 12) and (1 - Q(5, 12)) ** 2 < 2 * Q(5, 12) ** 2
    # Stronger: retain up to four internal children, truncate odd arities of
    # the original tree as in the entire geometric weight b, and use convexity.
    gamma = Q(103, 100)
    q = Q(q_interval(gamma).lo, UNIT)
    b = q**3 / (gamma * (1 - q**2))
    w = Q(1)
    p = sum(b * w**j / factorial(j) for j in range(5)) - w
    dp = sum(b * w**j / factorial(j) for j in range(4)) - 1
    # P''(s) >= b for s >= 0.
    assert p > dp**2 / (2 * b)
    print("Even the fully weighted unordered-tree sum diverges for gamma <= 103/100.")
    # Ordered four-child trees alone: w_4 <= 27/256 is necessary.
    gamma = Q(571, 500)
    q = Q(q_interval(gamma).lo, UNIT)
    assert q**3 / gamma > Q(27, 256)
    assert q_interval(gamma).hi ** 3 * 10000**4 < 6677**4 * UNIT**3
    print(
        "Ordered four-child obstruction holds at 3.142; KLS final scalar comparison holds."
    )


def bivariate_counts(limit):
    """t[n,s] by the child multiset's (size, arity, internal nodes)."""
    table = [{(0, 0): 1}] + [{} for _ in range(limit)]
    counts = []
    for n in range(1, limit + 1):
        by_internal = {}
        for (d, s), v in table[n - 1].items():
            if d == 0 or d >= 4 and d % 2 == 0:
                nodes = s + int(d > 0)
                by_internal[nodes] = by_internal.get(nodes, 0) + v
        for s, a in by_internal.items():
            counts.append((n, s, a))
            for size in range(limit - n, -1, -1):
                for copies in range(1, (limit - size) // n + 1):
                    dest = table[size + n * copies]
                    factor = comb(a + copies - 1, copies)
                    for (d, u), v in table[size].items():
                        key = (d + copies, u + s * copies)
                        dest[key] = dest.get(key, 0) + factor * v
    return counts


def weighted_diagnostic(gamma, counts, lower_only, limit=61, jmax=56):
    """At q below/above its true value, test divergence/convergence."""
    qi = q_interval(gamma)
    den = 10**12
    x = Q((qi.lo * den) // UNIT if lower_only else ceil_div(qi.hi * den, UNIT), den)
    a = 1 / (gamma * x)
    # T(6677/10000) < 3 from the radius supersolution above; since
    # 4s <= n-1, x^n a^s <= R^n with R=9x/8 in this parameter range.
    assert 1 <= a <= Q(9, 8) ** 4
    R = x * Q(9, 8)
    rho = Q(6677, 10000)
    assert R < 1 and R**2 < rho
    error = 3 * (R**2 / rho) ** (limit + 1) / (1 - R**2 / rho)
    tail = 3 * R ** (jmax + 1) / (rho * (1 - R) * (1 - R ** (jmax + 1) / rho))
    terms = [(Interval.q(x**n * a**s), c) for n, s, c in counts]
    even = odd = Interval.q(0)
    for j in range(2, jmax + 1):
        value = Interval.q(0)
        for term, c in terms:
            value = value + term**j * Interval.q(c)
        value = value + Interval(0, Interval.q(error).hi)
        if j == 2:
            second = value
        if j % 2:
            odd = odd + value.div(j)
        else:
            even = even + value.div(j)
    rem = Interval(0, Interval.q(tail).hi)
    diagonal = even + rem, odd + rem, second

    def phi(w):
        f, df = root_map(x, w, diagonal)
        return Interval.q(a) * f + Interval.q(x * (1 - a)), Interval.q(a) * df

    left, right = Q(0), Q(3)
    for _ in range(26):
        mid = (left + right) / 2
        _, df = phi(Interval.q(mid))
        if df.lo > UNIT:
            right = mid
        else:
            left = mid
    w = Interval.q((left + right) / 2)
    f, df = phi(w)
    gap = f - w
    curvature = a * x**3 / 2
    slope_error = Q(max(abs(df.lo - UNIT), abs(df.hi - UNIT)), UNIT)
    if lower_only:
        return Q(gap.lo, UNIT) > slope_error**2 / (2 * curvature)
    return gap.hi < 0 and w.lo > Interval.q(x).hi


def switched_plane_certificate():
    # With the static switching charges and ordered slots, a supersolution
    # exists exactly when D(y)>=0 for some t<y<1.
    for g, should_pass in ((Q(124675, 100000), False), (Q(124677, 100000), True)):
        t = 1 / (1 + g)
        left, right = t, Q(1)
        for _ in range(32):
            y = (left + right) / 2
            slope = g * (1 - 3 * y * y + 2 * y * t) - 4 * y**3
            if slope > 0:
                left = y
            else:
                right = y
        y = (left + right) / 2
        value = g * (y - t) * (1 - y * y) - y**4
        slope = g * (1 - 3 * y * y + 2 * y * t) - 4 * y**3
        if should_pass:
            assert value > 0
        else:
            curvature = 4 * g * t + 12 * t * t
            assert value + slope**2 / (2 * curvature) < 0
    print(
        "Ordered slots with the static switching factors: 1.24675 <= gamma_* <= 1.24677 (model only)."
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to execute the assertions.")
    radius_certificate()
    weight_barriers()
    c = bivariate_counts(61)
    assert weighted_diagnostic(Q(104776, 100000), c, True)
    assert weighted_diagnostic(Q(104777, 100000), c, False)
    print(
        "Ideal weighted unordered-tree threshold: 1.04776 <= gamma_* <= 1.04777 (tree model only)."
    )
    switched_plane_certificate()
