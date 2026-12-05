"""Exact certificate for the paired heat stage, face potential and terminal rounding."""

from bisect import bisect_right
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, isqrt


def check(ok, claim):
    if not ok:
        raise ArithmeticError(claim)


def sqrt_bounds(x, digits=15):
    x = Q(x)
    unit = 10**digits
    low = isqrt(x.numerator * unit**2 // x.denominator)
    return Q(low, unit), Q(low + 1, unit)


def advance(x, f, p, g, h):
    return x + h, f + p * h - g * h * h / 2, p - g * h


class Profile:
    def __init__(self, B, V, Z, cells=1000):
        self.B, self.V, self.Z = B, V, Z
        self.T = V + (V + B - 2 * sqrt_bounds(B * V)[0]) / (Z - 1)
        v, F, p = Q(1), self.T + 2 / V, self.T + 1 / V
        pieces = []
        unit = 2**40
        for _ in range(30000):
            b = 2 * v * p - F
            h = Q(1 << ((v // 1).bit_length() - 1), cells)
            cap = min(V * v, b, self.mixed_cap(v, b))
            g = Q(-(-unit // cap), unit)
            nv, nF, np = advance(v, F, p, g, h)
            if 2 * nv * np - nF < b:
                break
            pieces.append((v, F, p, g, h))
            v, F, p = nv, nF, np
        else:
            raise ArithmeticError("profile failed to turn")
        self.a = a = B / b
        self.end, self.s = a * v, p
        self.pieces = [(a * v, a * F, p, g / a, a * h) for v, F, p, g, h in pieces]
        self.knots = [row[0] for row in self.pieces]
        self.neg_slopes = [-row[2] for row in self.pieces]
        check(a * V <= B and Z <= self.end and self.s > 0, "tail or prefix mismatch")
        check(2 * self.end * self.s - a * F == B, "square root join")

    def mixed_cap(self, x, b):
        B, V, Z = self.B, self.V, self.Z
        lo, hi = (Z - 1) * B, Z * V - B
        E = (Z - 1) * B * (Z * b - B * x)
        if E <= x * lo * lo:
            return b
        if E >= x * hi * hi:
            return V * ((Z - 1) * b + (V - B) * x) / (Z * V - B)
        return ((2 - Z) * B * x + Z * (Z - 1) * b + 2 * sqrt_bounds(x * E)[0]) / Z**2

    def mixed_ok(self, x, b, w):
        B, V, Z = self.B, self.V, self.Z
        lin = (Z - 1) * b - B * x - Z * w
        rho = max(B, min(V, -lin / (2 * x)))
        return x * rho * rho + lin * rho + B * w >= 0

    def verify(self):
        B, V, Z = self.B, self.V, self.Z
        check(
            0 < B < V and Z > 1 and self.mixed_ok(Q(1), self.T, V),
            "continuous threshold inequality on logarithmic prefix",
        )
        prev = (self.a, self.a * (self.T + 2 / V), self.T + 1 / V)
        for z, F, p, g, h in self.pieces:
            check((z, F, p) == prev and g > 0, "quadratic left join")
            prev = advance(z, F, p, g, h)
            w = 1 / g
            for x, v, s in ((z, F, p), prev):
                b = 2 * x * s - v
                check(s > 0 and w <= min(B, b, V * x), "cell simple bounds")
                check(self.mixed_ok(x, b, w), "continuous mixed cap")
        check(prev == (self.end, 2 * self.end * self.s - B, self.s), "last quadratic")
        return self

    def quadratic(self, z):
        check(self.a <= z <= self.end, "outside quadratic region")
        i = bisect_right(self.knots, z) - 1
        x, F, p, g, _ = self.pieces[i]
        _, value, slope = advance(x, F, p, g, z - x)
        return value, slope

    def f_lower(self, z):
        if z == 0:
            return Q(0)
        if z < self.a:
            # Drop a nonnegative logarithm. Only a lower bound is needed.
            return z * (self.T + 2 / self.V)
        if z <= self.end:
            return self.quadratic(z)[0]
        return 2 * self.s * sqrt_bounds(self.end * z)[0] - self.B

    def dual_upper(self, v):
        check(v > 0, "positive dual slope")
        if v <= self.s:
            return self.end * self.s**2 / v - self.B
        p0 = -self.neg_slopes[0]
        if v >= p0:
            # exp(-x) <= 1 / sum_{j=0}^8 x^j/j!
            x = self.V * (v - p0)
            den = term = Q(1)
            for i in range(1, 9):
                term *= x / i
                den += term
            return self.a / (self.V * den)
        i = bisect_right(self.neg_slopes, -v) - 1
        z, F, p, g, _ = self.pieces[i]
        return F - z * v + (p - v) ** 2 / (2 * g)


@lru_cache(maxsize=None)
def leading():
    return Profile(Q("1.479"), Q("3.10"), Q("1.2906"))


@lru_cache(maxsize=None)
def finite():
    return Profile(Q("1.4544"), Q("2.74"), Q("1.2706"))


def diameter_volume(n, d):
    if d < 0:
        return 0
    e = d % 2
    return (1 + e) * sum(comb(n - e, i) for i in range(d // 2 + 1))


def count_proves(n, K):
    threshold = isqrt(K.numerator**2 * n) // K.denominator
    return 2 * n * diameter_volume(n, n - threshold - 1) < 2**n


# Coefficients multiply (y / wall)^(2j).
HEAT_Q = Q(81, 100)
HEAT_ROOT = Q(9, 10)
HIT = Q(9, 10000)


class Heat:
    def __init__(self, shift, wall, coefficients):
        self.c, self.wall = Q(shift), Q(wall)
        self.coefficients = {j: Q(a) for j, a in coefficients.items()}

    def poly(self, y):
        return sum(a * (y / self.wall) ** (2 * j) for j, a in self.coefficients.items())

    def slope(self, y):
        return sum(
            2 * j * a * (y / self.wall) ** (2 * j - 1) / self.wall
            for j, a in self.coefficients.items()
            if j
        )

    def center(self, var):
        return sum(
            a * Q(factorial(2 * j), 2**j * factorial(j)) * (var / self.wall**2) ** j
            for j, a in self.coefficients.items()
        )

    def variance(self, n=None):
        inv = Q(0) if n is None else Q(1, n)
        return (1 - HEAT_Q - inv) * (HEAT_Q + inv) / (HEAT_Q - HIT)

    def verify(self, prof):
        check(
            HEAT_Q == HEAT_ROOT**2 and 0 < HIT < HEAT_Q and self.c > self.wall > 0,
            "heat parameters",
        )
        check(all(a > 0 for a in self.coefficients.values()), "convex heat polynomial")
        A = self.center(self.variance())
        check(
            A - self.poly(0) < HIT * (self.poly(self.wall) - self.poly(0)), "wall count"
        )

        def target(y):
            return (
                prof.dual_upper((self.c - y) / HEAT_ROOT)
                + prof.dual_upper((self.c + y) / HEAT_ROOT)
            ) / HEAT_ROOT

        # A secant of the convex exact dual is bounded by the secant of its
        # two upper endpoint enclosures. Compare it to a lower tangent of Q.
        stack = [(Q(0), self.wall, 0)]
        seen = {}
        while stack:
            left, r, d = stack.pop()
            for x in (left, r):
                if x not in seen:
                    seen[x] = target(x)
            val = self.poly(left)
            check(val >= seen[left], "heat majorant at left endpoint")
            if val + self.slope(left) * (r - left) >= seen[r]:
                continue
            check(d < 27, "heat majorant subdivision limit")
            mid = (left + r) / 2
            stack.extend([(left, mid, d + 1), (mid, r, d + 1)])
        return len(seen)


EARLY = Heat(
    "2.385",
    "2.368",
    {0: ".278325", 1: "4.65895", 2: "3.22584", 6: "26.957", 10: "194.52"},
)
MID = Heat(
    "2.385",
    "2.368",
    {0: ".281465", 1: "4.58925", 2: "3.18975", 6: "26.597", 10: "191.88"},
)


def compact(x, up=False):
    u = 10**17
    return Q(-(-x * u // 1) if up else x * u // 1, u)


@lru_cache(maxsize=None)
def log_bounds(x):
    check(x >= 1, "logarithm domain")
    k = (x // 1).bit_length() - 1

    def reduced(y):
        t = (y - 1) / (y + 1)
        low = 2 * sum(t ** (2 * j + 1) / (2 * j + 1) for j in range(21))
        return low, low + 2 * t**43 / (43 * (1 - t * t))

    lo, hi = reduced(x / 2**k)
    ll, hh = reduced(Q(2))
    return compact(lo + k * ll), compact(hi + k * hh, True)


def backward_clock(s0, s1):
    q = s1 - 1
    for m in range(2, s1 // 1 + 2):
        length = max(0, min(s1, m) - max(s0, m - 1))
        q -= Q(m, m - 1) * length
    check(0 < q <= s0 - 1, "terminal clock")
    return q


def exp_bounds(x):
    if x < 0:
        left, h = exp_bounds(-x)
        return 1 / h, 1 / left
    check(x < 12, "exponential Taylor domain")
    val = term = Q(1)
    for j in range(1, 39):
        term = term * x / j
        val += term
    return compact(val), compact(val + term * x / 39 / (1 - x / 40), True)


def padd(a, b):
    v = [Q(0)] * max(len(a), len(b))
    for j, c in enumerate(a):
        v[j] += c
    for j, c in enumerate(b):
        v[j] += c
    return v


def scale(a, c):
    return [v * c for v in a]


def pmul(a, b):
    out = [Q(0)] * (len(a) + len(b) - 1)
    for j, v in enumerate(a):
        for k, w in enumerate(b):
            out[j + k] += v * w
    return out


def nonnegative(poly):
    n = len(poly) - 1
    bern = [
        sum(poly[k] * Q(comb(j, k), comb(n, k)) for k in range(j + 1))
        for j in range(n + 1)
    ]
    stack = [(bern, 0)]
    while stack:
        b, d = stack.pop()
        if min(b) >= 0:
            continue
        check(d < 27 and b[0] >= 0 and b[-1] >= 0, "negative Bernstein polynomial")
        left, r = [b[0]], [b[-1]]
        while len(b) > 1:
            b = [(v + w) / 2 for v, w in zip(b, b[1:])]
            left.append(b[0])
            r.append(b[-1])
        stack.extend([(left, d + 1), (r[::-1], d + 1)])


TEMPERATURES = tuple(
    map(Q, ".02 .1 .2 .3 .4 .5 .65 .8 1 1.15 1.25 1.35 1.45 1.55 1.65 1.75 1.9".split())
)
# Numerators over 10^6. Each entry is verified, independently of its selection.
ROUND_A = (
    Q("5.855"),
    Q("18.161"),
    Q("1.491"),
    tuple(
        Q(i, 10**6)
        for i in (
            6900,
            35660,
            74100,
            115280,
            159170,
            205780,
            280860,
            362390,
            481950,
            580870,
            652030,
            728250,
            810960,
            903820,
            1243100,
            1668550,
            2511150,
        )
    ),
)
ROUND_B = (
    Q("5.628"),
    Q("15.216"),
    Q("1.337"),
    tuple(
        Q(i, 10**6)
        for i in (
            6290,
            32830,
            68770,
            107440,
            148950,
            193350,
            265560,
            344960,
            463560,
            564230,
            638800,
            722100,
            902850,
            1234250,
            1650100,
            2169100,
            3192300,
        )
    ),
)


def verify_moments(temp, cs):
    # Polynomials are in t=1-|x|. U/D is the chosen mean sign at x>=0.
    z = [Q(1), Q(-1)]
    z2 = pmul(z, z)
    a = temp**2
    den = scale(padd([15], scale(z2, 6 * a)), 15 + a)
    num = scale(pmul(z, padd([15], scale(z2, a))), 15 + 6 * a)
    diff = padd(den, scale(num, -1))
    check(diff[0] == 0, "factor at t=0")
    rem = diff[1:]
    nonnegative(rem)
    nonnegative(num)
    nonnegative(den)
    for lam, c in zip(TEMPERATURES, cs, strict=True):
        for sign in (-1, 1):
            lin = [2 * c - sign * lam, -c]
            # (Taylor_25(exp(t*lin))-1)/t; odd truncation is a lower bound
            # even for negative arguments.
            series = [Q(0)]
            power = [Q(1)]
            for j in range(1, 26):
                power = pmul(power, lin)
                series = padd(
                    series, [Q(0)] * (j - 1) + scale(power, Q(1, factorial(j)))
                )
            E = exp_bounds(-2 * sign * lam)[1] - 1
            try:
                nonnegative(padd(pmul(den, series), scale(rem, -E / 2)))
            except ArithmeticError as exc:
                raise ArithmeticError(
                    f"moment at {lam}, sign {sign}, coefficient {c}"
                ) from exc


def log_cost_lower(prof, q, R, p):
    z = q * p
    if z < prof.a:
        # Exact prefix, with one rational enclosure of its logarithm.
        return R * (prof.T + 2 / prof.V + log_bounds(prof.a / z)[0] / prof.V)
    return prof.f_lower(z) / (sqrt_bounds(q)[1] * p)


def check_terminal(prof, params, target):
    s0, s1, temp, caps = params
    verify_moments(temp, caps)
    q = backward_clock(s0, s1)
    R, Rh = sqrt_bounds(q)
    charge = prof.V / sqrt_bounds(s1 - 1)[0]

    def upper(left, h, indices=range(len(TEMPERATURES))):
        entropy = log_bounds(1 / left)[1]
        cost = min((s0 * caps[i] + entropy) / TEMPERATURES[i] for i in indices)
        return charge + cost - log_cost_lower(prof, q, R, h)

    tiny = Q(1, 2**80)
    check(
        q * tiny < prof.a
        and TEMPERATURES[-1] * R >= prof.V
        and upper(tiny, tiny, [-1]) < target,
        "all very small atom probabilities",
    )
    # f(qp)/p decreases, and each entropy price decreases as p increases.
    # Start with exact octaves, then bisect only where their endpoint
    # comparisons do not yet establish the required uniform bound.
    stack = [(Q(1, 2 ** (j + 1)), Q(1, 2**j), 0) for j in range(80)]
    boxes = 0
    while stack:
        left, h, d = stack.pop()
        if upper(left, h) < target:
            boxes += 1
            continue
        check(d < 22, "terminal probability bound")
        mid = (left + h) / 2
        stack.extend([(left, mid, d + 1), (mid, h, d + 1)])
    return boxes


D_A = Q(213, 1000)
D_B = Q(-7, 1000)


def phase_bounds(prof, heat, d, n):
    left, h = sqrt_bounds(n, 24)
    base = heat.c + heat.center(heat.variance(n)) - prof.V / (HEAT_ROOT * n)
    a, b = d / left, d / h
    return base + min(a, b), base + max(a, b)


def asym(heat):
    return heat.c + heat.center(heat.variance())


def finite_bottleneck():
    p, h = leading(), EARLY
    # In x=1/sqrt(n), v=v(0)-a*x^2-b*x^4. A is increasing
    # in x up to 1/100. B is decreasing in x throughout the valid domain.
    a = (2 * HEAT_Q - 1) / (HEAT_Q - HIT)
    b = 1 / (HEAT_Q - HIT)
    hprime = sum(
        val
        * j
        * Q(factorial(2 * j), factorial(j) * 2**j)
        * h.variance() ** (j - 1)
        / h.wall ** (2 * j)
        for j, val in h.coefficients.items()
        if j
    )
    x = Q(1, 100)
    check(
        D_A > 2 * p.V * x / HEAT_ROOT + hprime * (2 * a * x + 4 * b * x**3),
        "large-n monotonicity",
    )

    def bounds(n):
        return phase_bounds(p, h, D_A, n), phase_bounds(finite(), MID, D_B, n)

    def before(n):
        A, B = bounds(n)
        if B[1] < A[0]:
            return True
        check(A[1] < B[0], "overlapping crossing intervals")
        return False

    low, high = 10000, 1000000
    check(before(low) and not before(high), "finite crossing bracket")
    while high - low > 1:
        m = (high + low) // 2
        if before(m):
            low = m
        else:
            high = m
    left, right = bounds(low)[1], bounds(high)[0]
    if left[0] > right[1]:
        return low, left, high
    check(right[0] > left[1], "resolving the two adjacent dimensions")
    return high, right, low


def perspective_obstructions(prof):
    z = Q(99, 100)
    value, slope = prof.quadratic(z)
    charge = 2 * z * slope - value
    cell = bisect_right(prof.knots, z) - 1
    check(prof.knots[cell] < z < prof.knots[cell + 1], "smooth obstruction witness")
    weight = 1 / prof.pieces[cell][3]
    log_two_low, log_two_high = log_bounds(Q(2))
    t = Q(11, 20)
    check(1 / t > charge / z + t * log_two_high, "minimum log-cosh temperature")
    check(
        prof.quadratic(Q(1))[0] + t * log_two_low > Q("2.868"),
        "origin cost for the log-cosh perspective",
    )
    check(0 < charge - weight < z / 2800, "quadratic sign smoothing obstruction")


def main():
    for label, P, H, param, D in [
        ("A", leading(), EARLY, ROUND_A, D_A),
        ("B", finite(), MID, ROUND_B, D_B),
    ]:
        P.verify()
        perspective_obstructions(P)
        print(
            label,
            "cells",
            len(P.pieces),
            "heat nodes",
            H.verify(P),
            "terminal probability intervals",
            check_terminal(P, param, D),
        )
    K = asym(EARLY)
    check(
        HEAT_Q > Q(1, 2) and 24 * HEAT_Q > max(ROUND_A[1], ROUND_B[1]) - 1,
        "all branches apply from n=24",
    )
    check(
        all(count_proves(n, Q(14, 5)) for n in range(1, 24)) and K > Q(14, 5),
        "small dimensions",
    )
    n, (lo, hi), adjacent = finite_bottleneck()
    # The sharp value of the relaxation in the paper lies in (2.4420,2.4421).
    left, r = Q("1.92162"), Q("1.92163")
    check(
        2 * left > exp_bounds((left * left - 1) / 2)[1]
        and 2 * r < exp_bounds((r * r - 1) / 2)[0]
        and left + 1 / left > Q("2.4420")
        and r + 1 / r < Q("2.4421"),
        "relaxed scalar floor",
    )
    unit = 10**12
    check(2833182148663 < K * unit < 2833182148664, "reported leading interval")
    check(
        2833770982076 < lo * unit <= hi * unit < 2833770982077,
        "reported universal interval",
    )
    check(n == 116177 and adjacent == 116178 and lo > K, "reported bottleneck")
    check(
        2 + 2 * exp_bounds(Q(-3, 2))[1] < 2 * exp_bounds(Q(1, 2))[0],
        "relaxed floor versus the endpoint",
    )
    print(
        "Leading coefficient",
        K,
        "between",
        K * unit // 1,
        "and",
        K * unit // 1 + 1,
        "/ 10^12",
    )
    print(
        "Universal coefficient between",
        lo * unit // 1,
        "and",
        hi * unit // 1 + 1,
        "/ 10^12",
    )
    print("Peak certificate dimension", n, "other crossing candidate", adjacent)
    print("PASS")


if __name__ == "__main__":
    main()
