"""Exact certificate for the face potential and the sign-counting bound."""
from bisect import bisect_right
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, isqrt

B, V, Z = Q(3, 2), Q(27, 10), Q(13, 10)
LEVELS = tuple(B + j*(V-B)/64 for j in range(65))
BANDS = tuple((lo, hi, (hi-B)/(Z*hi-B)) for lo, hi in zip(LEVELS, LEVELS[1:]))
SLOPE = max((V-t*lo)/(1-t) for lo, _, t in BANDS)
STEP = Q(1, 200)
DEN = 2**32


def check(ok, claim):
    if not ok:
        raise ArithmeticError(claim)


def upper_curvature(w):
    return Q(-(-DEN // w), DEN)


def cell_width(v):
    return STEP * (1 << ((v.numerator // v.denominator).bit_length() - 1))


def advance(z, f, p, g, delta):
    return z + delta, f + p * delta - g * delta**2 / 2, p - g * delta


@lru_cache(maxsize=1)
def profile():
    # Build in v=z/a coordinates. Each row is (v,F,F',-F'').
    slope = SLOPE
    z, f, p = Q(1), slope + 2 / V, slope + 1 / V
    pieces = []
    for _ in range(10000):
        b = 2 * z * p - f
        delta = cell_width(z)
        w_bound = min(V*z, b, *((1-t)*b + t*lo*z for lo, _, t in BANDS))
        g = upper_curvature(w_bound)
        zz, ff, pp = advance(z, f, p, g, delta)
        bb = 2 * zz * pp - ff
        if bb < b:
            break
        pieces.append((z, f, p, g))
        z, f, p = zz, ff, pp
    else:
        raise ArithmeticError("profile failed to turn")
    a = B / b
    knots = tuple(a * u for u, *_ in pieces)
    return a, knots, tuple(pieces), (a*z, a*f, p)


def polynomial(z):
    a, knots, pieces, (end, _, _) = profile()
    check(knots[0] <= z <= end, "evaluation outside polynomial region")
    i = bisect_right(knots, z) - 1
    v, f, p, g = pieces[i]
    _, value, slope = advance(v, f, p, g, z / a - v)
    return a * value, slope


def verify_profile():
    a, knots, pieces, (end, f_end, p_end) = profile()
    check(all((1-t)*B + t*hi*Z == hi for _, hi, t in BANDS), 'tail bands')
    check(end >= max(1, Z) and p_end > 0, "tail regime")
    check(2*end*p_end - f_end == B, "tail charge")
    prev = None
    for v, f, p, g in pieces:
        left = (v, f, p)
        check(prev is None or prev == left, "quadratic joins")
        right = advance(v, f, p, g, cell_width(v))
        w = a / g
        for u, value, slope in (left, right):
            z, b = a*u, a*(2*u*slope-value)
            check(slope > 0 and b >= w and B >= w, "low cap")
            check(w <= V*z and all(w <= (1-t)*b + t*lo*z for lo, _, t in BANDS), "higher caps")
        prev = right
    check(prev is not None and (a*prev[0], a*prev[1], prev[2]) ==
          (end, f_end, p_end), "last join")
    check(a*V <= B, "log section cap")
    return 2*polynomial(Q(1, 2))[0]


def sqrt_bounds(x, digits=12):
    x = Q(x)
    scale = 10**digits
    low = isqrt(x.numerator*scale**2 // x.denominator)
    return Q(low, scale), Q(low+1, scale)


def diameter_volume(n, d):
    if d < 0:
        return 0
    if d >= n:
        return 2**n
    odd = d % 2
    return (1 + odd) * sum(comb(n-odd, i) for i in range(d//2 + 1))


def count_proves(n, K):
    # The strict row tail implies integer diameter < n-K sqrt(n).
    t = isqrt(K.numerator**2 * n) // K.denominator
    return 2*n*diameter_volume(n, n-t-1) < 2**n


ASYM = Q(307692369127199173967898584691743888199671,
         108152979074422470221958411739350014361600)
ALL_N = Q(2934247, 1000000)
CROSS = Q(29342, 10000)
STOP = Q(7, 4)


def overhead_bounds():
    _, _, _, (end, _, slope) = profile()
    check(end <= STOP, "rounding uses the square-root part")
    lo, hi = sqrt_bounds(STOP)
    u_lo, u_hi = sqrt_bounds(end)
    return (Q(5, 2) + (V+B)/hi - 2*slope*u_hi,
            Q(5, 2) + (V+B)/lo - 2*slope*u_lo)


def face_bounds(n):
    z = Q(n-1, 2*n)
    coeff = 2*n*polynomial(z)[0] - V
    check(coeff > 0, "positive initial numerator")
    low, high = sqrt_bounds(n*(n-1))
    n_low, n_high = sqrt_bounds(n)
    e_low, e_high = overhead_bounds()
    check(e_low > 0, "positive rounding correction")
    return coeff/high + e_low/n_high, coeff/low + e_high/n_low


def exp_upper(x):
    # Taylor up to degree 32, geometric majorant beginning with degree 33.
    term = total = Q(1)
    for i in range(1, 33):
        term *= x/i
        total += term
    return total + term*x/33/(1-x/34)


def comparisons():
    check(exp_upper(Q(9, 2)) < 91 and exp_upper(Q(2)) < 8, "Gaussian densities")
    # pi<22/7 follows by integrating x^4(1-x)^4/(1+x^2) on [0,1].
    check(Q(79, 100)**2 < Q(7, 11), "normal density prefactor")
    check(Q(79, 100)*Q(3, 10)/91 > Q(1, 500), "two-sided tail at three")
    check(Q(79, 100)*Q(2, 5)/8 > Q(1, 32), "two-sided tail at two")
    check(2**192 > 31**31 * 3**24, "binary entropies")
    check(exp_upper(Q(9, 16)) < 16, "Lovett-Meka first phase")
    for j in range(7, 43):
        v = Q(j, 10)
        u = v-Q(1,10)
        tail = Q(79,100)*v/((1+v*v)*exp_upper(v*v/2))
        check(0 < tail < Q(1,2), "entropy tail range")
        check(4*tail*(1-tail) >= (1-u/Q(21,5))**4,
              "variable-width Shannon/diameter barrier")
    # A flat simplex vector supported on 2k entries in the PV alpha average.
    # (2-3/4)/2^(3/2)>1/4 at q=1/2.
    check(5**2 > 2**3, "uncapped-support counterexample to PV equation (10)")


def main():
    k = verify_profile()
    check(k == ASYM, "asymptotic rational")
    check(2844973589821 < k*10**12 < 2844973589822, "asymptotic interval")
    lo, hi = overhead_bounds()
    check(0 < lo <= hi < Q(1681, 1000), "rounding overhead")
    check(k + hi/20 < CROSS < ALL_N, "all dimensions at least 400")
    count = face = 0
    for n in range(1, 400):
        if n == 266:
            low, high = face_bounds(n)
            check(CROSS < low <= high < ALL_N and not count_proves(n, ALL_N),
                  "finite bottleneck")
            check(2934246962544 < low*10**12 <= high*10**12 < 2934246962545,
                  "twelve-place all-n enclosure")
            face += 1
        elif count_proves(n, CROSS):
            count += 1
        else:
            check(n >= 3 and face_bounds(n)[1] < CROSS, f"uncovered dimension {n}")
            face += 1
    comparisons()
    print("PASS. Quadratic cells:", len(profile()[2]))
    print("Asymptotic coefficient:", k)
    print("Additive error < 1.681. Universal coefficient <", ALL_N)
    print(f"n=1..399: {count} counting certificates, {face} potential certificates.")
    print("Worst upper envelope at n=266. All other dimensions below 2.9342.")


if __name__ == "__main__":
    main()
