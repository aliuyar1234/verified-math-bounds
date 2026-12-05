"""Exact integer certificates for Track 142, Round 3.

Run python3 -I -B verify_r3.py. Use --exact-only to skip simulations.
All mathematical decisions use integer or outward rational enclosures.
The temporary C++17 programs use only this file's embedded witness and source.
GMP accelerates the optional big-integer routines. A Python fallback is included.
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import zip_longest
from math import isqrt, lcm
import math
import random
import time
from collections import defaultdict

SCALE = 10**58
COUNT = 185


def ceildiv(a, b):
    return -((-a) // b)


def add(a, b):
    return [x + y for x, y in zip_longest(a, b, fillvalue=0)]


def scale(a, c):
    return [v * c for v in a]


def product(a, b):
    z = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                z[i + j] += x * y
    return z


def shift(a):
    return [0] + a


def sub(a, b):
    return add(a, scale(b, -1))


def circle(t):
    return (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)


def atan_bound(k):
    lo = hi = 0
    for j in range(100):
        den = k ** (2 * j + 1) * (2 * j + 1)
        if den > SCALE:
            return lo - 1, hi + 1
        a, b = SCALE // den, ceildiv(SCALE, den)
        if j % 2:
            lo -= b
            hi -= a
        else:
            lo += a
            hi += b
    raise ArithmeticError("atan series")


def h_coeffs():
    a, b = atan_bound(5)
    c, d = atan_bound(239)
    lo = (16 * a - 4 * d) // 4
    hi = ceildiv(16 * b - 4 * c, 4)
    h = [(lo, hi)]
    for j in range(1, COUNT):
        s = (2 * j - 1) ** 2
        t = 4 * j * (j + 1)
        lo = lo * s // t
        hi = ceildiv(hi * s, t)
        h.append((lo, hi))
    return h


def inverse_series(p, power2):
    # Series for p^(power2/2). Evaluate 2 p v'=power2 p'v over integers.
    den = lcm(*(x.denominator for x in p))
    a = [int(x * den) for x in p]
    assert a[0] > 0
    if power2 == -1:
        v = isqrt(SCALE * SCALE * den // a[0])
        low = [v]
        high = [v + 1]
    elif power2 == -2:
        low = [SCALE * den // a[0]]
        high = [ceildiv(SCALE * den, a[0])]
    else:
        raise ValueError(power2)
    for j in range(1, COUNT):
        l = h = 0
        for i in range(1, min(len(a), j + 1)):
            k = ((power2 + 2) * i - 2 * j) * a[i]
            if k >= 0:
                l += k * low[j - i]
                h += k * high[j - i]
            else:
                l += k * high[j - i]
                h += k * low[j - i]
        low.append(l // (2 * j * a[0]))
        high.append(ceildiv(h, 2 * j * a[0]))
    return Ball(low, sum(h - l for l, h in zip(low, high)))


def convolution_center(a, b, n):
    if min(len(a), len(b)) < 22:
        return [v // SCALE for v in product(a, b)[:n]]
    # Kronecker substitution. Adding a half-base bias to every output limb
    # encodes signed coefficients without a borrow into the next limb.
    bits = (
        max(map(abs, a)).bit_length()
        + max(map(abs, b)).bit_length()
        + min(len(a), len(b)).bit_length()
        + 2
    )
    byte = (bits + 7) // 8
    bits = byte * 8

    def pack(v):
        total = 0
        for c in reversed(v):
            total = (total << bits) + c
        return total

    size = min(n, len(a) + len(b) - 1)
    modulus = 1 << (bits * size)
    mask = (1 << bits) - 1
    bias = 1 << (bits - 1)
    raw = (pack(a) * pack(b) + bias * ((modulus - 1) // mask)) % (modulus)
    raw = raw.to_bytes(byte * size, "little")
    return [
        (int.from_bytes(raw[i : i + byte], "little") - bias) // SCALE
        for i in range(0, len(raw), byte)
    ]


class Ball:
    """Truncated series center plus a single certified total coefficient error."""

    def __init__(self, a, e):
        while len(a) > 1 and a[-1] == 0:
            a.pop()
        self.a = a
        self.e = e
        self.norm = sum(map(abs, a))

    @classmethod
    def rational(cls, p):
        a = [x.numerator * SCALE // x.denominator for x in p]
        return cls(a, len(a))

    def mul(self, b, n=None):
        if n is None:
            n = COUNT
        v = convolution_center(self.a, b.a, n)
        e = ceildiv(self.norm * b.e + b.norm * self.e + self.e * b.e, SCALE) + len(v)
        return Ball(v, e)


def coefficients(polys, h):
    d, p, num, arg = polys
    v = inverse_series(p, -1)
    iv = inverse_series(d, -2)
    a = Ball.rational(arg).mul(v.mul(v))
    # Baby steps and giant steps for sum h_j a^j, in the truncated ring.
    block = isqrt(COUNT) + 1
    powers = [Ball([SCALE], 0)]
    for _ in range(block):
        powers.append(powers[-1].mul(a))
    out = Ball([0], 0)
    for start in reversed(range(0, COUNT, block)):
        accum = [0] * COUNT
        error = 0
        for off, (low, high) in enumerate(h[start : start + block]):
            pw = powers[off]
            error += high * pw.e + (high - low) * pw.norm
            for i, val in enumerate(pw.a):
                accum[i] += low * val
        part = Ball([s // SCALE for s in accum], ceildiv(error, SCALE) + COUNT)
        out = out.mul(powers[block])
        out = Ball(add(out.a, part.a), out.e + part.e)
    return Ball.rational(num).mul(v).mul(iv).mul(out)


CGRID = 10**22


@lru_cache(maxsize=10)
def circle_nodes(n):
    points = []
    for j in range(n + 1):
        x = CGRID * (n * n - j * j) // (n * n + j * j)
        y = CGRID * 2 * n * j // (n * n + j * j)
        points.extend([(x, y), (-x, y)])
    return points


def circle_data(P, rad, nodes):
    coeff = [a * rad**j for j, a in enumerate(P)]
    ints = [int(v * CGRID) for v in coeff]
    deg = len(P) - 1
    # Replace the exact node u by its rounded point, which still has modulus <=1.
    # Horner adds <2 grid units per complex multiplication and <=1 per coefficient.
    # Bound variation around each node by its derivative there, plus a global
    # second-order remainder on the unit disk. This resolves positive-axis
    # cancellations in the large damping terms without a fine angular grid.
    deriv = [i * x for i, x in enumerate(ints)][1:]
    second = sum(i * (i - 1) * abs(x) for i, x in enumerate(ints))
    step = F(1, nodes) + F(2, CGRID)
    hold = ceildiv(second * step.numerator**2, 2 * step.denominator**2) + 3 * (deg + 1)
    values = []
    errors = []
    for x, y in circle_nodes(nodes):

        def horner(q):
            a = b = 0
            for k in reversed(q):
                a, b = k + (a * x - b * y) // CGRID, (a * y + b * x) // CGRID
            return a, b

        values.append(horner(ints))
        a, b = horner(deriv)
        lip = abs(a) + abs(b) + 3 * (deg + 1)
        errors.append(hold + ceildiv(lip * step.numerator, step.denominator))
    return values, errors


def minseg(a, b):
    x, y = a
    u, v = b
    dx = u - x
    dy = v - y
    d = dx * dx + dy * dy
    t = -(x * dx + y * dy)
    if t <= 0:
        return isqrt(x * x + y * y)
    if t >= d:
        return isqrt(u * u + v * v)
    return isqrt((x * v - y * u) ** 2 // d)


def zero_free(p, r):
    # Schur recursion for reversed real polynomial. Its zeros are in the open unit disk.
    z = [x * r**j for j, x in enumerate(p)]
    den = lcm(*(x.denominator for x in z))
    a = [int(x * den) for x in z]
    while len(a) > 1:
        h, t = a[0], a[-1]
        if abs(h) <= abs(t):
            return False
        a = [h * x - t * y for x, y in zip(a[:-1], a[:0:-1])]
        g = math.gcd(*a)
        a = [x // g for x in a]
    return a[0] != 0


def circle_tail(polys, r, n, nodes=96):
    d, p, num, h = polys
    if not zero_free(d, r) or not zero_free(p, r):
        return None
    a, ea = circle_data(p, r, nodes)
    b, eb = circle_data(sub(p, h), r, nodes)
    m = min(minseg(x, y) - max(i, j) for x, y, i, j in zip(a, b, ea, eb))
    if m <= 0:
        return None
    dp, ed = circle_data(d, r, nodes)
    md = min(isqrt(x * x + y * y) - e for (x, y), e in zip(dp, ed))
    if md <= 0:
        return None
    nm = sum(abs(c) * r**i for i, c in enumerate(num))
    root = isqrt(m * CGRID)
    if not root:
        return None
    return nm * CGRID**2 / (md * root) * r ** (-n) / (1 - 1 / r)


def tail(polys, n):
    for r in map(F, ["1.24", "1.20", "1.16", "1.10", "1.065", "1.04", "1.025"]):
        for mesh in (48, 192):
            v = circle_tail(polys, r, n, mesh)
            if v is not None:
                return v
    return None


def moment_rho():
    # Cubic polynomial majorants of sqrt(y^2), chosen by two rational parameters.
    for i in range(775):
        x = F(2 * i + 1, 200)
        m = 2 + x * x
        n = 6 + 9 * x * x + F("49.423") * x**3
        u = (n - m) / (m - 1)
        v = u - m
        root = lambda a: F(isqrt(10**12 * a.numerator // a.denominator), 10**6)
        d = root(v)
        s = root(u + 2 * d)
        for x in (F(i, 100), F(i + 1, 100)):
            m = 2 + x * x
            n = 6 + 9 * x * x + F("49.423") * x**3
            top = (
                n
                + (-2 * s * s + 3 * d) * m
                + (s**4 - s * s * d + 3 * d * d)
                + d * d * (s * s + d)
            )
            assert top <= F(97748, 100000) * 2 * s**3 * d


# Integer enclosure of the remaining moment and profile optimization.
LOWGRID = 10**11


def upper_grid(x):
    return ceildiv(x.numerator * LOWGRID, x.denominator)


def lower_grid(x):
    return x.numerator * LOWGRID // x.denominator


def joint_lower(groups, target):
    """Cover every residual rectangle and the complete first-projection interval."""
    moment_rho()
    e, Q, B = F(37, 50), 10**11, 2**20

    def slope(g):
        l = F(g["ell"])
        return l + (F(7, 5000) * l if g.get("transfer") else 0)

    groups = sorted(groups, key=slope)
    ell = [F(0)] + [slope(g) for g in groups]
    beta = [F(0)] + [
        F(g["beta"]) * (1 if g.get("transfer") else e / F(3707, 5000)) for g in groups
    ]
    coeff = []
    for g in groups:
        d = F(g["delta"])
        coeff.append(
            [
                tuple(
                    map(
                        upper_grid,
                        (
                            a
                            + (
                                F(7, 5000) * (1 + F(g["ell"]) ** 2)
                                if g.get("transfer")
                                else 0
                            ),
                            b * d * d - d,
                            c * d**4,
                            k * d**6,
                        ),
                    )
                )
                for a, b, c, k in (map(F, row) for row in g["polys"])
            ]
        )
    DEN = 1000 * B**9
    cap0 = upper_grid(F(3707, 5000) * F(97748, 100000) ** 2)
    end = upper_grid(F(886227, 10**6))
    assert F(886227, 10**6) ** 2 > F(h_coeffs()[0][1], SCALE)
    cuts = []
    for i in range(len(ell)):
        for k in range(i, len(ell)):
            for j in [0] if i == k else range(1, 12):
                w = F(j, 12)
                l = ell[i] + w * (ell[k] - ell[i])
                off = 2 * w * (1 - w) * (beta[i] - beta[k]) ** 2 / e
                cuts.append(
                    (i, k, j, lower_grid(l), lower_grid(l * l + off + 1 / target))
                )

    def caps(a, b, p, q):
        # The four Bernstein values of a cubic in r^2 are its blossom at
        # (lo,lo,lo), (lo,lo,hi), (lo,hi,hi), (hi,hi,hi).
        lo, hi = a * a, b * b
        mon = []
        for x in (p, q):
            x4 = 2 * B * B + x * x
            x6 = 6000 * B**3 + 9000 * x * x * B + 49423 * x**3
            for i, j, k in [(lo, lo, lo), (lo, lo, hi), (lo, hi, hi), (hi, hi, hi)]:
                mon.append(
                    (
                        (i + j + k) * (DEN // B**2),
                        (i * j + j * k + k * i) * x4 * (DEN // B**6),
                        3 * i * j * k * x6,
                    )
                )
        mul = 3 * DEN
        # Candidate selection only. Each of the selected majorants is tested
        # against all eight integer corners before it can enter a proof.
        mid = mon[1]
        out = [cap0]
        for polys in coeff:

            def at_center(v):
                return mul * v[0] + sum(c * y for c, y in zip(v[1:], mid))

            from heapq import nsmallest

            pick = nsmallest(3, polys, key=at_center)
            out.append(
                min(
                    v[0]
                    + ceildiv(
                        max(v[1] * u + v[2] * w + v[3] * y for u, w, y in mon), mul
                    )
                    for v in pick
                )
                + upper_grid(F(1, 10**7))
            )
        return out

    def covers(v):
        intervals = []
        for i, k, j, l, bias in cuts:
            gap = bias - ceildiv((12 - j) * v[i] + j * v[k], 12) - 2
            if gap > 0:
                root = isqrt(gap * Q)
                intervals.append((l + 1 - root, l + root))
        reach = 0
        for l, h in sorted(intervals):
            if l > reach:
                return False
            reach = max(reach, h)
            if reach >= end:
                return True
        return False

    todo = [(0, ceildiv(97748 * B, 100000), 0, 31 * B // 4)]
    count = 0
    while todo:
        a, b, p, q = todo.pop()
        count += 1
        if covers(caps(a, b, p, q)):
            continue
        if b - a <= 1 and q - p <= 1:
            raise ArithmeticError(("uncovered residual rectangle", a, b, p, q))
        if (b - a) * 7 >= q - p and b - a > 1:
            m = (a + b) // 2
            todo.extend([(a, m, p, q), (m, b, p, q)])
        else:
            m = (p + q) // 2
            todo.extend([(a, b, p, m), (a, b, m, q)])
    print("Exact scalar-game lower bound", target, "rectangles", count, flush=True)
    return target


# All constants below are data used to choose exact positive dyadic weights.
# The Gaussian masses and Schur complements are evaluated separately.
POLAR = 1 << 59
PRICE = 1 << 44
ACC = 10**95


def polar_tables(g):
    from math import factorial

    step = F(g["step"])
    nt = g["nt"]
    nr = int(8 / step)
    assert step.numerator == 1 and nr * step == 8
    alo, ahi = atan_bound(5)
    blo, bhi = atan_bound(239)
    pl = F(16 * alo - 4 * bhi, SCALE)
    ph = F(16 * ahi - 4 * blo, SCALE)
    center = (pl + ph) / 2
    nu = F(isqrt(ACC**2 * center.numerator // (4 * center.denominator)), ACC)
    # The recurrence uses a downward-truncated fixed-point term for exp(-r^2).
    # Its absolute term error at any index is <= exp(64)/(ACC) times the index,
    # from repeated application of |err_{j+1}| <= 64 |err_j|/(j+1)+1/ACC.
    assert 3**64 * 500**3 * 10**40 < ACC and F(64) ** 445 / factorial(445) < F(
        1, 10**64
    )

    def tails(r):
        x = r * r
        v = ACC
        ex = erf = 0
        for k in range(445):
            sig = (-1) ** k
            ex += sig * v
            erf += sig * (v // (2 * k + 1))
            v = v * x.numerator // ((k + 1) * x.denominator)
        ex = F(ex, ACC)
        vals = [ex, r * ex + nu - r * F(erf, ACC)]
        for k in range(2, 7):
            vals.append(r**k * ex + F(k, 2) * vals[-2])
        return vals

    # The smallest denominator used below is 2*pi. All endpoint approximations are
    # much tighter than 10^-30, including r^6 and the odd radial antiderivative.
    grid = [tails(i * step) for i in range(nr + 1)]

    def snap(x, unit):
        return (x.numerator * unit) // x.denominator

    radial = [
        [snap(a - b, POLAR) for a, b in zip(u, v)] for u, v in zip(grid, grid[1:])
    ]
    rad_tail = grid[-1]

    @lru_cache(maxsize=None)
    def trig(j):
        j %= 4 * nt
        sg = (j // nt) % 4
        a = F(j % nt, 2 * nt) * center
        x = snap(a, ACC)
        v = ACC
        si = co = 0
        for k in range(100):
            if k % 4 == 0:
                co += v
            elif k % 4 == 1:
                si += v
            elif k % 4 == 2:
                co -= v
            else:
                si -= v
            v = v * x // ((k + 1) * ACC)
        co, si = F(co, ACC), F(si, ACC)
        return [(co, si), (-si, co), (-co, -si), (si, -co)][sg]

    angular = []
    mid = []
    for i in range(nt):
        row = [F(1, nt)]
        choice = [1 << 24]
        for h in range(1, 5):
            c, s = trig(4 * i * h)
            d, t = trig(4 * (i + 1) * h)
            row.extend([(t - s) / (2 * h * center), (c - d) / (2 * h * center)])
            choice.extend(snap(x, 1 << 24) for x in trig((4 * i + 2) * h))
        angular.append([snap(x, POLAR) for x in row])
        mid.append(choice)
    return radial, angular, mid, rad_tail


def polynomial_bases(ell, beta):
    # Coefficient tuples are (radial power, angular harmonic, real, imaginary).
    # Intervals for 1/sqrt(2) are supplied via the error budget in the Schur matrix.
    inv = F(isqrt(ACC**2 // 2), ACC)
    B = [
        [(0, 0, 1, 0)],
        [(2, 0, 1, 0), (0, 0, -1, 0)],
        [(2, 2, inv, 0)],
        [(0, 0, 0, 1)],
        [(2, 0, 0, 1), (0, 0, 0, -1)],
        [(2, 2, 0, -inv)],
        [(1, 1, 1, 0)],
        [(3, 1, inv, 0), (1, 1, -2 * inv, 0)],
        [(1, 1, 0, 1)],
        [(3, 1, 0, inv), (1, 1, 0, -2 * inv)],
        [(1, -1, 1, 0)],
        [(1, -1, 0, 1)],
    ]
    return B, [(1, 1, ell - 2 * beta, 0), (3, 1, beta, 0)]


def matinv(a):
    n = len(a)
    mat = [
        [F(v) for v in row] + [F(i == j) for j in range(n)] for i, row in enumerate(a)
    ]
    for i in range(n):
        d = mat[i][i]
        assert d > 0
        mat[i] = [v / d for v in mat[i]]
        for j in range(n):
            if i != j:
                c = mat[j][i]
                mat[j] = [x - c * y for x, y in zip(mat[j], mat[i])]
    return [r[n:] for r in mat]


def posdef_integer(mat):
    # Exact fraction-free symmetric Gaussian elimination, testing all leading pivots.
    prev = 1
    n = len(mat)
    assert all(mat[i][j] == mat[j][i] for i in range(n) for j in range(i))
    for k in range(n):
        v = mat[k][k]
        if v <= 0:
            return False
        for i in range(k + 1, n):
            for j in range(i, n):
                x = (mat[i][j] * v - mat[k][i] * mat[k][j]) // prev
                mat[i][j] = x
        prev = v
    return True


def psd_rational(mat):
    mat = [list(map(F, row)) for row in mat]
    len(mat)
    # Dominance matrices in these data are strictly positive. Check exact pivots.
    den = lcm(*(x.denominator for row in mat for x in row))
    assert posdef_integer([[int(x * den) for x in row] for row in mat])


def price_schur(g, raw, tail):
    q = 10**25
    e = PENALTY if "source" in g else F(37, 50)
    delta = F(g["delta"])
    assert 0 < delta < e
    ell = F(g["ell"])
    beta = F(g["beta"])
    root_slack = F(1, 10**40)
    B, L = polynomial_bases(ell, beta)
    E, R = ([[F(v) for v in row] for row in g[k]] for k in ["E", "R"])
    MI = [[F(0)] * 12 for _ in range(12)]
    for k, block in [(0, E), (3, E), (6, R), (8, R), (10, [[e, 0], [0, e]])]:
        psd_rational(block)
        inv = matinv(block)
        for i, row in enumerate(inv):
            MI[k + i][k : k + len(row)] = row
    for a, dd in [(E, [-1, e, e]), (E, [e - delta, 0, 0]), (R, [-1, e]), (R, [e, 0])]:
        psd_rational(
            [
                [x - (F(dd[i]) if j == i else 0) for j, x in enumerate(row)]
                for i, row in enumerate(a)
            ]
        )

    def kernels(a, b):
        res = {}
        for k, h, re, im in a:
            for l, j, rv, iv in b:
                harm = j - h
                idx = k + l
                terms = [(0 if harm == 0 else 2 * abs(harm) - 1, re * rv + im * iv)]
                if harm:
                    terms.append(
                        (2 * abs(harm), (im * rv - re * iv) * (1 if harm > 0 else -1))
                    )
                for mode, w in terms:
                    res[9 * idx + mode] = res.get(9 * idx + mode, 0) + w
        return [(k, F(v)) for k, v in res.items() if v]

    BB = [[kernels(a, b) for b in B] for a in B]
    BL = [kernels(a, L) for a in B]
    LL = kernels(L, L)
    # With steps >=2^-15, inverse prices are <=2^15. Replacing the sole irrational
    # basis coefficient by its 95-digit lower approximation changes every entry by <10^-40.
    for (node, cap, recipe), line in zip(g["nodes"], raw, strict=True):
        nums = list(map(int, line.split()))
        assert len(nums) == 254 and all(i >= 0 for i in nums[1::2])
        mom = [(F(x, PRICE), F(y, PRICE)) for x, y in zip(nums[::2], nums[1::2])]
        s = F(node)
        v, er = mom[0]
        mass = (v + 10**6 * tail[0], er + root_slack)
        mom = mom[1:]
        a = mom[:63]
        b = mom[63:]
        for j in range(7):
            x, err = a[9 * j]
            a[9 * j] = (x + tail[j] / 10**6, err + root_slack)

        if "source" in g:
            factor = F(recipe)
            assert F(1, 4) <= factor <= 4
            mass = tuple(x * factor for x in mass)
            a = [(x / factor, err / factor) for x, err in a]
            b = [(x / factor, err / factor) for x, err in b]

        def extract(k, t):
            return (
                sum(c * t[i][0] for i, c in k),
                root_slack + sum(abs(c) * t[i][1] for i, c in k),
            )

        G = [[extract(BB[i][j], a) for j in range(12)] for i in range(12)]
        v = [extract(z, b) for z in BL]
        cs, ce = extract(LL, a)
        aa = [
            [MI[i][j] - G[i][j][0] for j in range(12)] + [v[i][0] + s * G[i][0][0]]
            for i in range(12)
        ]
        err = [
            [G[i][j][1] for j in range(12)] + [v[i][1] + s * G[i][0][1]]
            for i in range(12)
        ]
        ct = mass[0] + cs + 2 * s * v[0][0] + s * s * G[0][0][0] + 2 * beta * beta / e
        ee = mass[1] + ce + 2 * s * v[0][1] + s * s * G[0][0][1]
        aa.append([row[-1] for row in aa] + [F(cap) + F(1, 10**7) - ct])
        err.append([row[-1] for row in err] + [ee])
        # Gershgorin controls every entry error and rounding of the integer center.
        mat = [[int(x * q) for x in row] for row in aa]
        for i in range(13):
            mat[i][i] -= (
                ceildiv((sum(err[i]) * q).numerator, (sum(err[i]) * q).denominator) + 13
            )
        assert posdef_integer(mat), (ell, s, "price Schur")


def physical_majorants(g):
    from math import comb

    nodes = [(F(r), F(cap)) for r, cap, price in g["nodes"]]
    assert nodes[0][0] == 0 and all(a[0] < b[0] for a, b in zip(nodes, nodes[1:]))
    # Bernstein coefficients on a rational interval, in a common integer scale.
    matrix = [[comb(k, j) * (60 // comb(6, j)) for j in range(k + 1)] for k in range(7)]
    for coeff in g["polys"]:
        v = list(map(F, coeff))
        assert v[-1] >= 0
        pol = [v[0], 0, v[1], 0, v[2], 0, v[3]]
        pd = lcm(*(x.denominator for x in pol))
        pp = [int(x * pd) for x in pol]

        def basis(l, r):
            den = lcm(l.denominator, r.denominator)
            left = int(l * den)
            width = int((r - l) * den)
            factor = 60 * pd * den**6
            mon = [
                width**j
                * sum(
                    pp[i] * comb(i, j) * left ** (i - j) * den ** (6 - i)
                    for i in range(j, 7)
                )
                for j in range(7)
            ]
            return [sum(c * y for c, y in zip(row, mon)) for row in matrix], factor, mon

        def segment(l, r, a, b, depth=0):
            bb, scale, _ = basis(l, r)
            cd = lcm(a.denominator, b.denominator)
            la = int(a * cd)
            ra = int(b * cd)
            if all(
                6 * cd * x >= scale * ((6 - j) * la + j * ra) for j, x in enumerate(bb)
            ):
                return
            assert depth < 28, (l, r, coeff)
            mid = (l + r) / 2
            v = (a + b) / 2
            segment(l, mid, a, v, depth + 1)
            segment(mid, r, v, b, depth + 1)

        for (l, a), (r, b) in zip(nodes, nodes[1:]):
            segment(l, r, a, b)
        s, cap = nodes[-1]
        u = s
        for _ in range(24):
            _, scale, mon = basis(u, u + 1)
            unit = scale // 60
            if (
                mon[0] >= unit * (cap + 2 * (u - s))
                and mon[1] >= 2 * unit
                and all(x >= 0 for x in mon[2:])
            ):
                break
            v = u + 1
            segment(u, v, cap + 2 * (u - s), cap + 2 * (v - s))
            u = v
        else:
            raise ArithmeticError("Uncertified affine tail")


def check_prices(data, extra):
    import itertools, os, pathlib, subprocess, tempfile
    from concurrent.futures import ThreadPoolExecutor

    assert all(type(g["source"]) is int and 0 <= g["source"] < len(data) for g in extra)
    grid_cache = {}
    for g in data:
        key = g["step"], g["nt"]
        if key not in grid_cache:
            grid_cache[key] = polar_tables(g)
    # Keep compilation and all generated files local to the verifier folder.
    folder = pathlib.Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix=".round3-", dir=folder) as tmp:
        tmp = pathlib.Path(tmp)
        src = tmp / "price.cpp"
        binary = tmp / "price"
        src.write_text(INTEGER_PRICE_SOURCE)
        env = dict(os.environ, TMPDIR=str(tmp), CLANG_MODULE_CACHE_PATH=str(tmp))
        subprocess.run(
            ["c++", "-std=c++17", "-O3", str(src), "-o", str(binary)],
            env=env,
            check=True,
        )

        def integrate(g):
            r, a, m, t = grid_cache[g["step"], g["nt"]]
            flat = itertools.chain.from_iterable
            params = flat(side for _, _, recipe in g["nodes"] for side in recipe)
            text = f"{len(r)} {len(a)} {len(g['nodes'])} {F(g['step']).denominator}\n"
            text += " ".join(
                map(str, itertools.chain(flat(r), flat(a), flat(m), params))
            )
            out = subprocess.run(
                [str(binary)], input=text, text=True, capture_output=True, check=True
            )
            return out.stdout.splitlines(), t

        with ThreadPoolExecutor(max_workers=4) as ex:
            for i, (g, (rows, t)) in enumerate(
                zip(data, ex.map(integrate, data), strict=True)
            ):
                if g["polys"]:
                    price_schur(g, rows, t)
                    physical_majorants(g)
                for other in extra:
                    if other["source"] == i:
                        assert len(other["nodes"]) == len(g["nodes"])
                        price_schur(other, rows, t)
                        physical_majorants(other)
    print(
        "Exact polar price and polynomial checks",
        sum(len(g["nodes"]) for g in [gg for gg in data + extra if gg["polys"]]),
        "nodes",
        sum(len(g["polys"]) for g in [gg for gg in data + extra if gg["polys"]]),
        "majorants",
        flush=True,
    )


INTEGER_PRICE_SOURCE = r"""// Integrate exact positive step prices on Gaussian polar cells. Inputs for
// the angular and radial moments have error at most two units of their grid.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Int = std::int64_t;
using Wide = __int128_t;
using Modes = std::array<Int, 9>;
using Radial = std::array<Int, 7>;
using Polynomial = std::array<Modes, 7>;
constexpr Int moment_grid = Int(1) << 59;
constexpr Int choice_grid = Int(1) << 24;

Int narrow(Wide x) {
    if (x < std::numeric_limits<Int>::min() || x > std::numeric_limits<Int>::max())
        throw std::overflow_error("64-bit conversion");
    return Int(x);
}
Wide magnitude(Wide x) { return x < 0 ? -x : x; }
Wide add_checked(Wide a, Wide b) {
    Wide result;
    if (__builtin_add_overflow(a, b, &result)) throw std::overflow_error("128-bit sum");
    return result;
}
Int integer_root(Int x) {
    if (x < 1) return 0;
    Int a = Int(1) << ((64 - __builtin_clzll(x) + 1) / 2);
    while (true) {
        Int b = (a + x / a) / 2;
        if (b >= a) return a;
        a = b;
    }
}
struct Ball { Int center, error; };
struct Sum { Wide center = 0, error = 0; };

void add_product(Sum& result, Ball a, Ball b) {
    result.center = add_checked(result.center, Wide(a.center) * b.center);
    Wide error = add_checked(magnitude(a.center) * b.error, magnitude(b.center) * a.error);
    error = add_checked(error, Wide(a.error) * b.error);
    result.error = add_checked(result.error, error);
}
Ball rescale(Sum v) {
    Wide ceil_error = v.error / moment_grid + (v.error % moment_grid != 0);
    return {narrow(v.center / moment_grid), narrow(ceil_error + 1)};
}

// Evaluating the stored polynomial only chooses a positive step price. Its
// exact value, returned in units of 2^-22, is used throughout the proof.
Modes radial_polynomial(const Polynomial& p, int cell, int step_denominator) {
    Modes spectrum{};
    for (int h = 0; h != 9; ++h) {
        Int v = 0;
        for (int k = 6; k >= 0; --k)
            v = narrow(Wide(v) * (2 * cell + 1) / (2 * step_denominator) + p[k][h]);
        spectrum[h] = v;
    }
    return spectrum;
}
Int step_price(const Modes& spectrum, const Modes& midpoint) {
    Wide v = 0;
    for (int h = 0; h != 9; ++h)
        v = add_checked(v, Wide(spectrum[h]) * midpoint[h]);
    return std::max<Int>(128, integer_root(narrow(std::max<Wide>(0, v / choice_grid))));
}
void emit(Sum v) {
    Ball b = rescale(v);
    std::cout << b.center << ' ' << b.error << ' ';
}
void integrate(const std::vector<Radial>& radial, const std::vector<Modes>& angular,
               const std::vector<Modes>& midpoints, int step_denominator,
               const std::array<Polynomial, 2>& recipe) {
    std::array<std::array<std::array<Sum, 9>, 7>, 2> moments{};
    Sum mass{};
    for (int ir = 0; ir != int(radial.size()); ++ir) {
        auto plus = radial_polynomial(recipe[0], ir, step_denominator);
        auto minus = radial_polynomial(recipe[1], ir, step_denominator);
        std::array<std::array<Sum, 9>, 2> fourier{};
        Sum angular_mass{};
        for (int it = 0; it != int(angular.size()); ++it) {
            Int wp = step_price(plus, midpoints[it]);
            Int wm = step_price(minus, midpoints[it]);
            // Rounded reciprocal prices on the 2^-44 grid. Division and then
            // halving leave at most two grid units of absolute uncertainty.
            Int ip = narrow((Wide(1) << 66) / wp);
            Int im = narrow((Wide(1) << 66) / wm);
            Ball symmetric{narrow((Wide(ip) + im) / 2), 2};
            Ball antisymmetric{narrow((Wide(ip) - im) / 2), 2};
            for (int h = 0; h != 9; ++h) {
                Ball cell{angular[it][h], 2};
                add_product(fourier[0][h], symmetric, cell);
                add_product(fourier[1][h], antisymmetric, cell);
            }
            Int mean_price = narrow((Wide(wp) + wm) * (Int(1) << 21));
            add_product(angular_mass, {mean_price, 0}, {angular[it][0], 2});
        }
        add_product(mass, {radial[ir][0], 2}, rescale(angular_mass));
        for (int k = 0; k != 2; ++k) {
            for (int h = 0; h != 9; ++h) {
                Ball coefficient = rescale(fourier[k][h]);
                for (int j = 0; j != 7; ++j)
                    add_product(moments[k][j][h], {radial[ir][j], 2}, coefficient);
            }
        }
    }
    emit(mass);
    for (auto& parity : moments)
        for (auto& degree : parity)
            for (auto& mode : degree) emit(mode);
    std::cout << '\n';
}
int main() {
    try {
        int nr, nt, count, step_denominator;
        if (!(std::cin >> nr >> nt >> count >> step_denominator) || nr < 1 || nr > 1000 ||
            nt < 1 || nt > 300 || count < 1 || count > 200 ||
            step_denominator < 1 || step_denominator > 1000) throw std::runtime_error("polar grid");
        std::vector<Radial> radial(nr);
        std::vector<Modes> angular(nt), midpoints(nt);
        for (auto& row : radial) for (auto& v : row) std::cin >> v;
        for (auto& row : angular) for (auto& v : row) std::cin >> v;
        for (auto& row : midpoints) for (auto& v : row) std::cin >> v;
        for (int i = 0; i != count; ++i) {
            std::array<Polynomial, 2> recipe{};
            for (auto& p : recipe) for (auto& row : p) for (auto& v : row) std::cin >> v;
            if (!std::cin) throw std::runtime_error("incomplete integer witness");
            integrate(radial, angular, midpoints, step_denominator, recipe);
        }
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
"""


def cubic_check():
    from itertools import combinations, permutations
    from collections import Counter
    from math import prod, factorial, comb

    @lru_cache(None)
    def edges(n):
        return tuple(combinations(range(n), 2))

    @lru_cache(None)
    def actions(n):
        E = edges(n)
        return tuple(
            tuple(E.index(tuple(sorted((v[i], v[j])))) for i, j in E)
            for v in permutations(range(n))
        )

    cache = {}

    def key(n, e):
        if e not in cache:
            orbit = {tuple(e[i] for i in perm) for perm in actions(n)}
            rep = min(orbit)
            cache.update(dict.fromkeys(orbit, rep))
        return cache[e]

    def cumulant(n):
        E = edges(n)
        degs = [3] * n
        values = [0] * len(E)
        out = Counter()

        def visit(j):
            if j == len(E):
                if any(degs):
                    return
                reached = {0}
                for _ in range(n):
                    for (a, b), c in zip(E, values):
                        if c and (a in reached or b in reached):
                            reached.update((a, b))
                if len(reached) == n:
                    out[key(n, tuple(values))] += F(
                        6**n, prod(factorial(e) for e in values)
                    )
                return
            a, b = E[j]
            for k in range(min(degs[a], degs[b]) + 1):
                degs[a] -= k
                degs[b] -= k
                values[j] = k
                if b < n - 1 or degs[a] == 0:
                    visit(j + 1)
                degs[a] += k
                degs[b] += k

        visit(0)
        return out

    def expand(kind, *ix):
        fresh = object
        if kind == "f":
            return [(F(1), [ix])]
        if kind == "G":
            a, b = fresh(), fresh()
            return terms(expand("f", a, b, ix[0]), expand("f", a, b, ix[1]))
        if kind == "S":
            a, *rest = ix
            out = []
            for i, b in enumerate(rest):
                c, d = rest[:i] + rest[i + 1 :]
                z = fresh()
                out.append((F(1, 3), [(a, b, z), (c, d, z)]))
            return out
        if kind == "D":
            a, b, c = ix
            z = fresh()
            return terms(expand("f", a, b, z), expand("G", z, c))
        if kind == "U":
            a, b, c = ix
            z, w = fresh(), fresh()
            return terms(expand("S", a, b, z, w), expand("f", z, w, c))
        if kind == "B":
            z, w = fresh(), fresh()
            return terms(expand("f", z, w, ix[0]), expand("G", z, w))
        raise ValueError(kind)

    def terms(*polys):
        out = [(F(1), [])]
        for poly in polys:
            out = [(a * b, t + u) for a, t in out for b, u in poly]
        return out

    def inner(x, y, n):
        ix = [object() for _ in range(n)]
        return terms(expand(x, *ix), expand(y, *ix))

    def graphs(expr):
        sums = Counter()
        for mult, poly in expr:
            for coef, tensors in poly:
                ends = defaultdict(list)
                n = len(tensors)
                for i, t in enumerate(tensors):
                    for v in t:
                        ends[v].append(i)
                assert all(len(e) == 2 and e[0] != e[1] for e in ends.values())
                degree = Counter(tuple(e) for e in ends.values())
                sums[key(n, tuple(degree[e] for e in edges(n)))] += mult * coef
        return sums

    a, b, c, d, e, f = "abcdef"
    trace = terms(
        expand("S", a, b, c, d), expand("S", c, d, e, f), expand("S", e, f, a, b)
    )
    A0 = terms(
        expand("f", a, b, c), expand("f", d, e, c), expand("G", a, d), expand("G", b, e)
    )
    assert cumulant(4) == graphs(
        [(1296, inner("G", "G", 2)), (1944, inner("S", "S", 4))]
    )
    rhs = graphs(
        [
            (F(135, 2), trace),
            (-20, inner("D", "D", 3)),
            (F(45, 2), inner("B", "B", 1)),
            (F(165, 2), inner("D", "U", 3)),
            (45, inner("U", "U", 3)),
            (45, A0),
        ]
    )
    assert cumulant(6) == {k: 46656 * v for k, v in rhs.items()}
    # N(y)^2 * 54/100 <= 49.423^2 (1+3y^2/2)^3, by exact Bernstein subdivision.
    a = [F(1), 0, F(3, 2)]
    n = [F(95, 2), F(165, 2), F(45), F(135, 2)]
    p = sub(
        scale(product(a, product(a, a)), F("49.423") ** 2),
        scale(product(n, n), F(54, 100)),
    )
    for i in range(500):
        z = F(i, 500)
        v = [
            sum(p[l] * comb(l, j) * z ** (l - j) for l in range(j, 7)) / 500**j
            for j in range(7)
        ]
        assert (
            min(
                sum(v[j] * F(comb(k, j), comb(6, j)) for j in range(k + 1))
                for k in range(7)
            )
            > 0
        )
    print("Exact cubic cumulants and sixth-moment coefficient 49.423", flush=True)


# The finite games use the bin width 1/384 and phase shifts d/1024.
RAD_SCALE = 10**32
BETA_SCALE = 10**100


def scaled_sqrt(x, unit):
    a = isqrt(x.numerator * unit**2 // x.denominator)
    return a, a + 1


def nu_interval():
    p = h_coeffs()[0]
    return scaled_sqrt(F(p[0], SCALE), RAD_SCALE)[0], scaled_sqrt(
        F(p[1], SCALE), RAD_SCALE
    )[1]


@lru_cache(maxsize=64)
def exp_order(bucket):
    from math import factorial

    n = 3 * bucket + 256
    assert n > 2 * bucket and 2 * bucket**n * 10**102 < factorial(n)
    return n


@lru_cache(maxsize=32768)
def beta_moments(shift):
    """E[y^k exp(-d^2 y)], y ~ Beta(1/2,3/2), k <= 7."""
    H = BETA_SCALE
    assert 0 <= shift <= 24 * 1024
    if not shift:
        v = F(1)
        out = []
        for j in range(24):
            out.append(
                (
                    v.numerator * H // v.denominator,
                    ceildiv(v.numerator * H, v.denominator),
                )
            )
            v *= F(2 * j + 1, 2 * j + 4)
        return out
    a, b = shift * shift, 1024**2
    if a < b:
        # Positive moments of the beta law at d=0 and the alternating
        # series about zero avoid division by a very small d^2.
        start = F(1)
        out = []
        for j in range(24):
            t = start.numerator * H // start.denominator
            total = 0
            for k in range(100):
                total += (1 - 2 * (k % 2)) * t
                t = t * a * (2 * j + 2 * k + 1) // (b * (k + 1) * (2 * j + 2 * k + 4))
            assert math.factorial(100) > H
            out.append((max(0, total - 10101), min(H, total + 10101)))
            start *= F(2 * j + 1, 2 * j + 4)
        return out
    n = exp_order(32 * ceildiv(a, 32 * b))
    grid = 10**150
    x = y = grid
    den = m0 = m1 = 0
    for j in range(n):
        den += x
        m0 += y
        m1 += y // (2 * (j + 2))
        x = x * a // ((j + 1) * b)
        y = y * a * (2 * j + 3) // ((j + 1) * b * (2 * j + 4))
    # Each recurrence floor costs at most one unit times exp(d^2) at
    # a later term. The sums are divided by exp(d^2) >= 1.
    assert 20 * (n + 1) ** 2 * 10**100 < grid
    err = 10**7
    out = []
    for m in (m0, m1):
        center = m * H // den
        out.append((max(0, center - err), min(H, center + err)))
    for j in range(22):
        lo, hi = out[-1]
        l, h = out[-2]
        k = 2 * (j + 2) * b + 2 * a
        v = (2 * j + 1) * b
        out.append(
            (
                max(0, (k * lo - v * h) // (2 * a)),
                min(H, ceildiv(k * hi - v * l, 2 * a)),
            )
        )
    assert all(0 <= l <= h <= H for l, h in out)
    return out


@lru_cache(maxsize=128)
def derivative_terms(p, q):
    from math import comb, factorial

    terms = []
    for a, fac, add in [(p, 1, 1), (p - 1, p, 0)]:
        for j in range(min(a, q) + 1):
            order = a + q - j
            pw = a + q - 2 * j + add
            terms.append(
                (
                    order,
                    pw,
                    fac * comb(a, j) * comb(q, j) * factorial(j) * (-1) ** order,
                )
            )
    return terms


@lru_cache(maxsize=500000)
def conditional_moment(shift, p, q):
    """Unnormalized conditional Hermite coefficient divided by nu."""
    moments = beta_moments(abs(shift))
    mx = p + q + 1
    den = BETA_SCALE * 1024**mx
    lo = hi = 0
    for j, k, c in derivative_terms(p, q):
        c *= shift**k * 1024 ** (mx - k)
        a, b = moments[j]
        lo += c * (a if c >= 0 else b)
        hi += c * (b if c >= 0 else a)
    return lo * RAD_SCALE // den, ceildiv(hi * RAD_SCALE, den)


@lru_cache(maxsize=1)
def radial_weights():
    from math import factorial, comb

    # J_k(r) = integral from r to infinity of 2 u^(k+1) exp(-u^2) du.
    n = 384
    u = 10**68
    nu = nu_interval()
    nu = (nu[0] * (u // RAD_SCALE), nu[1] * (u // RAD_SCALE))
    assert 500**3 * 3**36 * 10**64 < ACC
    assert F(36) ** 445 / factorial(445) < F(1, 10**70)

    def endpoint(i):
        ex = er = 0
        t = ACC
        for j in range(445):
            v = 1 - 2 * (j % 2)
            ex += v * t
            er += v * (t // (2 * j + 1))
            t = t * i * i // (n * n * (j + 1))
        # Both approximations (for exp and the averaged integral) have
        # absolute error below 10^-63, including all term rounding.
        err = u // 10**63 + 2
        e0 = ex * u // ACC
        e1 = er * u // ACC
        low, high = e0 - err, e0 + err
        arr = [
            (low, high),
            (
                nu[0] + i * (low - e1 - err) // n,
                nu[1] + ceildiv(i * (high - e1 + err), n),
            ),
        ]
        for k in range(2, 24):
            l, h = arr[-2]
            c = i**k
            den = n**k
            arr.append(
                (
                    c * low // den + k * l // 2,
                    ceildiv(c * high, den) + ceildiv(k * h, 2),
                )
            )
        return arr

    grid = [endpoint(i) for i in range(6 * n + 1)]
    out = {}
    for l in range(24):
        for m in range(12):
            if l + 2 * m >= 24:
                continue
            co = [
                (-1) ** (m + k) * (factorial(m) // factorial(k)) * comb(m + l, m - k)
                for k in range(m + 1)
            ]
            cum = []
            for row in grid:
                lo = hi = 0
                for k, c in enumerate(co):
                    a, b = row[l + 2 * k]
                    lo += c * (a if c >= 0 else b)
                    hi += c * (b if c >= 0 else a)
                cum.append((lo * RAD_SCALE // u, ceildiv(hi * RAD_SCALE, u)))
            out[l, m] = (
                [(a - d, b - c) for (a, b), (c, d) in zip(cum, cum[1:])],
                cum[-1],
            )
    return out


def interval_product(a, b):
    v = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return min(v), max(v)


@lru_cache(maxsize=65536)
def radial_amplitude(rule, p, q, m):
    U = RAD_SCALE
    cells, tail = radial_weights()[abs(1 - p + q), m]
    lo = hi = 0
    for cell, d in zip(cells, rule, strict=True):
        a, b = interval_product(cell, conditional_moment(d, p, q))
        lo += a
        hi += b
    lo, hi = interval_product((lo, hi), nu_interval())
    # Beyond radius six the physical map returns the phase of
    # the conditioning coordinate.
    if p + q == 0:
        lo += tail[0] * U**2
        hi += tail[1] * U**2
    return lo, hi


def radial_prefix(kind, data, n):
    from math import factorial

    assert 1 <= n <= 12
    if kind == "radial":
        g, left, right = data
        assert type(g) is int and g >= 0
        base = [F(1)]
        auxiliary = (-1) ** g
        # p,q belong to the auxiliary coordinate.
        prep_degree = 2 * g + 1
    else:
        alpha, auxiliary, left, right = data
        alpha = F(alpha)
        assert 0 <= alpha <= 1 and auxiliary in (-1, 1)
        base = [1 - alpha, -alpha]
        prep_degree = 1
    left = tuple(left)
    right = tuple(right) if right != 0 else left
    assert len(left) == len(right) == 2304
    assert all(type(d) is int and abs(d) <= 24 * 1024 for d in left + right)
    out = [[F(0), F(0)] for _ in range(n)]
    powers = [[F(1)]]
    for _ in range(2 * n):
        powers.append(product(powers[-1], base)[:n])
    for p in range((2 * n - 1) // prep_degree + 1):
        for q in range((2 * n - 1) // prep_degree + 1 - p):
            degree = p + q
            l = abs(1 - p + q)
            j0 = (prep_degree * degree + l - 1) // 2
            if j0 >= n:
                continue
            for m in range(n - j0):
                a = radial_amplitude(left, p, q, m)
                b = radial_amplitude(right, p, q, m)
                den = (
                    RAD_SCALE**6
                    * factorial(p)
                    * factorial(q)
                    * factorial(m)
                    * factorial(m + l)
                )
                lo, hi = interval_product(a, b)
                sg = auxiliary ** (degree if kind == "radial" else 2 * m + l)
                for k, v in enumerate(powers[degree][: n - j0 - m]):
                    mult = sg * v / den
                    out[j0 + m + k][0] += mult * (lo if mult >= 0 else hi)
                    out[j0 + m + k][1] += mult * (hi if mult >= 0 else lo)
    return out


def pure_polys(p):
    assert p and sum(map(abs, p)) <= 1
    return [F(1)], [F(1)], p, shift(product(p, p))


@lru_cache(maxsize=16)
def series_weights(n):
    global COUNT
    COUNT = n
    return h_coeffs()


def pure_prefix(p, n):
    global COUNT
    COUNT = n
    return coefficients(pure_polys(p), series_weights(n))


def uniform_game_caps(games):
    grid = 10**36

    def box(lo, hi):
        return F(lo.numerator * grid // lo.denominator, grid), F(
            ceildiv(hi.numerator * grid, hi.denominator), grid
        )

    def mul(a, b):
        return box(*interval_product(a, b))

    def diff(a, b):
        return box(a[0] - b[1], a[1] - b[0])

    def div(a, b):
        assert b[0] * b[1] > 0
        return mul(a, (1 / b[1], 1 / b[0]))

    limits = {}
    for key, rows in games.items():
        n = int(key)
        assert len(rows) == n
        cols = []
        for sign, (kind, data) in rows:
            assert sign in (-1, 1)
            if kind in ("radial", "bent"):
                col = radial_prefix(kind, data, n)
            elif kind == "pure":
                ball = pure_prefix(list(map(F, data)), n)
                col = [
                    (F(x - ball.e, SCALE), F(x + ball.e, SCALE))
                    for x in (ball.a + [0] * n)[:n]
                ]
            else:
                raise ValueError(kind)
            cols.append(col if sign == 1 else [(-h, -l) for l, h in col])
        one = (F(1), F(1))
        zero = (F(0), F(0))
        M = [[one] * (n + 1)] + [[col[j] for col in cols] + [zero] for j in range(1, n)]
        for i in range(n):
            k = max(range(i, n), key=lambda j: min(abs(v) for v in M[j][i]))
            M[i], M[k] = M[k], M[i]
            pivot = M[i][i]
            M[i] = [div(x, pivot) for x in M[i]]
            for j in range(n):
                if j != i:
                    f = M[j][i]
                    M[j] = [diff(a, mul(f, b)) for a, b in zip(M[j], M[i])]
        weights = [row[-1] for row in M]
        assert min(l for l, h in weights) > 0
        gain = sum(mul(w, c[0])[0] for w, c in zip(weights, cols))
        limits[n] = 1 / gain
        print("Exact ceiling for", n, "terms", float(limits[n]), flush=True)
    return limits


Q = 1 << 50


def radial_input(N, den):
    prec = 5 * N + 240
    H = 1 << (prec + 180)
    n = 1
    while 36**n * (1 << (prec + 185)) >= math.factorial(n):
        n += 1
    assert n < 4000 and n**2 * 3**36 < 1 << 170
    out = []
    for i in range(6 * den + 1):
        sq = i * i
        den2 = den * den
        t = H
        ex = er = 0
        for k in range(n):
            sg = 1 - 2 * (k % 2)
            ex += sg * t
            er += sg * (t // (2 * k + 1))
            t = t * sq // ((k + 1) * den2)
        out.append(f"{ex >> 180} {(i * er // den) >> 180}\n")
    return prec, "".join(out)


def mesh_data(na, N):
    from math import factorial

    H = 1 << 100
    lo, hi = atan_bound(5)
    a, b = atan_bound(239)
    pl = F(16 * lo - 4 * b, SCALE)
    ph = F(16 * hi - 4 * a, SCALE)
    assert (ph - pl) * H < 1
    pi = int(pl * H)
    assert 2**70 * factorial(100) > 2**160 and F(2) ** 100 / factorial(100) < F(1, H)
    roots = []
    for k in range(2 * na):
        quad, k0 = divmod(k, na // 2)
        x = pi * k0 // na
        v = H
        si = co = 0
        for i in range(100):
            if i % 4 == 0:
                co += v
            if i % 4 == 1:
                si += v
            if i % 4 == 2:
                co -= v
            if i % 4 == 3:
                si -= v
            v = v * x // (H * (i + 1))
        roots.append([(co, si), (-si, co), (-co, -si), (si, -co)][quad])
    assert 4000 * na * Q < H
    return (
        "".join(f"{c * Q // H} {s * Q // H}\n" for c, s in roots)
        + " ".join(
            str(Q if m == 0 else roots[m][1] * na * Q // (pi * m)) for m in range(N + 1)
        )
        + "\n"
    )


def convert(T, row):
    a, b = map(F, row[:2])
    sg, sh = row[2:]
    assert 0 <= a <= 1 and 0 <= b < 1 and sg in (-1, 1) and sh in (-1, 1)
    D = math.lcm(a.denominator, b.denominator)
    A1 = int(a * D)
    B1 = int(b * D)
    A0 = D - A1
    B0 = D - B1
    N = len(T)
    grid = 10**36
    out = [0] * N
    total = 0
    for j, spec in enumerate(T):
        deg = 2 * j + 1
        assert len(spec) == deg + 1 and min(spec) >= 0
        total += sum(spec)
        L = min(deg + 1, N - j)
        v = [math.comb(deg, k) * B0 ** (deg - k) * B1**k for k in range(L)]
        sum0 = [0] * L
        for d, en in enumerate(spec):
            w = en * sg**d * sh ** (deg - d)
            for k, val in enumerate(v):
                sum0[k] += w * val
            if d < deg:
                prev = adj = 0
                for k, old in enumerate(v):
                    v[k] = (A0 * old + A1 * prev - B1 * adj) // B0
                    adj = v[k]
                    prev = old
        denom = D**deg * Q**2
        for k, val in enumerate(sum0):
            out[j + k] += ((-1) ** k * val * grid) // denom
    # Finite Gram masses must fit the independently known L2 normalization.
    assert total < (Q**2 * 100001) // 100000
    return [F(v, grid) for v in out], F(N * N, grid)


def hardy_mass(par, rt, mesh=160):
    """Outward upper bound on the squared Hardy norm on |s|=rt^2."""
    assert rt > 1 and mesh > 0
    data = []
    for p in map(F, par[:2]):
        A = (1 - p) * rt
        B = p * rt**3
        assert A >= 0 and B > 0
        data.append((A, B))
    U = 10**14
    mass = 0
    for i in range(mesh):
        x = F(i, mesh)
        y = F(i + 1, mesh)
        lo = ((1 - y * y) / (1 + y * y)) ** 2
        hi = ((1 - x * x) / (1 + x * x)) ** 2
        bound = F(1)
        for A, B in data:
            u = A + 3 * B
            maximum = max(lo * (u - 4 * B * lo) ** 2, hi * (u - 4 * B * hi) ** 2)
            crit = u / (12 * B)
            if lo <= crit <= hi:
                maximum = max(maximum, crit * (u - 4 * B * crit) ** 2)
            assert maximum < 1
            den = (1 - maximum) ** 2
            c = 1 - (A + B) ** 2
            d = 4 * A * B
            num = max((c + d * lo) ** 2, (c + d * hi) ** 2) + 4 * (1 - lo) * max(
                (A + B - 4 * B * lo) ** 2, (A + B - 4 * B * hi) ** 2
            )
            bound *= num / den
        node = bound / (1 + x * x)
        mass += ceildiv(node.numerator * U, node.denominator)
    # Symmetry reduces the angular integral to the first quadrant.
    # theta=2 arctan x, pi>3, and K(t)/t contributes rt^-2.
    return F(4 * mass, 3 * mesh * U) / rt**2


def hardy_tail(par, rt, n):
    x = hardy_mass(par, rt) * rt ** (-4 * n) / (1 - rt**-4)
    unit = 10**20
    return F(isqrt(unit**2 * x.numerator // x.denominator) + 1, unit)


def python_radial(path, N, den, prec, base):
    """Integer fallback for machines without GMP. The binary table is identical."""
    import array, struct

    H = 1 << prec
    nr = 6 * den
    rows = [min(N, N + 1 - m) for m in range(N + 1)]
    inv = [0] + [isqrt(H * H // i) for i in range(1, N + 2)]
    invpair = [0, 0] + [isqrt(H * H // (m * (m - 1))) for m in range(2, N + 1)]
    norm = []
    bits = []
    for m, K in enumerate(rows):
        bn = [math.comb(m + j, j) for j in range(K)]
        be = [90 + (v.bit_length() + 1) // 2 for v in bn]
        norm.append([isqrt((1 << (2 * e)) // v) for e, v in zip(be, bn)])
        bits.append([prec + e - 50 for e in be])
    tab = [array.array("q", [0]) * (K * nr) for K in rows]
    old = [[0] * K for K in rows]
    trunc = lambda x, y: x // y if x >= 0 else -((-x) // y)
    for i, line in enumerate(base.splitlines()):
        ex, er = map(int, line.split())
        v0 = [ex]
        J = [ex]
        for m in range(1, N + 1):
            v0.append(trunc((v0[-1] * i * inv[m]) >> prec, den))
            J.append(
                trunc(ex * i, den) - er
                if m == 1
                else ((J[m - 2] * m * invpair[m]) >> (prec + 1)) + v0[m]
            )
        for m, K in enumerate(rows):
            prev = 0
            v = v0[m]
            tail0 = J[m]
            for j in range(K):
                t = (tail0 * norm[m][j]) >> bits[m][j]
                if i:
                    tab[m][j * nr + i - 1] = old[m][j] - t
                old[m][j] = t
                tail0 = trunc(
                    2 * i * i * v - (2 * j + m) * den * den * tail0,
                    2 * (j + 1) * den * den,
                )
                prev, v = (
                    v,
                    trunc(
                        (i * i - (2 * j + m + 1) * den * den) * v
                        - (j + m) * den * den * prev,
                        (j + 1) * den * den,
                    ),
                )
    with path.open("wb") as out:
        out.write(struct.pack("=ii", N, den))
        for a in tab:
            a.tofile(out)


def angular_amplitude_error(n, nr):
    Q = 1 << 50
    radial = F(8 * nr, Q)
    local = (1 + radial) ** 2 * F(256, Q) + 2 * radial + radial**2 + (2 + radial) / Q
    count = n * (n + 1) * (n + 2) // 3
    # Change the cell values to exact unit phases and restore the radial tails.
    # exp(-36)<1/4e15, and the dyadic inward error is <=16/Q.
    assert sum(F(36) ** i / math.factorial(i) for i in range(90)) > 4 * 10**15
    assert (F(1, 40000000) - F(16, Q)) ** 2 > F(2, 4 * 10**15)
    delta = (isqrt(count) + 1) * local + F(1, 40000000)
    return (2 + delta) * delta


def pure_certificate(p, n):
    b = pure_prefix(p, n)
    pol = pure_polys(p)
    c = tail(pol, n) if len(p) <= 12 else None
    if c is None or c > F(1, 10**7):
        a = pure_prefix(list(map(abs, p)), n)
        g = 1 - F(sum(a.a) - a.e, SCALE)
        assert g >= 0
        c = g if c is None else min(c, g)
    return [F(v, SCALE) for v in b.a], F(b.e, SCALE) + c


def exact_preprocessing_check(par):
    # Independent four-dimensional Gram construction, using rational
    # unit vectors and their complex charge-one tensor cubes.
    a, b = map(F, par[:2])
    sg, sh = par[2:]
    assert 0 <= a <= 1 and 0 <= b < 1 and sg in (-1, 1) and sh in (-1, 1)
    pairs = [circle(F(1, 4)), circle(F(-2, 3)), circle(F(3, 5))]
    for u, v in zip(pairs, pairs[1:] + pairs[:1]):
        t = sum(x * y for x, y in zip(u, v))
        U = [i * j * k for i in u for j in u for k in u]
        V = [i * j * k for i in v for j in v for k in v]
        for p, sign in ((a, sg), (b, sh)):
            assert sum(x * x for x in U) == sum(x * x for x in V) == 1
            q = sign * ((1 - p) * t - p * sum(x * y for x, y in zip(U, V)))
            assert q == sign * t * (1 - p - p * t * t) and abs(q) < 1


def audit_radial_cells(path, den, order, base, prec):
    """Check selected table entries by the ordinary Laguerre polynomial sum."""
    import struct

    H = 1 << prec
    nr = 6 * den
    endpoints = [tuple(map(int, l.split())) for l in base.splitlines()]
    cases = [
        (0, 0, 0),
        (1, 1, den // 2),
        (4, 3, den),
        (11, 5, 2 * den),
        (21, 7, 3 * den),
        (order // 3, 13, den + 1),
        (order // 2, 29, 2 * den + 1),
        (order // 2, order // 3, 5 * den - 1),
    ]
    with path.open("rb") as src:
        assert struct.unpack("=ii", src.read(8)) == (order, den)
        for n, m, bin0 in cases:
            if n >= min(order, order + 1 - m):
                continue
            i = bin0
            u, w = endpoints[i]
            v, t = endpoints[i + 1]
            j0 = (u - v - 8, u - v + 8)
            j1 = (
                (i * u - (i + 1) * v) // den + t - w - 64,
                ceildiv(i * u - (i + 1) * v, den) + t - w + 64,
            )
            moments = [j0, j1]
            for k in range(2, 2 * n + m + 1):
                low, high = moments[k - 2]
                q = den**k
                ar = i**k
                br = (i + 1) ** k
                moments.append(
                    (
                        (ar * (u - 4) - br * (v + 4)) // q + k * low // 2,
                        ceildiv(ar * (u + 4) - br * (v - 4), q) + ceildiv(k * high, 2),
                    )
                )
            lo = hi = 0
            fac = math.factorial(n)
            for k in range(n + 1):
                a = (
                    (-1) ** (n + k)
                    * (fac // math.factorial(k))
                    * math.comb(n + m, n - k)
                )
                h, l = moments[m + 2 * k]
                lo += a * (h if a >= 0 else l)
                hi += a * (l if a >= 0 else h)
            unit = 1 << 90
            d = isqrt(unit**2 * fac * math.factorial(n + m))
            low, high = interval_product(
                (F(lo, H), F(hi, H)), (F(unit, d + 1), F(unit, d))
            )
            offset = 8 + 8 * (
                sum(min(order, order + 1 - j) for j in range(m)) * nr + n * nr + i
            )
            src.seek(offset)
            center = F(struct.unpack("=q", src.read(8))[0], 1 << 50)
            assert high - low < F(1, 1 << 51) and center - F(
                8, 1 << 50
            ) <= low <= high <= center + F(8, 1 << 50)
    print(
        "Independent incomplete-gamma and Laguerre cell checks", len(cases), flush=True
    )


def upper_proof(witness, den, na, bq):
    import os, subprocess, tempfile, pathlib, shutil, sys

    folder = pathlib.Path(__file__).resolve().parent
    total = sum(w for w, k, r in witness)
    assert total and all(type(w) is int and w > 0 for w, k, r in witness)
    order = max(r[2] for w, k, r in witness if k == "phase")
    centers = [F(0)] * max(order, PURE_ORDER)
    error = F(0)
    checks = []
    with tempfile.TemporaryDirectory(prefix=".round3-upper-", dir=folder) as temp:
        tmp = pathlib.Path(temp)
        env = dict(os.environ, TMPDIR=temp, CLANG_MODULE_CACHE_PATH=temp)
        src = tmp / "hermite.cpp"
        binary = tmp / "hermite"
        radial = tmp / "radial.bin"
        src.write_text(POLAR_SOURCE)
        flags = []
        gmp = False
        if shutil.which("pkg-config"):
            pc = subprocess.run(
                ["pkg-config", "--cflags", "--libs", "gmpxx"],
                capture_output=True,
                text=True,
            )
            if pc.returncode == 0:
                import shlex

                flags = ["-DUSE_GMP"] + shlex.split(pc.stdout)
                gmp = True
                if sys.platform == "darwin":
                    flags.append("-Wno-deprecated-literal-operator")
        subprocess.run(
            ["c++", "-std=c++17", "-O3", "-pthread", str(src), "-o", str(binary)]
            + flags,
            env=env,
            check=True,
        )
        prec, base = radial_input(order, den)
        if gmp:
            subprocess.run(
                [binary, "radial", radial, str(order), str(den), str(prec)],
                input=base,
                text=True,
                env=env,
                check=True,
            )
        else:
            python_radial(radial, order, den, prec, base)
        audit_radial_cells(radial, den, order, base, prec)
        print("Enclosed radial Hermite tables through", order, "terms", flush=True)
        # Independent normalization check against the classical single-Gaussian phase.
        qn = 6
        cal = mesh_data(na, qn) + " ".join(["0"] * (6 * den)) + "\n"
        alt = subprocess.run(
            [binary, "project", radial, str(qn), str(den), str(na), str(bq), "2"],
            input=cal,
            text=True,
            stdout=subprocess.PIPE,
            env=env,
            check=True,
        )
        a0, a1 = map(int, alt.stdout.splitlines()[0].split())
        pi4 = h_coeffs()[0]
        p0 = F(pi4[0], SCALE)
        expected = p0 * (1 - (4 * p0) ** 2 / (3 * na * na))
        assert F(a0, 1 << 100) < F(1, 10**18) and abs(F(a1, 1 << 100) - expected) < F(
            1, 10**10
        )
        for w, k, r in witness:
            if k == "phase":
                par, shifts, n, rt = r
                assert len(shifts) == 6 * den and all(
                    type(x) is int and abs(x) < 2**28 for x in shifts
                )
                assert type(n) is int and 1 <= n <= order
                exact_preprocessing_check(par)
                rt = F(rt)
                assert rt > 1
                loss = hardy_tail(par, rt, n)
                inp = mesh_data(na, n) + " ".join(map(str, shifts)) + "\n"
                proc = subprocess.run(
                    [
                        binary,
                        "project",
                        radial,
                        str(n),
                        str(den),
                        str(na),
                        str(bq),
                        "8",
                    ],
                    input=inp,
                    text=True,
                    stdout=subprocess.PIPE,
                    env=env,
                    check=True,
                )
                T = [list(map(int, l.split())) for l in proc.stdout.splitlines()]
                assert len(T) == n and all(
                    len(v) == 2 * j + 2 and min(v) >= 0 for j, v in enumerate(T)
                )
                assert sum(map(sum, T)) * 100000 < (1 << 100) * 100001
                if gmp:
                    a, b = map(F, par[:2])
                    D = lcm(a.denominator, b.denominator)
                    cmd = [
                        str(binary),
                        "compose",
                        "unused",
                        str(n),
                        str(D),
                        str(int(D * a)),
                        str(int(D * b)),
                        str(par[2]),
                        str(par[3]),
                    ]
                    cp = subprocess.run(
                        cmd,
                        input=proc.stdout,
                        text=True,
                        stdout=subprocess.PIPE,
                        env=env,
                        check=True,
                    )
                    v = [F(int(x), 10**36) for x in cp.stdout.split()]
                    assert len(v) == n
                else:
                    v, _ = convert(T, par)
                h = 7
                # Check low coefficients using a second algorithm that
                # directly multiplies the binomials in the rational ring.
                linear = [F(0)] * h
                x = [1 - F(par[0]), -F(par[0])]
                y = [1 - F(par[1]), -F(par[1])]
                for j, line in enumerate(T[:h]):
                    for d, e in enumerate(line):
                        pw = [F(1)]
                        for _ in range(d):
                            pw = product(pw, x)[: h - j]
                        for _ in range(2 * j + 1 - d):
                            pw = product(pw, y)[: h - j]
                        scale0 = (
                            F(e, 1 << 100) * par[2] ** d * par[3] ** (2 * j + 1 - d)
                        )
                        for i, c in enumerate(pw):
                            linear[j + i] += c * scale0
                assert all(0 <= b - a <= F(h, 10**36) for a, b in zip(v[:h], linear))
                err = loss + angular_amplitude_error(n, den * 6) + F(n * n, 10**36)
                print(
                    "Unit phase row",
                    n,
                    "analytic tail <",
                    float(loss),
                    "linear",
                    float(v[0]),
                    flush=True,
                )
            elif k == "pure":
                p = list(map(F, r))
                v, err = pure_certificate(p, PURE_ORDER)
            else:
                raise ValueError(k)
            pr = F(w, total)
            for i, c in enumerate(v):
                centers[i] += pr * c
            error += pr * err
            checks.append((k, r, [float(c) for c in v[:26]]))
    nonlinear = sum(map(abs, centers[1:]))
    gain = centers[0] - nonlinear - error
    print(
        "Certified upper computation",
        float(1 / gain),
        "linear",
        float(centers[0]),
        "absolute nonlinear prefix",
        float(nonlinear),
        "total error",
        float(error),
        flush=True,
    )
    return 1 / gain, checks


def conjectured_value():
    from math import comb

    a, b = atan_bound(5)
    c, d = atan_bound(239)
    pl, ph = F(16 * a - 4 * d, SCALE), F(16 * b - 4 * c, SCALE)
    T = isqrt(2 * SCALE * SCALE)
    w = lambda j: F(comb(2 * j, j), 4**j)
    part = sum(w(j) * w(j + 1) / 2**j for j in range(70))
    lo = pl * part * SCALE / (2 * (T + 1))
    hi = ph * (part + F(2, 2**70)) * SCALE / (2 * T)
    return 1 / hi, 1 / lo


POLAR_SOURCE = r"""
#ifdef USE_GMP
#include <gmpxx.h>
#endif
#include <algorithm>
#include <atomic>
#include <cmath>
#include <complex>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>
using I=int64_t;using W=__int128_t;using U=__uint128_t;
#ifdef USE_GMP
using Z=mpz_class;
#endif
const I Q=I(1)<<50;
struct C{I x,y;};
void need(bool x,const char* msg){if(!x)throw std::runtime_error(msg);}
#ifdef USE_GMP
Z power2(int n){Z v=1;mpz_mul_2exp(v.get_mpz_t(),v.get_mpz_t(),n);return v;}
Z down(const Z& v,int bits){Z x;mpz_fdiv_q_2exp(x.get_mpz_t(),v.get_mpz_t(),bits);return x;}
Z root(const Z& v){Z x;mpz_sqrt(x.get_mpz_t(),v.get_mpz_t());return x;}
#endif
std::string integer(W v){if(v<0)return "-"+integer(-v);std::string s;do{s.push_back('0'+int(v%10));v/=10;}while(v);std::reverse(s.begin(),s.end());return s;}
using Mat=std::vector<std::vector<I>>;
Mat load_radial(const std::string& path,int N,int den){
 std::ifstream in(path,std::ios::binary);need(in.good(),"radial file");
 int stored,grid;in.read((char*)&stored,sizeof(stored));in.read((char*)&grid,sizeof(grid));need(stored>=N&&stored<=1000&&grid==den,"radial file dimensions");
 Mat a(N+1);for(int m=0;m<=N;++m){int K=std::min(N,N+1-m),block=std::min(stored,stored+1-m);a[m].resize(K*6*den);in.read((char*)a[m].data(),a[m].size()*sizeof(I));need(in.good(),"incomplete radial file");in.seekg(I(block-K)*6*den*sizeof(I),std::ios::cur);}return a;
}
#ifdef USE_GMP
void radial(int N,int den,int prec,const std::string& path){
 need(N>0&&N<=1000&&den>=16&&den<=512&&prec>=5*N+215,"radial dimensions");
 int nr=den*6;Z H=power2(prec),HH=H*H;std::vector<Z> inv(N+3),invpair(N+3);
 for(int m=1;m<=N+2;++m){inv[m]=root(HH/m);if(m>1)invpair[m]=root(HH/(m*(m-1)));}
 Mat a(N+1);std::vector<std::vector<Z>> norm(N+1);std::vector<std::vector<int>> bits(N+1);
 for(int m=0;m<=N;++m){
  int K=std::min(N,N+1-m);a[m].resize(K*(nr+1));norm[m].resize(K);bits[m].resize(K);
  Z bin=1;for(int j=0;j<K;++j){int e=90+(mpz_sizeinbase(bin.get_mpz_t(),2)+1)/2;
   norm[m][j]=root(power2(2*e)/bin);bits[m][j]=prec+e-50;bin=bin*(m+j+1)/(j+1);}
 }
 std::vector<Z> gauss(nr+1),integral(nr+1);
 for(int i=0;i<=nr;++i){std::cin>>gauss[i]>>integral[i];need(std::cin.good(),"base Gaussian integrals");}
 std::atomic<int> next_radius(0);std::vector<std::thread> pool;
 for(int worker=0;worker<8;++worker)pool.emplace_back([&](){while(true){
  int i=next_radius.fetch_add(1);if(i>nr)break;
  Z ex=gauss[i],er=integral[i];
  std::vector<Z> v0(N+1),j0(N+1);v0[0]=ex;j0[0]=ex;
  for(int m=1;m<=N;++m){
   v0[m]=down(v0[m-1]*i*inv[m],prec)/den;
   if(m==1)j0[m]=ex*i/den-er;
   else j0[m]=down(j0[m-2]*m*invpair[m],prec+1)+v0[m];
  }
  int den2=den*den;
  for(int m=0;m<=N;++m){
   int K=std::min(N,N+1-m);Z pr=0,v=v0[m],jv=j0[m],next,jnext,scaled;
   for(int j=0;j<K;++j){
    scaled=down(jv*norm[m][j],bits[m][j]);need(mpz_fits_slong_p(scaled.get_mpz_t()),"radial conversion");
    I c=scaled.get_si();need(std::abs(c)<3*Q,"radial endpoint bound");
    a[m][j*(nr+1)+i]=c;
    if(j+1<K){jnext=(2*i*i*v-(2*j+m)*den2*jv)/(2*(j+1)*den2);
     next=((i*i-(2*j+m+1)*den2)*v-((j+m)*den2)*pr)/((j+1)*den2);
     pr.swap(v);v.swap(next);jv.swap(jnext);}
   }
  }
 }
 });for(auto& worker:pool)worker.join();
 std::ofstream out(path,std::ios::binary);out.write((char*)&N,sizeof(N));out.write((char*)&den,sizeof(den));for(int m=0;m<=N;++m){
  for(size_t j=0;j<a[m].size();j+=(nr+1)){
   W sum=0;for(int i=0;i<nr;++i){a[m][j+i]-=a[m][j+i+1];sum+=std::abs(a[m][j+i]);}
   need(sum<=Q+8*nr,"radial Cauchy bound");out.write((char*)(a[m].data()+j),nr*sizeof(I));}
  }need(out.good(),"radial output");
}
#endif
C mul(C a,C b){return {I((W(a.x)*b.x-W(a.y)*b.y)/Q),I((W(a.x)*b.y+W(a.y)*b.x)/Q)};}
I root128(U v){
 if(!v)return 0;
 // The seed only selects a starting point. The integer postcondition
 // completely determines the returned square root.
 I a=I(std::sqrt((long double)v));while(U(a)*a>v)--a;while(U(a+1)*(a+1)<=v)++a;
 need(U(a)*a<=v&&U(a+1)*(a+1)>v,"integer square root");return a;
}
Mat angular(int N,int na,int bq){
 std::vector<C> roots(2*na);for(auto& x:roots)std::cin>>x.x>>x.y;
 std::vector<I> sinc(N+1);for(auto& x:sinc)std::cin>>x;
 need(std::cin.good()&&na>=2*N+2&&na<=8192&&(na&(na-1))==0&&bq<=4096,"angular dimensions");
 Mat res(2*N+1,std::vector<I>(bq+1));std::vector<C> z(na);std::vector<int> perm(na);
 for(int i=1;i<na;++i)perm[i]=(perm[i/2]>>1)|((i&1)?na/2:0);
 for(int j=0;j<=bq;++j){
  for(int k=0;k<na/2;++k){C e=roots[2*k+1];I x=j*Q+(bq-j)*e.x,y=(bq-j)*e.y;U sq=U(W(x)*x+W(y)*y);I v=root128(sq);if(U(v)*v<sq)++v;
   C p=v?C{I(W(x)*Q/v),I(W(y)*Q/v)}:C{Q,0};
   need(W(p.x)*p.x+W(p.y)*p.y<=W(Q)*Q && W(p.x)*p.x+W(p.y)*p.y>=W(Q-16)*(Q-16),"unit phase enclosure");
   z[perm[k]]=p;z[perm[na-1-k]]={p.x,-p.y};
  }
  for(int len=2;len<=na;len*=2)for(int start=0;start<na;start+=len)for(int k=0;k<len/2;++k){
   C u=z[start+k],e=roots[2*na/len*k];e.y=-e.y;C v=mul(z[start+k+len/2],e);
   z[start+k]={(u.x+v.x)/2,(u.y+v.y)/2};z[start+k+len/2]={(u.x-v.x)/2,(u.y-v.y)/2};
  }
  for(int m=1-N;m<=N;++m){int k=(m+2*na)%(2*na);C e=roots[k];e.y=-e.y;
   C v=mul(z[(m+na)%na],e);need(std::abs(v.y)<256,"angular symmetry");
   res[m+N][j]=I(W(v.x)*sinc[std::abs(m)]/Q);need(std::abs(res[m+N][j])<=Q+256,"angular bound");
  }
 }
 return res;
}
I dot(const I* a,const I* b,int len){W sum=0;for(int j=0;j<len;++j)sum+=W(a[j])*b[j];return I(sum/Q);}
void project(int N,int den,int na,int bq,int workers,const std::string& path){
 need(N>0&&N<=1000&&den>=16&&den<=512&&workers>=1&&workers<=32,"project dimensions");auto B=load_radial(path,N,den);auto H=angular(N,na,bq);int nr=6*den;
 std::vector<int> d(nr);for(auto& v:d){std::cin>>v;need(std::abs(v)<(1<<28),"shift");}need(std::cin.good(),"shifts");
 std::vector<int> idx(nr*nr);
 for(int j=0;j<nr;++j)for(int i=0;i<nr;++i){I D=I(std::abs(d[j]))*2*den,S=(2*i+1)*32768LL;idx[j*nr+i]=(2*bq*D+D+S)/(2*(D+S));need(idx[j*nr+i]>=0&&idx[j*nr+i]<=bq,"phase ratio");}
 std::atomic<int> next(1-N);std::vector<std::vector<W>> sums(workers,std::vector<W>(N*2*N));std::vector<std::thread> pool;
 for(int h=0;h<workers;++h)pool.emplace_back([&,h](){
   std::vector<I> field(nr*nr),mid(N*nr);
   while(true){int m=next.fetch_add(1);if(m>N)break;int z=std::abs(m),w=std::abs(1-m),j0=(z+w-1)/2,K=N-j0;
    for(int j=0;j<nr;++j){int sign=(m%2==0&&d[j]<0)?-1:1;
      for(int i=0;i<nr;++i)field[j*nr+i]=sign*H[m+N][idx[j*nr+i]];}
    for(int u=0;u<K;++u){
     for(int j=0;j<nr;++j)mid[u*nr+j]=dot(B[z].data()+u*nr,field.data()+j*nr,nr);
     for(int v=0;v<K-u;++v){I a=dot(mid.data()+u*nr,B[w].data()+v*nr,nr);need(std::abs(a)<=2*Q,"amplitude");sums[h][(u+v+j0)*2*N+2*u+z]+=W(a)*a;}
    }
   }
 });
 for(auto& th:pool)th.join();
 for(int j=0;j<N;++j){for(int d0=0;d0<=2*j+1;++d0){W a=0;for(auto& v:sums)a+=v[j*2*N+d0];need(a>=0&&a<4*W(Q)*Q,"energy");std::cout<<integer(a)<<' ';}std::cout<<'\n';}
}
#ifdef USE_GMP
void compose(int N,int D,int A1,int B1,int signA,int signB){
 need(N>=1&&N<=1000&&D>=1&&D<=100000&&A1>=0&&A1<=D&&B1>=0&&B1<D
      &&std::abs(signA)==1&&std::abs(signB)==1,"composition parameters");
 int A0=D-A1,B0=D-B1;Z grid;mpz_ui_pow_ui(grid.get_mpz_t(),10,36);std::vector<Z> out(N);Z total=0;
 for(int j=0;j<N;++j){int degree=2*j+1,L=std::min(degree+1,N-j);std::vector<Z> v(L),acc(L);
  mpz_ui_pow_ui(v[0].get_mpz_t(),B0,degree);
  for(int k=1;k<L;++k){v[k]=v[k-1]*(degree-k+1)*B1;mpz_divexact_ui(v[k].get_mpz_t(),v[k].get_mpz_t(),(unsigned long)k*B0);}
  for(int d=0;d<=degree;++d){Z en;std::cin>>en;need(std::cin.good()&&en>=0,"Gram input");total+=en;
   if((signA<0&&d%2) != (signB<0&&(degree-d)%2))en=-en;
   for(int k=0;k<L;++k)mpz_addmul(acc[k].get_mpz_t(),v[k].get_mpz_t(),en.get_mpz_t());
   if(d<degree){Z old=0,adj=0,tmp;
    for(int k=0;k<L;++k){tmp=A0*v[k]+A1*old-B1*adj;old.swap(v[k]);mpz_divexact_ui(v[k].get_mpz_t(),tmp.get_mpz_t(),B0);adj=v[k];}
   }
  }
  Z denom;mpz_ui_pow_ui(denom.get_mpz_t(),D,degree);denom*=power2(100);
  for(int k=0;k<L;++k){Z v0=acc[k]*grid;if(k%2)v0=-v0;mpz_fdiv_q(v0.get_mpz_t(),v0.get_mpz_t(),denom.get_mpz_t());out[j+k]+=v0;}
 }
 need(total*100000<power2(100)*100001,"total Gram mass");for(auto& x:out)std::cout<<x<<'\n';
}
#endif
int main(int argc,char** argv){
 try{need(argc>=6,"arguments");std::string mode=argv[1],path=argv[2];int n=std::stoi(argv[3]),d=std::stoi(argv[4]);

#ifdef USE_GMP
 if(mode=="compose"){need(argc==9,"composition arguments");compose(n,d,std::stoi(argv[5]),std::stoi(argv[6]),std::stoi(argv[7]),std::stoi(argv[8]));}
 else if(mode=="radial")radial(n,d,std::stoi(argv[5]),path);
 else
#endif
 {need(mode=="project"&&argc==8,"mode");project(n,d,std::stoi(argv[5]),std::stoi(argv[6]),std::stoi(argv[7]),path);}return 0;
 }catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}
}

"""
PRICE_DATA = (
    b"c-q{(%Wf=7a;5z)XPlwq_e;(D1$tW0pc|@LK@y;v{Al#M|Ld~|57Iq@jAU_h3+SqDNt<L|%);E<F3Xnv_5b|wx4-}WkH7rk{>2C1"
    b"QftBg@%ZC^|Lq_D%YNv_fAqtD``h1-pO&nD{*OQY^4GueCq2fLY6|+9{*_v9wYj$c%XL>`_xX>1ef;(5w|b55xrccCtxK+WAIIOG"
    b"ubqFpztXu{eDZ(%>%Tt!_@Bo&sVS$d@8b4XlvwokrH=PI|9yOR^u6U|@9<y$_}hO<vVU<1|L_0!<1Zl>{U87FZ-4u*{k`?$7=0<B"
    b"<``qkwRyckEP6kQ<a+%xyU+gf$K$Vm^}+dCV|039e7L9o_E<^{5AUkJ*7O@6g4cI%`o<ybzpB$8Y{AtYoBnsIInTdJv6q<j`yTrK"
    b"qtK_nkTC60>ilJLZn34@yRT{erqbvCJF@&M*5Uv3X5ytJU!04Wn#(#2Nn-X~Yf2oBs^{$8?SJ-%T|;ig=h9rhP*4pn<*bkCUOJKC"
    b"rji#uIoWdP`snKYE=Q<N)~%mQJHCY;-;1-!67`PBhn)2L>|1uba<&+2_4;2Sl%Yo-gT9#FM1Q+$J?0ckMa;)m-)q%(9kuvqI*;>{"
    b"%Bj>;oOh+ROB?xI1sgg@Iz%B?(?QGeN(a(HD6Y3t2l`n_y+8ErYkL1p(LgG_$gs*w8juI+t%RS^z+qV#!)p34eLEjJR<CE2<l178"
    b"rOCRyOR}qwUok74faLTNy<fl3srN1B9A#H2*T>dNuInF^5?zf+XXr4W;2I_#bCF&7s4w^aL~op7S&F3WDL?e(bx8K#NWG7m>(Hpj"
    b"BLum~QrdW_KF+&V^^p%>!~3_*QBP7vTYXxNupW8{U7wljl~vtnU^`SG^VY-RpL#g;LI*_;RToNor-LjNq^Q^EyT$VU6}t|4ZM~;Q"
    b"(4!khbEN|>$5C4TDIJ(y#nWTy_Q^VE2|pq2_uh1DoNM}j*mr!{W96QT-XL_J>Xm7QE_*FHvyx6nsmN;mqE}g#FHzs2v|S@|pn6z*"
    b"A)VKz?=(ND6!auw)06Ca1k&-L)fjZ#<cJSLlh@aKq$F(}9(+ToUWZz@xQtRC{O*l|bZ+-Z@AIk5PR}NH*+ai{ST`Ej4i)GCv=sEU"
    b"Qq106si34N1C8%gARp&>*1jqNnO<NzkROT}kJeN7pXeYvS*CM8rGvv|1!68;fVxZ+uXP=H@8wi-(07&RYBF+J`JeLapF1rxt14Gp"
    b"bq)04dl!xAK37N>T5fpg?tJr$St-2AMcy*!)Q4FW-Ol<_UFwl6uFZC(^P{7v3$k=Vf^wXqO-{k{iNlIydcE+tvi#-gK6-Tpt91`u"
    b"Fz>%eva3NqEc0=-uvvcH#oDjz>P7|Ip@Y=rd-;H(XMCvxZok;WI~@dl8J#t`8HEaMGOS$*sRmg`F2x1+nG&iCO&9PFDPb5EE(;l4"
    b"kSo-8YQE_rltt-&(akM?7hC-^z2vVNk5|@`*AR1jQQ}0xI4(M!-5@hqE&_?DANr#B@Hh=2hbAwh1VdWYL-TcUSvoojClw}^^3cot"
    b"(5emt*GM@|_eO3I6#U2skGnz{mcn7IRaToOQ&9fY%)bm5`1T7uR|(R_jkB26jS{v)3(~Ex(X^m|wp?jJUQfB$do47*R%cP6rVOdf"
    b"wuKgSYJ$#e!?^vYT2SDl!1af;aNLI$XZg}wtAWFmqoN#nMmgdhJ+Yt;m;(6QILoYy@Vv{v%g(F2v@SVqUA099tE(XBhVx4<;^k?("
    b"9F*eMn){(wWxGDgH!EV$(e1s@)>RaNC^mC)w}dGOa|HJab`(t?;mW39&0=G{T|BKz356cF{C-05??Y){Dn5dzJd2?yG3&$hOkBAz"
    b"uRASlyBhR7<wDwi-S~W|26-blJo}-BM1VuwO;9n%XQl>)N6G%>hnak!hN3wCa5_Jr2D7hv#9Q(QooG(~JCkf;szH{f@1+0J$wpr_"
    b"Fe!yICl!>-doe3iaIq<!$$^8Vvl!<~LDrLrOJf}Iid<Z23V)R~%Dxn@m*rxtPSJ1=Bs5a2BE&vCzKahXmOKJ5WuA)Slp*Qv8j6+2"
    b")&UJlSsrcjq+5~~$4~fiIh~3nZ;pDxvAZk#x>3TmYe7b)*ql$0>y70~3wqkAj-YebLd{C6WnMahY4%=dLElv|P}aYshSERNg5D{_"
    b"_ETCg^9p;+)rj}xd}Yw&u3ecgZcEpU5?J3~$P&%8l*sB8nN;rDw4?xiSJIDQ=fRCU=v1m?jLO@UYLz3PR2<PAj!80LacOZ~idmHX"
    b"DNoi()CJKLDIbSDJ@kd@II>bHr&VV#oSsWru_Aj#8`A0Yw$daQP<M*7XO#v8G_vz3ja(VljS99y2eKz_Ea^ahxICOg2eIp>E0YeI"
    b"9w;>hd7?ZU7CMlrI)`B?U_0;A3mqs7<0AMW9hh15;k8_o_35bTu*s?DHg8=4T-8CzR3l!D<wGV8ttsUTLpJ}aEJO~NYrq_>Zs8D?"
    b"!eGuaE9I&FsLh1Rh25kaIeSH=F2%*LbO$K`ujIl+we`rkbbcREN*sq(*QHKs*Poqtfu4|@hn|Uyb@Nm1t#pQ{P}$9LZ70t~B}X0>"
    b"cY9dYjSjY<glx`r<HAr7bfpAc9sMZ34J9bWid<`{Ou6-;1gfsCzoG<Xcsc!)63&vT-G|Al_^lB{;z||XMIt_#Rw(h$mmHSjMLD~~"
    b"dAlq<NE<rQ5=qerL5F;Dn9I&`@=A^6Qe@OeS&N_qKcz%bYT}Mw?W%Uno)>s-^Sb{5741kKI&`F5K-n+l+VqyMDcufP8Pa3&FFK|c"
    b"W>;#3(-)*_74-#ONLOX8I~8n02c_(0^|1~Jx9Y3|YS{!s`u%bfnhqLWlUH<5d^p2_U#)}PszxQgayAl0dwHv>%iKax`7rW&-ASdt"
    b"TGt9K5KT%2C0v$Fb+I<CdF}$_Qlh?87IikO@+<=3aT_XT(G8}gtC`bkYXw4QfCLw#)kQ)*cHAI3u65)>dK=2Fg);o8KSY^;?k=TB"
    b"Vd{)<PiJ#4HO*%-%HajFtQO*xY27Gb8yaZ3Nvdf;CqG|mK=L1cWoW=F$i!nQHCs%}G@w*jm*>3(x~tLsj0TSU&;l$uD|uZhyK-~t"
    b"{wH_PtBWp2UG6UaSzdBjWTNunScJc{sZyzH>dMZ3uNs8q4rqx`f-rC7czRPERC!#<q5~*{Op8q^mWf^(rSza9bT~SNBl2&3q~Kg7"
    b"RD<=f!^p}b4Gg_jiHmZm*$)Ow@pWgn`KFc=uO(7DYgd(rI~8n02YQ=W_p*En?NSHz{EVRk*Ic!(jq;w^s?dSbMVb(@>vrU8AL&35"
    b"So$d)><()b;;T;z{-hJ-A~I@ymU0XkR_zKcNn>7a9m-#OnT}k2FPFweU|TCO9mXXi3nODW73;}v^gd-&805iq#9X(KRkkQATPhDV"
    b"Qy*!xB9uJoD~~kv5tX|P#TMm+iHGLHh+OHRxgvY?odBdyflDlwGj%^l;Y#i^ee+(*Ro&rE1>3FzU4?q6+%-D-wYW<i$o(A$Z0JCj"
    b"p!EXfo#%?_t^++e8J|2|Ij*&jbfBc6|CA1nqJtH+lmsfm*I$J~XM$R;BE?E_rpw#)Kcl~o-N`vxmE$W4UoWjHlM>3%rToXHyH-)*"
    b"+_G+z?(mxJsHe+HA{kQB*&@~`zAQ$iOg75D>-u<5zCQ9|U9Y-n%D4g)N#lo!FHW1HY$;b9X-S5;Yo<HL+G?%L-%k=I8qV>;X0WLn"
    b"1#CkD5{5va`8u4(ssW{SM<r`$AW(nWc*efZCberID0F-1txNt~1O4pn{BjM9YtSr8=Rlc6X!5YmCF-L3m*PvZkluZNtpp#bn^6Mq"
    b"GZf*iZ?0Q5a7HQ3Y&uwVsjt=S33=(fA08I9=xep;l<6po>QB9$qEu0DtRwdT@N<;7+JjhRwDJ?Tk9WzBMhcZmN5QsvBC_{N!`$`L"
    b"r2-N?=oaN!{<2qiC;B#ICkoOBWcoM$T6P6z<ym&{FR{nD?2hcMbDR9P$!>O(_Hc@>0TpiDyfO1OowmCR5=`-W|C0lgZ)`|`Ax+>y"
    b";p@_dloS^{Na2VPajt#|M3H>F{_c=NiIJ`_Sx(gV50sOal7hT<kuDWxR!eo=sXLk6Sw09l)kHA5&d)B71gm;q$5Zz)%+V<oXXT$u"
    b"sa)?8l2!1+Rpxi6fNj@+H0>hga@_%aJw-zUZ3NMi2DU)_xpbY;fW8oQ*F<5ye5L^z<Z(y+dJXJh)TpmZ8!{N(c8cE`U=uk;xA#w#"
    b"6U0C1GJaxIW>HEMfgLIIyuRt|1`FhumQGOLn=PvJNRK9=^*TIjr)Zu%MJU~LZnY?#Hyu~~KG8jkXJim%fC_{UebNS|QLE!I;?hKi"
    b"Oc_unF0FIr&jDl7)0xvY6wpD!g>cnwzLS4D6p-v5Gu)GR@hb|j@GH!*lPLgHmF_FuTBBt8`xS5$KKFK@1XW<D8$TFuur;~_kzh{N"
    b"B<p&$9T*ij%h6T3KUaq|P<T<EkgYeh0WeC7N);>uU+hXgkC2=ee3KkH8V_k9)+OK5aVHK>h>s+3oKZytt@?3Bm0ByTkoM}?zSjeF"
    b"bRjs%0J!E-ec`F=w+qHVkqTge0)XkttZr1W?K-gDWlC03U)<EG0tG(xSp^ow$F`tpvK5rUdB}9qao2vN0zCo$V=CAk)mc*K17z>6"
    b"=%SAj7D%5WNGU-AHC@qvhL_Sk;=JssoBHZ6O{>t)GJp_8JOyp*X;ly>>uK_vhd++G{G&9Nz|?rKHA}O`Q;Czx9Hyn`d0I}TJ5=&{"
    b"^XPB5&%@be&LB?og^H|I>Gah9%9d8G_j9m5d7v$Jb^qPTza0ulU_eoToWk<hZWKUsB`$IKu7KXM@?eS(>Ay<>10{+{=}uOt5v<fI"
    b"k;q?ZjeA41-nuF?CbBn0Ueq$Lx)Z?zvjL@3<b{&5mZiQ=a-={*=WY~#DK}Bp2mJn!%`4HJZOMV>NrVXDvFU(^w<N{K0nO5t5hGRH"
    b"();-%B{w>sI`cb%X#x~&6szr~Ss-@u+yDj?eP7;wcN*As73k^vq?}AaWm=+@p#nYWBaa^{=p|(<#DOw@Z%w8Gi@LMft4p8ipvLrr"
    b"I@lY^qmb^qRGtA_xFDhMR8FTN1;b^>l3u+6tqW}c*;X#EK*~)zPL14>gQUoD`9nPuph3z@%7N^U1WW-GxQ-5>ow+JSkg0d8NT4t^"
    b"j(+Qw2|lIgp~VUaL*n%TZjxdXEefUlN|JI9OA<-nD>4$Y$UuQbZlPQ@Y3@|8?K-FqL9MgivRhzsLkDubM=x&ZpzFHR0g?k~Gx84|"
    b"$ZB$J58a+&#8MyVAQeC0j=x?9qe-(zS2{X$rF7#PPG2sZen_PGo&Z$GS4~SN&C%cSuJ=pRqT$*UU<P_$_~Zp6nyD`7Geb=WCWF3y"
    b"0n0(=qeGtD3Tn?mrYf!D@#VSusN6sLC<7Cba6&3j^3(q(v*3XD@M*%*g$5SPS69|6JmGZ|SJbOg`knaOE`L=78^8k5R$5REr~EFL"
    b"Fv%aY<z%`;;sR&~<Ci-a8P5<?{!IQ*&v5-$%fGv;QAUr7oxBxBWk`)0tG-O9C8sx+ao6}~el4uh{Y>#*dQF#MRiKZkz#|oMUj6kF"
    b"RP5111?ibbH^31{;)dEonsIYbrTdS;03B7u$6HNDDC%`UYk31my2>F|jN#ubN+(X<!1|AAD$IvS@1(|cilb3WbwD^S4eCbrZ5LkO"
    b"kV}NyB&U2WeDG}+UZI1&QO<r!0uJG6AOk51qk`~(@bVPtXM{IvDtmQGQB%+rBqNvg>p8c~beCR7-&>*kU3qG^BQTyR5Ys<nPtA@1"
    b"27vNRjAh9^x3-L*xk4;Q%c{jgmyuxB>Bz=M4s#nqhLk9Q$SjE$JwsY~1aG=NLOhYZafcA4`ld{77y1H4L9w5(LN+vpLY7V?1C5=h"
    b"dwJvCNWURIg#;N2Ngs**(mEdEgTtQ1uYqt$m&Jq;I>ZNXpnQjB?*KDgiLdwRwf>CwM`)h7>g0WNGwYpoV}wdQP7hSpoGD0^`X^(9"
    b"w=Sv6uhA{h%i^Ue>GW{yBEh*NY+-2`F?yqi(db{NLzhabsh;S)>3}YcO_`BotBeAKN20g=26Q|N5u02Y@PKA>OQ$Yz#R@#=ugyr4"
    b"jc(|c*X{^7-Aci+x2yiko%Gu-eh07K_HPiDw&p2*%Y7EVrC@l?;^wg}6JKURD_mco#81WVZ&l7;EdJ;f@BKU_caib5NJ&$9Rt@sR"
    b"5iqgrl&0p3ag#zjPiZw;$MV9UA~Rr=&nR?ro4aMgGUZO!8Zk%zr8K6Rqg7XQxa;DZbZwBYQ}tIg8jkx#wl|<Ln@w%XYX^n8=gFk6"
    b"rqr)+;?vZ&io_=h9v5vYkffDfYP<pt-$}k5qRV@9{F2VD|B~dJ^*|<DGRYZWR}6~NO8*U#@4?b2mbXArL|=tTQk|MaVJ#|61zM=&"
    b"BfN|`$c)T7Kzq@rOG}cJGzW{@K~kYDMJRA<nbyF02B}~KDj)iOgn(^o4qNG^fO*w#qlHv^$rrVhvrZ-PJj0sj$<=kKGv*LgZ#w1e"
    b"b;snc<7LY8DGyx&4esRL4#877u+l;A)W0J5-a~nh(%S`33Wflir{RTur{D*=V4w5TG3c}|vVv>bt_>z9pf{8`WXZ2#gJtLNE4ZFo"
    b"xV9h}bR)@SP!X4!m+~+g(E-xM-j2*uUted@#))*$e41Oq%4p=;Ltz;F(c`E}Z<2wQLptYgfwnnX>!)*f)N^`f#w)aGIA8;FqA)Io"
    b"C)xrTfd>(P6(`+EzwP2HE)UdVH?VdsUy83ZZeVtH@jZ|yJ@OfBzDqB=b*?>jK+tF6r}*w}`^Dn#PH7azX|X7sP)4eYt@c>uspXR#"
    b"<RX<3-<Kzn0n97xRMywZ_4UTIto(Rvk^3BWjumgp;1}(t5ic-5NkEE^C-|E!isXb&Z06uLACI#6ChO-i4dc&fjgym~-G*f28dZXm"
    b"{j|B0Q<*yqPkvrUob;pkbTz?nC;YZc&pb@k*HE^vM|mkdea<*ZUu;;*1FW4;=}0dNb<(E3bn>4`5BMzqko4z-JLZ%#ZD9UKuRa4&"
    b"P0F$0!Jy**0u0zpsn8qH-ObS5l_@3Wr@b>=%tN+L&3=KHD)F`YUm87jK&yPSY>`r#h)}j}MKP)@+#5Rf{U`*=zw!Y`d?1e)7@^DF"
    b"o!F<0$-;pGwEul9SsC=uBVF2|3N94kS2C(AL%I=tL-s(8&>{{+*c^{b*%>1Z?`79hNOmjEQ#QNo(xGxQND-PpO!HFq2A{)E$iAD="
    b"D1_@uQ>++lbhQF`(o1xJP>rHvW!bM*mYC!(Bx)t)%ZdQzO5IU^sOV7tYXOxiVU{yj0+~mDp+Gy*l=sR_B{voOx5jjaoGFcSoy8Hy"
    b"hDRS51B$f<{c>k|mz2nHm>U3}8Au#$#&)S+lltJd^R+L!k$5{q)??6P(&JAn@c(m>H~HuHhi4ZVL)aldM?L%ZiENhB4vdr4Kp3b|"
    b"I&Rn|@_%Lvi^P%xdkr$44O82R6WnDzGI1#>(hB(dE%dxhd&$vLIV)r=ebiAxAjr#Pw{@=XOBbZC%>Rc+NvEeDor|qd`c=e1D{$n&"
    b"tuylvh~c5HGRFm0cb{QLo%uC@Bv<+Voxt0WSh150xV058a3e8DsP``z5_hJd<f;1am3a3yqmG@DuFp>P$!vn+FKT_dh&?jd!2GM;"
    b"h7rsT@k)=EK~SP%9;|vJ=NciYTEKjriM$An$7qennuDP+`-8F4$!;Py7Iid$K0tDh#(*NiHh69d04E(r<!&dup8BfpYHvJC%c#6g"
    b"u3MU{=p^X)UNUCf3B4Us6U%U42Ze0;T52kZ@1<7YTP+ixj>|4}wQ%}YYJFJy^->QU+<<&Lt8dbVXF{UdsCST1zyNh5UMvwot3i@U"
    b"_3g6es3=ZuSVvWv*+Xx?lzA2QRi->j9wR|$s>85Qb!&qToUF$lo8Cmxou#oy6?T(;iXSH{>-*D0^(X9vxepK9pHVhVq1Q%izkDlr"
    b"n_Phb<|^X3lX*LYwytx0Ku=U(6dDp9#dgyzc*tC7wVB^dzgy&y&hL;n`G6Q~SWTa1%w9neAj5&WZi~N%C7InQsP}Nag!LX8cEdbz"
    b"2GK=nF*LWt%Tksva6{5P9P<uxhl;at&C$)?wsP0Uh*ydrmc}pBsI37VlZR6t;@_AanC1eD!(}jo=g3&rmKI!vx=_+pA?QxtZ3qkv"
    b"8lXwYCch%Ejpn|;N)CY`Y9e2Ezg6G^Bzb_id5$U2T-ARZbA8~=bTi04W9+X5I50yg(&sG1a%nM8vB-Hfxor?winte8XO)0JWPBVG"
    b"JF)WFUH5LX@trBesRlMERAl`==X})CbbmcsI5{H$S1SxkX92_mG|4=k^q9-|73v0pgtb=8xJ~i>>aw~Md^5=dP=Broh%uKyX9y0#"
    b"X@4(xE5&#Y=QjH;cQkaz&ir(E*(<qaEGKl~SIWJIJEIb<YcN1J2h2!M!2k+LPEk*c8%%P)8159fH-j~8pD7j1iYVCY@@G1kyt>Eb"
    b"_l-(O?R~Ij0+>vU>5#W?I^k2-o+_t#VGm^_mHRPc#~D8fvh)CHCY=M7dQKTaz_3p`PqUqY^5s)33yLRG1iWh4-$}jgVmB~5AYlR6"
    b"lxw-=ZQ^^m;gzUQa_?eWcRU%QEqo%kOX)}C9)Q|C;)(J;iJ}%rmIR#{*d?8dF7poVWt>`p^huGE&DC65P}ljfc|k+#;m_BQnra%H"
    b"tnQ#^(82ALZkhObDD<4JF4{)S|8WBJmu=9R5I?uUv1X)*j8C6VNZt${Q=Jp}gf@Y5($00WAjfd#FqC?Cm80K@y&ZBh_DluZ?%HxG"
    b"H}OM$mb=Vn?GW2rt=TAYJ{CKTrpYfBdv`*k@*Ef)rXSplSd&aJ0UHBhSq!`WstGa6q`SNH6=ybJ;y?i!ZIZo^>VjX}Wfn-t<F+w>"
    b"TZ*z%aDfcu#2JuXsGUgnx)_@B&~wt%;G^UJHj1j;!XWm5<Vo)qsQb=jAvSNid?RHM-7u<`(a(**+mM*5v^~X^+_l6m4rY==;sVdx"
    b"D)A7Q{K*Elf2+U;<&t&3bp8t^X5EVg`Y&DMisE!rDhO#W@ba3y6ykrHujK=KA#vmFI;SIb@74$)Fw+h(#z@j(?`pkJ+y_?FCrI4}"
    b"I7lIDgo;!5b{sC-8jdHo0(2=lXknDTw#KYe)q$)w_|&KBNw!|)62;5LZTv1?`kWiNw?ps@n%XXuQr4Jn2+p*|h2U~mlhZM|BgF0b"
    b"!F*);L~j2xa_<9>qpS=Z0J`36#c`N4$k*vh$*3AVi&xuS1&o?5+!oh9*07>PlaU-l%G9GTOLa<TS6QDi-yK<bpz=;&z-&<{eJOD1"
    b">lXM`sF+fA&PUXjA7dbF3pB?wGzMv~KKp3N@y>kQCy*6b+O{O91{DE6n=XUr8=*IoI>Xyf(T%Wo8LTp?Q|~&r!-7oe-0dyBo7z#k"
    b"&`h?{<Win-<l~n@$AP>5r9uyU{*Ivzz;-ERHFCiQT3;@c8-+ou0wK;z%;1cQKu=wRzocq}ZMDKwU91{T^=2`7$9S=_seI~@E52bq"
    b"0AhTbS$;B8byB>-e1d_|!l_2Fc+#2~-ZN6>FN5@5cZ>t+#Z>gtfaGnLK4FFfWUsAUSkH~n+aY!4U6>uxaV(cox09Fokh;QnY*p#^"
    b"*0akDg<^TUjR{@L%z)7^mw9(SqslDfu>pQ)3qay0<Mh{2fp)e-i}`BA)1o3hc`@g&QLb{wnb43dkK+3BjXNyYSq^CwG87BI?+NCQ"
    b"QFT9A4x`Kv4%L>8eP~btg~!=Xk2<7!`M4A|!dp4%yc50nxpezj?tU)y%wzPIx7LlU+aWA;HPOgqVvE<}I`7&$agEF-E#e;1R#+n+"
    b"CxzIBuytTMf1R*nTw@3NK<&Wzrh>g<15&iJ>6pmz;e1|Wm(&M2&|i%v@1?2e_Kx5iqqTK(FQx@6M&*aDxm8X_|J{KSju|GNl_;KD"
    b")Nu<yD+qGnWK^a}lSe<9k(NrqVI-lHT{A^ch{(3EPziDArR9h*h{|+uzarAQlYBcwR}2}mO>==azZM;4pfrhIxGQK8y}w*`!4td+"
    b"Tu%ek{96SdwL+`&Fm>w)^o`R4Dz^+~V&^DTviBNsNa>Yb3iy$9Su3ncBLalCOn7f_-=>vdi)qjX5y5c+gKo<}nh~rtk>)W)$O$v6"
    b"dWfBj4ehwtO?xM1!!aJf5{u(il{FC&?3MD833^b9A!y=!i7Nhs<+b~3`}thzZHO&{0Ct>>P5TRC1BQLCr$gvwQ~Z!K#@{XU81Bi("
    b"1|<bK@b^_{xEj1zOxAWLl%sCVTOuPf9*~xd&ybE@8xK<+jnv5M!bvJvq1teBg5Ro#t5%BCnL&2Rt|Ul_C+m@ablsqljP?xDWaD-l"
    b"_{xpB+Dwsm)ayxis?G2DN1DKU8=-7oTARk9ozwLo#+}gHA$122XbECla19>|t$>BJyG=wkhsb&=J15|n>H2*_@1f2~yse9hnKR(H"
    b"Fa!ccQQp;|&(o2R`+6Dd%!Q`_OPB7-Gk=!j8;MqhsuH-rUjsBy8V(FfJAeSp-AUTmtTn^X$`mV0KB}?c@vO|2#z0R2#@bGponp2M"
    b"59P_uS~~eNvBKOlpch0qyAVxVl9FS;ByhMBdpqRDNnt|pJ=80?6+6|zh<wQHq0p9bPG9nnnotVT+LQhLH%h$+KnJ_F0zdgj&nSQm"
    b"kWrLQwAgG#fV=N=?Z#6nKmk4~mq<be2|)oj_^rtwd|0A;Hq7+c-56}Mt#o=nxA(EqjAdho0(Bk=BIQxsptrS6Aw8dkRt0v9kq?d#"
    b"g1x}L8j2_r^qw!Y1-~4`0E8J_O20In&xPKG)D(Q+PHW{_X1SC8US_5&;=?bg&XAZDCl9zeKbE+jnE78R@$P!gx-#>(%qj$S!;xyS"
    b"aRbzRpstitf060~ZeAvq0_Wn=b~3Y&EF#cTW=L}h^$CQ$jU^o;1s=vHK-n<<ZY9qZo*1o!YNOLOs@Dc~oUywRJVFMPm|{4m2$d4Z"
    b"iyO(gpV5mOgG4<o7F~=EvgNDN@}11vDKs|35id&|F{D;3a(tH|wS#HEr)8?<5V{*d2PnM{WrpkJ*ULP1-4HIzpA-+x2J3WSm{%;X"
    b"U@b7(7H)&(-Dbdi$XT`OF6SzAOgtHFGLB~>!C9<EnJP^2#!WxiQkgl+imKZq7$N4u3XXy6CNOH}RL(&;Ho&zpp0Lp!hB!E$tIk+Z"
    b"q{~eQbw($|V(aMWMlQ=6Y#gwaOQ&-q`L>H*AYHY#C3G&~N_2z#=69l(Zb;URg+<fwsfiBpG(vqYdLtQp>*oDJ(anJJC@?GDV|P?x"
    b"nH%ihjL|cfqnI9M-B@3Ynwh+0=D*~69rW;qsVklHU?J&tF99TAZ<_!aRH$;b`XVr3TIUYRxi&p24tHmQfq`EuAtJ@V&h0bzFon1}"
    b"0OFQM0_{Cn&voiEH58itWjbykTR;o>IB4|Wz*34`x^q{nOYao1?V3<L(g~EUSnMt|0e(k0RX8<4ZID(7j4w6Mb2X+1W-ln|FzE`>"
    b"&*ysRq;99OezhLPK&k~s-GNK(diV{3<mBztcxZx2NaIU`^19k>a~36!Ye%&+pOlg%RbZ3uf`SCrfUbS@2lSt=qN7<1T`}a%X}Uw`"
    b"^kf*LbqO~HCvzNOB>;kGAO&W4-C)X&R_;A_+CZzMkcNt_RjT}?zs**GvFK0Ue;MkH@Hw@07I0YD=bG4dRrp2+z4G|hRhGLZU=%3F"
    b"Z%h+LZ3J9!Cs~_Y_fmv0;(@s+c^ux46v1K}Sjv7-5xW~ZOV#=lkX=x`0V|-0r1L{P$v9+Q;EFLTOCT{N2m^GNR@NgBeP_#fpgi@<"
    b"6%D7HqJ1TG<2PVu6f+olf>_kURJ_poG^n!pl`WC2gAybwCQs422>z({E1{))!vP-3<El-zdzRF&&rH>cosvYhI;Lx#S@(-Fpvz+9"
    b"ogy~VM2OH>(}1^PV82oYn`y@$OH+m2t2=K!6H(LfyQxAC4rIln2Z#vTCz=2bP|kH-KcR^+5xs+my6rNg9v)e11pRx~6$xuLBr;YC"
    b"e<@OzFKLiXbXTsOStnnEqr&sWA@f*5kEnAEgGw7rDWucQSo5jC>d4Pamu$_R6q0?1<cNfJ(1m#8+2O7~LM`7t6_@&swpFnmush2j"
    b"-Mo~WmQzVqo_4K1C1#5Cs=KtX&vmfvO5pb5vXe1Aq49PlP=Fk(Crk;AA<KqG?{JY$&)FCzp*yFX8R5eFL<c&>Z^InFUI%CUWJebf"
    b"Y$^`isZ0=om3ASr%7|6)uK}we9FgzG9>Zl0sP7jHgq54!^-vQnrWGhzv_!sr_7JSKo1@hnSopH;L`_xM5{sXGeUwsImv(Yt(9g14"
    b"X<RDY{>DpjlKk6NXU1>XC7KpK$--S{jHR`&U_0vF^%6IGr-{u}!O?{Y{gJ=|)@MyH%nGnIo|=Gx$=C>^O^Hma1yKY0@i?wqW{*;9"
    b"pX$LeX!iC;zg!QyjU9a2-gu4DPK>}AX}i~BmPlFT{V4u!VYQ)yUe`A5$({=Y8GxL;Evsw7)86&sZRdI)%-GDM1cq*5<mK$v88L&*"
    b"48mrbrKX754u=TD)^~ar=?s_k;JYUU8_?ti5iB$5`}&u8KafqVD_vvecp0bxV3=7$a%o?m>tQoRFapwyR!$ju2&Fx1f@!}rDv>ss"
    b"BP$AAMw=pi+2m|u-pWc!?VLPZpld#k+6S7TJsi)a>c3nQdmMJw(V>+$ia)t)q|!Hu0BqTC#p=xddL5mjUN8W{btjlDiHt8P9l|X|"
    b"R!WrB)a2QzUb(@C27P8{0-K?JP!wsV<{&(PF_N9dG{33pmb0mDq){^OJW9|&BFvEts343RHj{3}ygD<@X1b%yb}RzH0@A}Z_rskU"
    b"Hq(POy6Detkh{1w;5RiCxx04cCZ-0aYm7;fyS1b#<d+&)qbx(rv{lYAk83Sd()2N{_v^JVC?G5ft8iG7Ldw5JR!bHx$qKV=(dC?8"
    b"T(SgjH*mJ(dbpf?RE!5FWab8bBtvVh#s!X#9TL8uOp-8R<P04T)R<-7w7n(vQo<^PBZn!xjNmncaW*i5F(4d@?M6<W538oXBacw_"
    b"Z6KsY^D@J_-^-ztb-W9Y0P)wgfqkxs%{0LuP!BuC?uzfvx?mR(F!7-a4kSSEzSoM=JUdG03^jnVY9ksgr-^-_3tKZ#4?4D=(8cb`"
    b"MqQpSr$g0^wW(U71J5&KEU_iVPF{`nE9g`2sJHlQOH-iA=0}F9HxTK)KKU`GeQCRnRaUHLfhNjZ@tsAYVIH;BGoyb7(Q<%dbBtXW"
    b"8(20<k8&p2m?Wjl<I`w8ByU@?SaIaj3~Ga+4(0{gd9!W_kW0>&0ojcjHq%36|5l}@$@boKr3a@+08o4A0Tv?TK4v7Y%Tg!4zn0m)"
    b"7MZ{4?9ncts)4cJe!Rg?s9|gqH~XS$Zev&q?3kouxQPkkXh`Olc3aY_VPS@Ja=GG|6^*doao8ZSseYl4<ic)y2$DwTlR=8ZrQi5R"
    b"YBMvE4!P|%0shK5tFeUE0fRJP{Gi#7IAxp8D1*a})eqJeU<HxF#6FXD(I9~(e{n=LTBV^~Rw`~Zu$c<<mMlk*r%|Tg*F2K))V@%1"
    b"c$c0bV$dt2Wjyfp<ryN+mRm@Z!_N0B!_1%Q!Lc#^Fo++}!%j?kvU0<JMGcPIl)1T*n{>qLyHprWiZ8>)D*);y-O7htJFkLkG;BgJ"
    b"YNxV-so;Dm$$a+_ASi!v>_VeEg5#e$(kya;?xsWRz-FNVTVyIET2eMR5Oq!xQ$=w+wp#m+I0WV=UlY>8+NW!)!D~Kqbrd3Qe~AIU"
    b"lYbiu*y99-aov^tdZumcnK$`?)6(`!awECV)3&<?n8LIBmd!`~b0s+1pzUXrFo<prcF7KynMo)JHyiu!8a;p-AR+`%^9rAvz9P_`"
    b"!k4|oIY1Ar3lHWvoA2p8uf-n+M;7^Z8|2!ZS~Qqt<uK&Zv%5CdXQD*Q7P3DtL^gCjm@gevjg?g)@mx+$>Ax`-Vvi$+mX~GUdbke*"
    b"9M89ayaN8=3MG6e|7Hpx7lG6CK?h=4U$M*IXqSa|@>9tIHq5f;n3lksGP7Yv_G#~PFzQ+b)hJcl&!}K`SfhOJSqR8NA!98Cuu9)5"
    b"gZKba8QF{SQUTv~%1cIS$d~sai@{-Of;Ea8-Vc}m&i!y#uw*lhb_N+0OJz-Q5wo0TjEW7m*;-^p11_EMLx=p+kHzXc-;8%-Sk)V="
    b"S0{pjEY2+}GmVUDvjM}0`|Q8c<ek`?$?eFmD2mwq9^8f8bzj2tCU+vlwrYLtbJ=M#!F5xy9M=XEdL0h#LUL9{x#JA~GRgPy)<MXP"
    b"hjy^tD~{}zHk;`v%IXc0=s$I<f7;A81BzC0Rm`_eT@C}vkwONX_O!ivNO3LAv;LGFsH4Kp7;Bd5t=$GI+04oeXnO}#!lQgZ`-(w~"
    b"*-Lh45HJX{CWlR0_^RV>m%+UEkW0eqgzesLZlv9YxE1Oj`p}_XNZS}2OT$$lE$go`xG2_m=Y@ya!-G)>nm6O_|5#$?D2}Y=mq>i}"
    b"rExksi(JA)cCNAz6Jp#3jM%|@=>2PGbA8Lq6`%aYIF?yVH?GRcG?T&hqg%>=y0PF2)2AQ0pbt=*F*&D4>v{G!^arW87hBp`k584p"
    b"VVxYoIw&{Ddq@0)2@(^MZr3m;%Qis$n!(%%yA5gOLMylMSvsGEZL;{mN@KznC0;C)+hR&7Ee6A=ku7|-t*>Jm^ip89PUT-F@L=8A"
    b"0p`%`L>4BIaL6g@lH{(HF9Xi2r}Sb$Kv9#Y5lqN@RXT<_nj|?uH&4;1<keR<3Nl#1V3g411Ii9;$V0lCm=g?E!@N)Nj~vISWv~+R"
    b"8AVoTpx7T*&eAjkChXjZ^YRLIWRaz$duzE7bUP%){pcy>5<|QYlxQ~|T`Ch)$u$U9+qM*DD1phU5H&^52uttnLt%Mv?pF!B$1|f0"
    b"Ucn>UZf{4MoQf&kDE=qXHuowUWVc5Q*IT~awP8pDM-9Pn&mp8$gLE)$5VfUI0cS%K>jreawissL!fH8IeZu&Y$1)&Ri**wJLwgt|"
    b"XxrggICSa2H}o0X;L?re%uw#c+=iU;XY&70;#`Soi_t@TC#K?AC|7A9wYnHeCc<T{p795a6!JpU)W>}3w?!Q^Y&$T@woF8C#DN`H"
    b"5Bp~`?EP$ZZZB4{yRAfOY_YpUGP2^(vmd+|M-6LtS5A1iImqOO?+jFg&4hJs^Neu;3C-49OBt9L+0ClbDIYWpy0;2T69#=gz8%yB"
    b"9g4DW{$GztK3T|(klT=wy@L^Gzyem=g_Qet{wPrFLei<U9Y)Jk;4Wrx5R~Zr_anNw5>u(a`z2!TPUPGH378kKF+1d}8KchufY5qk"
    b"qFd?Kt5uvX_vbSG=H#zUq(E=liVbCO+E%2iq^y9`$0QC5eqdgJ=>|H)nRTH@hB(*)_ef!2EGPqpFu0;EFbpBS)mqu#LB1Jgh-(S%"
    b"75li6a2p~TE}Q(eTuG=rdw}~*LMvOrgT>W4n}^8=2?_0uF`#}WWIpQ%-xKoS;WOT9hEiDR464qsI#5zL<rm(u?7Y5IJO<kcgFov@"
    b"u0E0xEqHee1RFrA7L65pEQNORC;=<Bu;zZWYQ!9bP|VRIVk#T#=>d-MjNFbgDLW8r8P#;DD?=8isN^wKZ0T3NViGsvZ9~3{&K_|o"
    b"*AMwD<b5ZfqOqN&riH~}^nLjtiy9zcOdpEa+*^y`8zSxoaU!`%uc08Q^hO(l+e{(QS7T+GLg5#~Q}37suAWi8%Tcb#cmd~|p#2g1"
    b"v$v?wmg*x%i<kCvr40kb(a!?`tp5%K)lA~pO}wXr4nl-OYdd{Tb)$TsOo@4+Xmn!j;a>l*RCX)hb_xhl45zz?ekoz4?fqUtMVyHZ"
    b"2dynNR}+zdU162`Sqb+T<KUNOsg!Mn0KVLJ5HDB^g+`SPelKBuJi}y?n1Q)VI4GlAOvJF{hQWupPNhK?LCZf5yr-^)VCXiAO7lJl"
    b"MoBXL7}k%*LEBRwal~W|F1K`6R{+{D?NG~C)O47_jbPg;S>rL#e!LV63__j+v!U{B-V?SB(K;ktKPlSo8qV@+E;?VfFH~<%DhQ8X"
    b"0o?$K6oAmHk%X7ShY=^SJNT*szz$j{(&QbzjZ?;z3_u<+rPc_~<Iq{NO^j);kd&!jOa#8etaQ`@^Bx0Nc@Aho<-zRnaH>iva|3z&"
    b"0RQx5o4Ap1dlQio%qJ3Zru%yd0oB$g3AZ64RTD}mKP=-Q*R-kzjb4%=y;*{g3f@?KpA0Gy1l@~c^DNxREEMVO8V_fj9q_U;tz)!%"
    b"D^Au3?;_(dV+Qqzcxm4I=~3tlvJ4<r50WjUqbPaS$zsFFOU<LF%{)$ahd(X;%O-In-1a6NapLxgczuvQ5Ah(2Uc}o@`50CDVet+~"
    b"!m)=C&icg0DiUF*BTV&$R+DV{&vtJHMtzkmYwDK;3)`R#Prd`W18OU;W2l+BC*Y4dSSSEQ1Q?X}L~pVL&wh@;n8%}!)b8}<xS<~W"
    b"IeyBfMGJ_e(*AWjxRY*s6OXM*pGl`gE4-Jk?){@#y6qGXPqY23e1kA`j~g=lJy20G)6Vh)861}!KrDip*ZRDk^`Q(%${&`?$bt4c"
    b"dkquew2sIMvSZi+j#v<e@A_@*in9saIrEHIF1t5uA!lB97PV+>ngcQm)~6(Evsz*P%jR$++%`+MeOJ6~lJ955+arh**Q+~`c-KN+"
    b"CYS*O!h?u?vIac9T#N8v@*{Ia-Cs7HBIQg<-%P+VR_()5%E?ylwESYgrWIR9NU|(mpVJFyVW3M;oW+9AMP<lkv=t}hpPj3~<wC7r"
    b"Hi#S1wpq4sindL%Z9gj9;KJQ$1s!i4<f5}J5Cgx+m<9N~X!!5fDwjsQ%<3gZV#}o|fS*@b-18Gmg6ogHz$}G7X*H#Y%szs;@@)cc"
    b"g$Z(%+NKmiP@h+6PX?8){_EMqojBVsl4tuZ0_`5)tVS9!PN4J+Q7=()E-6r!lzHax1u9aHrDT>5mg?i>WAB9EE?C)h3*J97<T#-D"
    b"EsP<{Xv@EKlUieM%H;yc^Z<OjwI^j21<&%g<%DcNTabeLCvwR<skT|HZ%VcO7O{4!lAX&KsDQq_qS2CU&46dEry^CET<SMd-1~E9"
    b"7hR$1yAoau1TLH36n4O&^9av~dw9V327c@VVIx;e@;LBF!Cf*xcUbD!Ok$v=1vW_&*T?|gykq4?H*&qNXN`BVZL@IOcct4V@qSdg"
    b"eP7wAGcvrZ8_Deh%Z+je%|s^UEHMtRVzo#tD6Iv<*I$|gP^$(H!p@sUi+fR7W(JGROJlHw;Y4LF9vZde=DL!l5Rgg$8(8`2*=^<6"
    b"l6?YBI;Hxc9G-%8__9IVNVm=6eOJ0|5^wuq`36h1g#)ntvY;NalnQSW%`SF+$U<^scJ;NoGw5bkd$4i+YSc;B4@?ARf3zjjGLEJ="
    b"hp9<OpO0ETJ#L2DqRkEZnKT0^5f%)3ctaD5y1?vY@c%<yU2koewJlv1hCVfiJK?rjy6wB-ZIgUIE8gxPMzxW`m+vxJ`X}-enbkFP"
    b"EjvUa%tpKjet@R}KIHO7rL-CZ&EBHVVRz34NPC^Ige=uXg8_{rWb}=2>qTQNoJ~TH!0$LLBHM+GqA~ps>#83RT$f3)^iHvStww7m"
    b"aU<R~%lB>Zwn@J2hXou&<OeoW0jR#I-dX<_V{r^DDK}+Q4yW;AIf3YwvN7ZFR|$;nNOnLwgDld3UB0xhHcAXEB#+^Cy`R3C>wE1v"
    b"&i0V9V>BN?Ds&X{he5;6i;rF|knBwL-^fhdmqUm<;kH@2?YrV_lYBob-U)oMRwZV@d=#8BEGDUp+dAf&8F26~Zjtj$B6XvH^zpJ6"
    b"(J~wk$@(`oeYt2$5iPUIZDi{KvN*<n38&_bi!d_SzL)wmW(377`$PtrHc>K7=j`g&vxqyHwpple$+Z0zp$4h^-foZu>ESa$!01i|"
    b"KSF&O<bs2)<JGB3IxG+ZFtUCb&)V3#cZn>T+cC72gu~MVg+MS3!o$71X~5w2sC5Y!8sV*OF!$&yD~?q_Y=-mH7CjWj^L_1izh(tD"
    b"!fms3-xY3~q}zU0yggbtD~pZo-_+CD3J5tR5G&TS&;p=Y{(5f`U|z|L#av%j5h4Wd3Zzi&0p6*t1lWmEEh)}8JVrL*cJkB|=4gQ_"
    b";0l!rgCBLhOgqnyA=Y^6tQnU}GFbeVP2xtlZI*8Pu6Wxd-_MG-#|j6LE}Oba0>|ZW3Dm^E^s+gmI{GRv5yoLjR-B+7ei=OW$|R7k"
    b"K(L<>dFQ&)z&9or6@87R@@zSa(3f>GHt!a50Lc#7c;j~=thUE8qcm1nKxkz7A*sFpdMoNqyls~6+v07LeA^ETxci8+_DD+6*lq?%"
    b"I`pQx<{*A1pY2Thyv!=%VbNrl1}ogI?$^YKU`R&A;~tD6Ee*V8!;Zl?9uFFyz$#6EWDORU8N86VVdXffyF76bL<QTB)7L>gYg<Se"
    b"r?t(0Uk)DbgxhB6w(p9!P4fM$c*mj$gFku(h`pIFMCw)lN2DnQQWjpJ7fR8)F;v@&<k@HAFO5MSGr|C2B+u-IU+VVE5yG3QFnX|M"
    b"u?-fAh`<=?3T;X|kt^^3o5)-B1$}HDdud?MW3f1(e(%$lfo^x=ZL@se7H^y6+kRNU-5^F;lIszAh-~X}p>~7n6XtfBY;d=|8dxeo"
    b"s?dV5D&wk-&jd$dUrYn5$O6;Vu{NgkGcj2hTc1el;E=IGzFPoJw&q>8FYNy8%2;$pm8Qh89u}SP?J{rGT>Pq0+=;i%@@?N2aGNCj"
    b"SpmmNkYgv2hcS$eCY4d4st~tB<j%NVRc!I%gau?`tQ?LXq019BJ7x$=H45FQg>77#WNa)_IuxeJ34Wo@cCYB?vIFay**TY=gBFNg"
    b"T^+pR#<7`575|BL<(*X9EY>%r+J1{zyHhxUkDdAPV%xx(9Z>`c(@IgK3e!xF@%7|_YJG-?lZ}j*HlSdP@p>!pvOBuCRbOmHW>h{M"
    b"zhNLi?@PT$A$D&w#!Wwft-vNM*cQ2}jK+T&6qf8zfqV^;iJ0P-u`GAuZL@se7H^y6+kRNUvF&B&uwWf46JrH<R${>)cMyAhNu>LW"
    b"tIA|c$yj3a@5`+@y4B$Kld(Y#8VoeCXbfs&$ll8_P0P9hV3)>3vxU4QoY@vEgS`RWloty1*zK%l_ZDsyrgfwF<Qa<ml1<zRxXlu7"
    b"-xqP4Wc+CnPsE$GEtpozPA-Rq&M>vf2QhdG;7M;CUmFK!H&}1Xz?5{!0FOdxwLpRD_qx=qF*cs%9^uV6+Q4*bBG`RqjoKVgW-Fb5"
    b"(S7o%je0wSLT{?d#TEZgR3-0(+GeS~C)D;^q}n5eG~kZVi|R(uhc*B=2AFYBeM8Ch+M;G9)Vlg0gz)i_)0p2>Hb6IH4r8o&EzxvH"
    b"EeWk$8S7>pR2e{u0->j$pFU+;=FlU%j#mr-<y4m9xbs#mtR-MSoSm4j8o`Zt+brL=#oH$NwjUO7j~w0>g2@V^ycdx!RF&|ddAM@H"
    b"Z%F`OU+rQV>YwcbKD%qHAaSl9HthUR{*o752(x{aT?yWu)Td0MC5{^*@*FnEX$FR~*i;1cYf%|ogH?I>S*0lrh>6uO<Cjy+JK?rj"
    b"y6wB-ZIgUIE8f`CWI+RSI4qzKN>+>)97<HUSACUdQ~LAboP_eALPMrISFT(Z!INTYCa-gRw6*L?M4P<r>lz(C&{s~0I6-)xsfi*G"
    b"J=j=b$j$9ZS1<tgR^9@vn%F@~Joa@<xDjldCELCy+BV7dlcMc@;VebEXbYj?2TK8N5~wQzxXrl3<zGfOG}tZ^!vgs-nq`Y>WI=0G"
    b";PFuW<d$hg9X<9;G`3F<Z`!EnC_c*j%A&c0#nN%W2FV6g*VxKfHIr5U-jr4{<io({{Ff^YcLHv+gxmK;+$I@+TEsnk+)44+WFFW#"
    b"1JQ?)&7`z~l0$U$78!5W&;zM-v9T9-X$?KHS&$1a8=w5sz74``<zVbU9ixQ|3g}KuP&L#(56)y3V6jurJ=it0Dhei4-K=kZl+F{G"
    b"U5j6~ggfE3S-Nivw@uP*KPujC1@7eDBx?Y>1wCxE1<MdqXLvZ_+7E`Bd&xmCSrRPpZkO~qlv$~R`wE}*$piStc<7BS)SvtmFrpQk"
    b"DOD~O*06znqn(!WQxTkUDqgR?h1~E8$A2P`xRYs{h1$L+)%IJ&8XMItPGC|)ad3gW5GFdHn#zsj80ds35_)YDk%9h=AN+&aq6A%7"
    b"24@MYUV*W4;T?k$H0X|OW2zh!xMMy6F5Atx&n62{CdTSITZ5WejJ4{EVKW1R4SgkBQOTdjFBhV3CER8aw_hORHVOIDG9I2`6e9^k"
    b"6Fd1>wcNphLP-P54ka=LEcL}jpTQ+L$ik*ve`&1As07HWY#P;@BU%&(DKv{v$3QEky}HA7^JAe%Cc<%9mo=1_-mjfITO9`Z>tFyh"
    b"dZ<E|ff2~?Wy81;Z=2=&ws_kl-}b`-?sbR3S;=y8wtUpRSE0`^J_5k{;5z?=kMolr#cmEH=8;lnx~@zYV8glZo8htJrC1W!oR{=b"
    b"b?_=ir#A($Ty0ZQoBLG-WU=Ftrb8N6UBR2}{ksgzb%2ZMkwX5mE!@bq&BA?Gwrvt_`%&pmfb5Q;H`Z^fc7XAAAi*O8Wo${z=|wV1"
    b"h`Fj2uyVX47G^Y<)SA^L!D!6aty;ms-3cLE9`vowcsk%jXVRpkzE}gpf6{4rr0y3yVj_KGm*ra~rb7sYe+9w+)%f97zHJup`|@p*"
    b"fZGpCIJO$@p+shXI4wH%P)lal-~^3~{#W)Eze+gC#F24z*=sMY!WJ-9bD5AmyCq2`m7y9B(fME=%#9y7<E)^4GaE%Red@k5^1ZU="
    b"VG)!c(B!w4Zz@J<3N2^-vRT{+xXlu7-xqP4Wc+Cnk5HnXJHuhEg=va3hZd}lplKCVlmE(fybOp6&<{c`+}Ox`X&ar*sB(opc_7t&"
    b")f?3{X4b|cKN8?n4g8bX);>2Z_{!|E#r;UJtA9->l=ZN00Fi2RNMM)ym+j(4xNVkh`>uG~B;U`9H+EC*frQd21_dGaf#ruvxHCF1"
    b"2<Uu#v8NdTeLDJSlJK$&K|$O{E6-+_!0OX6qCDQ&7<+VqbtK8GBYB;2@p;yT@fMtCBZ1%eihb3XEl+px4H@8>E5aFv;=kI{ycKYp"
    b"CEUI*;x@_n(;^<8V$>^bO9M!L<D<1*_ll@sdJL4VZO_bWenQcyZa|pCddZiT0cV*zR>Z?%)Ru8$bFZ*QoTQ<Vt!=zW_uHfTz62Jw"
    b"4N;n4q4SDfO-_nr7jHiOYhqj>v3w=w@@2cY5pSF2`?h%7B;WSK0*+myhMw$@D1+l=iwA3OXqj+zreceS(hJrg(YkH*lYEyTxy~{)"
    b"TP39H5mN7E3#5J>nvs&lgVci6VJtgqHmt*{qS+c6M4B0b>y41;Nn5PKlC$rpw!k4eQ*JF^PD1Yl+-3>4?~AxiGXAuPhee!I-4w}U"
    b"f%KA~r4=KSEUeIVjEu0V<F&#SdutS3M?(Z$S_Tb4r+C|Y<C;x<Vcrb(nUFolqY-3#y_>D$tB=~t5>c?14Loo+fbDwaf<4J`EbXvG"
    b"!p`l!IHfNqq<7+NvwYtcZ=2-XeptXgrf6djqwI(thD_l}hO<vLPq(8oSx{etPZF#KI)Ak5udLJ-Fm&!gm=76eT}Gq>n<pZSo&Mmh"
    b"0pP2z6NrQf!j>S@R)Hv23#cr|wyvcqJAaBVZ?h}31DKG5-QvqeaU<Y1OSpYs#BGxCr$s!R#R;qQ74)AzvvUl<0=B~RKLFqEKuNsV"
    b"<A4({DU@cc^m3vU(svyIZ!6mI7GTmA#X)bXkMsj}Xxp>(HCP|Q1V>#=L*JELuUneB7J!TGtathJv2+t*_+qsB%Qfyh@wQpMZ;Q80"
    b"@@+pX;Mo1US1WpA6A%mAlquO->Bzi}z7M=OHN0G{pqe7N=nq^X2{L0(x~P=g>FR@SYK_FC_nl|Y4Q5pko`HdBItj}QC?8|a)aM~-"
    b"dyd4|0xoNh;cfbni#Hm8F@HHLy%TVoCEUI*;x@_n(;}WAe9J&==U9c=%o{pTcNMJZp&A+1ebd8iA}b4Tur@0!y0i&`7cw@67w{AL"
    b"DUpYn+`(ZqIP4=!pn)N?60R*<y;%JK)(6LGm;RzJ*zj4X{x%(5fQzvuDdjJhHSfgRX8FD?-Zsg%{jh*zfAbzyu(n6ms~a#e`<)>!"
    b"Zxr2{QY-d%y%<$w_O<dA6_8w;1bY@!?*({=?E(vn%IGgT2Bk-9AhHXqFp41W+2<@PaM*$^zA%;bb?d7`oYK$zY0-x5Jm|zNq}IM{"
    b"6gL8HvxM9CMcgJCe_F&NsyK_92_R>t9}K()GLpn<N!B{BkhO)E8RkN9ROq1ozn(nJ0e<5`QO{5Y^nI5$0qd+GxXfeUYK%;gWm`A<"
    b"SoTe$x6*5cF9V{fy2j{@njEXYPbv+CX0)Yrn!=ae#hrNDEZ?`q+a~$89~N-z;oi4yxoUj5odvcb6CXRAN9c{!O8q5dHp#RuI0l7t"
    b"y|xD&FLP(DDWqU0^m5+<afLpo59Um^q39_@BSF~uT&JUp2m4jtx!z)Y3d0z#^ELX@z3Trl+dwX#zDyW#E8sRuxP4#5ZIbb)MLc{("
    b"KYc}|QfEAbFcAh8S}9*rfFToxv*-)H0_qXg*FrvXWgC%s$XpeO+gE4J$KqubR>`G03PMNgD6;yjD9u-N2G(P-4Mq@~vPIjbv}SIN"
    b"k1Fl0apZt7gLi}w@XMBQBi=U4_igdENxtoe1>9FA?F5xZdP)^{Pl0UP4+zxAeRfAeXQluisY3JKQ@bowM0UjlR<{=@vC=v#N4OQC"
    b"BuJxr$1*5groMFG?>_iEmo;lHG;ErMVa<p2!lm#NQ}rhY6Bi>lqRo$d`R2HjaGOQkeu0eJB;-%ac+lAgyE=NML=k1Cwq~0x3yNZS"
    b"{}Adcu-pXq0i*7^9WNJN!uMaO`_%jtqtSA)`FcNk&CHT@#-_Vp{xsUpC>HmpxzZ8?LD9e|Dy%PXakMX$_U!TBinIM9dA8po(4JQq"
    b"0Gp}fM77-(W8!oo<Pc5wPp&T<{mLR31uSwMEnQVX8bBmiF?7YSskiyQa1mzXC@G~KrviEwsIFLR2o`-l_g%l%^~DMYcqPg*BN!4x"
    b"hc1o1gV_|H0U~@E9dRq$HVe0XSGsKy??<KEk2~`@6vW`W(V?d@#>Qz|*PxIHXyq#ye3nwTWSlzfk`R>u1|9kax#{C%RzL3tU3zqQ"
    b"61lDYgaWLN0Lb@F96s9sdm6a%!t;zMWjP9ehlc17*vQL2G3I|K)wYPWeNV3Kw+OZmXHj1QBUj<Dt8(|WwKLF9S4n`vOV_>(J5f9H"
    b"S)T98{$%GhDf*#s`h@60QsxJMweP0}u2Z6)xbCy%Tx242=byY{u(B;k@%<xN7p4^Li+daPTmDv{?N>>({T7k-D9`pDDn-qFdFD4*"
    b"fk+#cwHiuxZ$|KV)P?i|s3l$0%T+#sg&w*yz~FXk(k`ub&qSdNcqd2Pe?;#$1x7=m2}*6QBz9>0q2Y;-;#U>*#@ypb!oeQ1a8ifl"
    b"@nsH&d*QZ4x^D}&P10>YDBjKpW{U{eXh%;Jlx*PJ!CKhZz?XnbzvAg>rodC3I~3fPOtQ(=eaq}mI^1_^GG2rr7nsJvW%<quU>E-D"
    b"HLvFIDByXXnog8SDm9G*SZ)kndZYADjMm)CwEa4vw%;Pvp7jSy?r`et;w+F3DYDGquR4p%LQSuPctL*3=fJ`QYiM7Wi~&6aqM9c>"
    b"1+QeQTcZ_T$Mky8S7PV9&rbn8jHaMJp4Ag8!(eW>#mI1Z4gKp6{RNq}UnkV|TcqNt|M8#y@%R7lzyA2kUtyUqcDcCsWKFj3R6!$i"
    b"g)ocEhhD$k8mkm_FBA|h_38J1-`m6%^cM15Ec#<7x38T&K8l3j_apdV`8rnrRz<AOZ!8z9NQ9XU_A`g+cfib*U!lI|m)aFqzzZpu"
    b"$rmDdCX*ocOEVV<9}1}!puwJ8oZ76wy%>@O`S)HB`#3b)U89QD*H=k(wojO&e<h_-1g{hA==(qYIu_avRqlUQo(1a>EH32IeMSk8"
    b"$4M_zIUVD*fX9c*#U;3U@ctLi6t4y|AbbLo>JMpS21V~75t@Gspqh0J?1hc->Vv@u+rn4b%hRtRLZh8R<?QOA!iuRISK;;ZTeGEC"
    b"aWsq=^Aop^g{vKZr_^SBKGfsbClFe{{!D^ug+>>K#FA#cDcj!bst5*)*)YNWG5=%}$|7WgVWLCXKTpA-E|1K%<Y&Vrx9E&4#C)M#"
    b"BioU4D$`Cm{RX~;yw>>lkJFd1=9lu7XXDF^3MbF<-e>V3$gJFI^~w4Q|7L;O`#AEC9TDa2Qq%umP9EgAg{98@*_t<F;)Htc!f2pB"
    b"@?9rze$`Hs-f5?R)_MN~__UylHNcD!>eHujxiev!=bnhI?(wYY>Q^o&X4vtVnaodbse|V9NQx{!K7Cw<6_UNO_4%0=!qB*229J*e"
    b"!m6Zk-U?!I9k6Se<)!o66n!!#sS9S64qAx@cl5I+EBh<;FlAvEN6)p)&Kl_@uJ5_QEz0WmCu-S!O{Ux|ee4T;R#=iEW2+Z_(K9pH"
    b"IO`!@IaM~AvJWCXIdL>oY>D&bGgJr=6N~>ArBW4>6~cM<Y%sbkx>a<7zx<})3d5Dn5Dg}vs=hwUm<*Z%&u4scT3co)#<521>FYpC"
    b"O{=$DTPX|y4uX&;OC<P#g0RB-I$za{9ueQTxKP5{Q>5dWL7-fmz-rsAf&$>DCs7>)NWnIFUR@Qe7k7!V&S%#YL1fCuT*(;BOFGDM"
    b"7AFI{E=+lFNlY=&mf=^{kxH>Y=@aH|rb^@G6D&5tT4TC;g0cypa<9*JxCN^YvzDZ<&NadrT-jK5@rkH3vKCubwZ17Ge_f8W`k$Ss"
    b"w^!;O>=){0%%&(?Y1cx+KG+~bzBq~??K(c-*~Yn)V0K}XN_sNX3~Yvh(r52hp|cJ2I$Xc{M92@^?yH_YF#@cmP0^o@O;V7Xd3C*1"
    b"EOcnhJJ$MatAV0;O}jIG@~Peqf4Fe{pmJn{G4)HuvMRbTbbqB-$Z)8^hRYZ(w@56+T+MSN#ik(E(p+1RtugOyg%a9_LQ@|*!&(=D"
    b"TBDdq>(BXKY^>49J}vLJ%LqfLLWz12{({^O1md~&XM@!@WZx_6GoH_uV`NZQ`-RtuOz^QasXTi}4-u<Q7N=)+0We-gcs6~!io96z"
    b"^hAg~yg1xCy528dDb0WetW<@cC4}Q7v4T2Wn7INQXH@YQ_pwvN!zoW!VIu8AZtPn9b13Y+mG_D5pS=LZ$<TwpiZ>#tBAAGt<nXp>"
    b"BC}KXBKD48UI3)k%cI;AS5m){vD#3N<h)QTvv_jXEtLzy3G8mEMnm}gk*Si8g?RCiM7x15>J-PACx>dHLX-9E$rTpCx+@F6xC08I"
    b"Un<iko^f-qa?mlBej%Rh(|WCIAhK2Vh1iC%XWQ0AWK(Jv7NcARm&(as?smvCxWBnGmf%eZI@8fiOgt-6j}69{<exJ{+l>n}I@G5S"
    b"nyg*ES@%u6h)w~-bBkraJ^{;@8nMt-R708GVw8AcoY{5<veW4@%m^&bVi@%*%!vFlUmttguXJtwMQX@4=W2r={`u-B-`At>{V9Lu"
    b"s89$F{ZdTOXq4{Om|vLyq{E6)vwu$23cjM@O|NopU3r~y!TN#!`hOq)=a0Yr{qKML<q!8SflhOl^VCcJ_uu~UzwC!(d4Q++;lKUu"
    b"@5fII7?S^CB`5s}475?6Q9skapqNyuaQsWBR6&RDCfxelDzBg)wBv8VBPmvJ<8RN`&cEGXDVwEa^#=v8|9N~9_#c@0YWpiX^)A`d"
    b"c)#=C`#Zo;SYx$!_^*Hb?LQ^izc{|izyITpzpz&JkAMG<fBV~BShHi!Zuw?B%*|KZ-l#+uB%eHWe5I5wN%hpLfd?-eP10j}$R#dh"
    b"f1C^IF-%AFqxf1LQ{x0c2zyz=Qp9Frn$QFk$5DIq`SIz75w>dSa2MK`7iHA{2ZY#5<p(^j0N_Z};HbPa>YQlSdgBN1Pv`05J_%R~"
    b"0%%Ek)vn2a1HoR%N*}Oit&0L!I7Qtbl9n)<&D5oo2<C^vBtKJ(GjphqlwSi!r1;`^5hPxZlRR!?sm<;#@-g3(Euqopz<1PVP;-Sc"
    b"m|eK6d|GC&Jw>ZtpO~PIp305<n<)VP5Z!I;(DdsH*P(#Sr0tUeSk4`%uVX`(%I0ABu6b;6xssoaT%EM{LjGyI3-J}G!iKVLqJ1ZR"
    b"{>Y+^jqi$B6-rToRr*spnMGm|UEx3R)%}f*{*q#nva-OQ>Iw<sx6Wd7sCL?_&kFD}^9IKglO_UaF;<bJKDWE|=;?<kx`@pdgvJ3f"
    b"V>v-DkC?|S!^ZktdP-7Z9LF92zM@>kUXOV@qE0kaA{F2}<)D_I2%{L{2aj}VR-db3Gd)<5v%$y00@V-n5E(Z=_0UlrOze<>)X4@s"
    b"ixxSe$=DYA0ss0$4-B)<dQiymnBNyQBra$$KrMU!ff}AyR1Kis?y!_B!sMu6#<LL>A{QcP+lC1iy}Z8QNgB`%%<9T;1ts-{dY5|P"
    b"{NSwU1TQ4j3f^IfAY~jpp#?Su1siNQ(z*2W!^#=|plsOORv)cZhIQ)$Zn2?iUA9!|<PQ(cl0!1$sh8@N)4SrX0cj_FdZ|y_y)zU?"
    b"SCcr_3jSON+o1&4_r;h10++#&QwbSP+erx(Kq#d6^Pi&wWs*?6q62@UgL5L`oepG&Gv%iTRBDTCKhZ$>$aC%EMx0-W=^<w61Y9@|"
    b"xkMc*Sz7ZidM;Ua0sSb&UER^N1Oux!*#rNu#VCtD6;eq`We4@R^k86c`+Bzch;-AYM?`6oBpWlZ_4UW^H#TzecE`V50Zyl{l@2_="
    b"o~{dwYA8l_ob0;NPEbtJuk^^4l^e=An6Wq)!YyWXql4{Kg4~sn=>R19Kn-kjdsf3b-afQI!$21TqsDhi@Rv%63!h=N)i&|L;_}yZ"
    b"Fbr#FOaR+z>nkmibFO$;Cz(i~p84v&2=08PT^Q!oT@Z{01eUoT4W6yEXW6>~SzTi{FQgs^|Fx%CWw=TkwrDfluS1!s6cXZ1mbJ&z"
    b"(SvF~3`I$@W43}W!SG3u${i45rht~o;{v4~Su0OxA!j3nkH*;DFCEs661Jg*MD7H~f=uj-TBvdQzC#HK)XRgNsL}s3N|@$Yb{&ua"
    b"vYmOEulZC5$8ETeJY~kE<$68mA7C39D}f1I4>iBAdEi)esAo*bAN^H25t#I0KeP;2`aw&}8YsISY!#<JF02IMJstD_Q>HO5F87Mu"
    b"Dop@g2oD4Q?I`*D7@__~-L!$#)(v0ZC@vJBD4t>ASf5$DH**#GsC|L;LI(^DJLy;I&$H|MM#N8bu<c6F8&umT(4QX8&;cBbZqh-r"
    b"#YK!%&k>QSAn_;6FSNmAeW?TKwXZs06>HB^K4L1Ur7?KQ1ocNM_~0r$ms%*t^oG7;?MhW#CVxdc7Nj;K8vR8wDEbC`dwPIZfO4p%"
    b"47v~)5z$klbUCXPtfE|5J{^9}tQ{`WtAmAcq5IdBB?m#Jh@CKo0vUQEJsO8Iu>PZ1gJHz8ETL-fFflmo=lLR?@9Mf^6`T!rEsFJQ"
    b"Dx?T?eI4E?VLP+{K+VYRYFxP}hZYLEQYS4al}k@r7)oG4QGZa3^q(q$ZJ?_X%99cf9YnTdD<2IX=^%YDf3e3|<P<sEOu6pe0)l~t"
    b"O~&A&1otnl+H24)!;KtWxP<4H2(4b1JZw*@JucktU7uIkf=)wxKY0N*V7Xt0WqoVQZOC>q(2O+7q||Y-R2y9wRf~`*kyZGkhvh}b"
    b"vI@C*9ry>t3R8VY3bjF1gVQg?0~Tk)_N&b3(rMl3VB3{o4MChD6cEd8IFz6e_jqoT61HU{!>)s!1hGEeGQVpbfST)9I+&|xsKCk3"
    b"VEfrGlD?^+#t&9*jMUIJ&ateG6#xL-dV~F>86GFXHS=m}sG}t>7XUF`dM%r62V<AWy8JqI-{|?#zl?**4NQ$~k~8KIWj%{!@ugwy"
    b">bkWUP&tZ5<jMML7fw_q7mRI28n$JdOqKg)!(7+dwv6#J@9V=>)?r{>l=t<dE=vzLI@k^+7$G5iw>~UWqlXr%f{`O<JhVW6#6L=!"
    b"icg0QloXjmV+{3kCDbr%`ArGQN*a@sH65@r$X0hRi#tvo)Q~?elo}JBaV)_t0JR2Hk_5`HGVAc_Y&qOL$sm50+bS7&M2pIWATrFQ"
    b"FOzo-?kGTwjOiTn7Z74tifcQwrVC$YC7&n%z>?IwFN_^A1RIn#w)l?VMp`cHKXBs=GiMiIddW<8(sFIHX)!7UwJGZym$^?Ct+A#t"
    b")DNhcKh?u_C<3NMIRhG<%cT0Lh*L$oB6J!dL8MRLC(|-L7~eD7|L8j3=%J2V?42I0@>1G#(e7%<EHwmB@R1tQCp?Shx}xq*#wi@Q"
    b"yohM5u4<&T6_nr0+ebsNIb4I|Uv($~I3NZwGgH-EJj<W8K=Q$$^{72n_I9&mH7hQXw2SYm%xZY%G8MT+koLzK8Xed)63PwIdgz`="
    b"ZH|=5o(aXsY(Z6+tcWwsosmrIZnczP<av&2;5A9-=UUhfHFN?x)<>4*{f8F7%BS~QfPHl@=TEOVv_NG~>d~E9Ki2{_wrYWMh7G?r"
    b"uV6FCY%Q?rVY^m>@8QGoW(&FStPNHU)-n<cuvZ1Jlsp1deJ>K}Kuec`(REyf8$2&~=~=nfiAnu3qhC9ach<4@Lrh%`1?(9eC>scm"
    b"VVOR2`tlqGD;HKjI080nv?#|3XI|u}D6tqJx?w}ISQ2nYGDy96Hn3pi{dR-5g-i+7qp%ZqmrG)<&o!|PRb-ok^KaMLstPC->U&iv"
    b"x>m@}H<~i$p$OV4mQ40`uZWRFyi<hptUzj$jZtWmi3a=B__`i;A9hyeamn(5Mgq$45IjwwW<gF-VD2ybu$=au24##(J7Wa`+^B4K"
    b"Rd}}ytB_PUM~$%^-@0;3D)^E&HfsL7M)utbCaea^7B-FIAUEbFPnkwZhj9kzYjPO@SO$;CQgU5Id2Ul$2@|Ahe594H0uqfzN7%<p"
    b"3%k+5Hk4p<j$C<5X!EfWDjtjiw4d+DT?N3`jrFCLe?kRbX6z^9LId(~XrQ^*HE@(8tjyI}_X+f%$)|L{hG43k4Xd!_z`x2k3u|uJ"
    b"%T$+k1y)b@Sg;d9$k`S?I|7KJtcRVU?NDmZhR%tQt}0$hbDc|<LNq3=Km$<W@{x8Crl!&8h9kxJw8pDBuprSCpEUa>aensfKJ3;o"
    b"$!_J0jclxl6qhbZUOrdBcId$9yDA$;m&*T*20%22$*gwy3&=AIrs_W<f17UcU3{R^kF?Abek%UB68Et#4~aL+o8d0PUDHp-?AgTE"
    b"{C$CIp9nWbRbzR-%97YQ)hyD5Mq?}1UY_*nZ7Z$JW28@<XI)B?QAtvpEzmN>Ox9mnY##l%>gXrNx4sTDJ=QxLWNs*wPFA7T@`%e4"
    b"JUP4`iMg##y+#=h$RJ<?A1_D9Ki9x^r~oX0>~*8#u~flsbU<3?mP`>Hc=~~Q@z~DtMIE#}pM6viyYT?~=3iIA&Mz=}h!7g2#tq!T"
    b"zURP3bXjX>J_Zo<D?LOVv0Sn#?Q&9+LN3c|nZL{rf{6JnD_LXBL)J4nP!3H>;J+opVyD<+Nfb%tz-@HyzjoG|z0sVGtdZq;u6o;O"
    b">(A&_8H6{|P_`h=*PpjgPr^UqvUk<vG$0yo&$k;!b)$go&;USKI#bLqd_@B+e4M(6hXUBT64^aGiVt5@K%63xLw*G+vf=Q${CiwA"
    b"YVowvT{1wlWgu)Q$#kg`-AM?LUZhZlIIGfAm8|`8kX_o;sml8nI}k~2p)g{{7&V*`CN^E}+4hfF_|BNxY**1|yftMXbakqgRL74L"
    b"+grXw55MO#V2x1A=ov#Om**{Pwl`JzOURF~z~wxs+-4)a>B6q=RInX7fM_JbO5m4*{*4OCoWu_Kflk6$lSVc4tMcc$Tx#M6qiv6`"
    b"i+>bLcbFE#1$raaO)|-<h&@Bk!4@1aFR8!C!5jfsL*Xn_yf&)NXmD!e1`nHyU5tuEor&4*kE5U?7BO{p9vVOK40kD@tfcOwPz0Ov"
    b"V{;=_1ZJ_u$xW7eD7zWmL%s_`C5j!Qwbo{%qI#Uku@%WKm<@_J&e<JzWmPvi*bXIxQYpe_YovWe2{HOPR^L@X2(zytj0bntS5+`U"
    b"Vs;JGsJ~?a%<CH1{nc59Zvb~XYgs)zDvA*VL}PQVz=vKg!^g<bersU6FM}%sRf6e*CdBH;^Pd&Zy=&OnLxGJ}rnH<W5{IRT!^lxL"
    b"c6ydHn{AD*J-YO^`T2xKa5dq7OBh!{Vi{i{iYX5|;j?+U+_|s2Eo7aQo3mB=<XEm^_B%CfyB;!aHC=<fhowC^)KDR3danj%C_z8u"
    b"spq<DAwj-G;{a>TpDTgnGb~D=kE0*Yj?002q0^hzHt(AbvilHVN-ikJ1%D~16g?$)Y-rsB?W`&JmkROGx{rm%U%LY9>fq@LWTrf@"
    b"_|b!ao6*c&S3u$FZ+=7<-Prq?t+UmFbJU)}kF`BpwI1uR8So~IUJfW%F)m8JUpdRqBv&kvYWsq`xs0hlk36V{PYd9|C$^&23iHL4"
    b"Roy6IJG79PP7B7hxRm*Cw4hA0O%Hh20T$40v&5m)uj^m}pX@3Kbk^xCy{>|>Rr5eR6xZO0Wf+TCO9ud2D|4V=V2ghd@eoTfJh~B6"
    b"Ul|wOSR+t|c?m$JTRGG!lhGkcn@8<g$2A8a0<_GE&lB=(W7aJZ5I0*zs>>^d@jL)19j;%&s6?V9?nkpfMk6I)6P(_+`gw0iw>eZL"
    b"$PdfU7JfTs44M6S9z?*nZj`X?TJYd$<bsJomU)Vy1jftUqy%bOvb``_?V$t6H{b@erJwm@9h5#`qVIH|I}`$$$+kS*O=l{|%gy(u"
    b"g6cnP@8o^7i-slKI$S%3r|a^>MbTH{IJ^kciclqh`j6$3DkoM55xUQ|WY$C0u)wsK{_kL>jX`nOj^2%gm<PPEVR|lK(GBx1^h_&H"
    b"nNT0~2tMVJ{D@}_u4!5OIeEZ~K-(8!1bGH_Zxp$Gv6eAd$R&smhU{)NyG!G`(ZjYY0$N&@>?kU$dAV(dB3SU3-YY`pYP+U%dr!@2"
    b"^xznOV8tIO(s;b?S`YF&1GxRB2Ow*?PxV1lgG|BOt-A*Ery7F)aC64+UI4b(yMQ;g(jf7u{!1tECAgMZSZ6sX#nlx(H?Y*%w)g~C"
    b"YN(?xmJdNRomu1AIMf<g;ZPVK;i)fm_tYKbH<rJI$B`V7f0uC?I3TGcY@=aB+a^JC0CU}AD@)%PQlDl$-NmG6)Z{>X->*#SM)2*B"
    b"+_Pg^{-x9<pTCiOf!z$bVX{?}RK6^CnPCHZH&Cx%llmaU-j{-s{1q8Logn##46P5DBnVY*#Lo#6PZDHDwI^mB?aN)~OjpZGH_zG{"
    b"GGIo6+PbpG29{u(JlfATe69qkNJ4V&vJBio=T7I}0rxAT%U~c1>%bg?QAx*=aq4h}stRZKwGp%}W(qUb<P~;}lzs9gJPkc$FsRPO"
    b"tD5MY9yU`%0F_`Q_tAPi<w_BXz1-ny4n=rsrLYW7&ve&=9Gzp!U!i!@Khr}X#9#H$(8JULG&O*}47N3-qz}|kKFSLJWOmlr!+`q+"
    b"Rx1ZD4_S<UAMfYlpY0`n?Z~zdUHq5$+{o^rV!Z|yPq2@DnPA%&b}~71V2vwpRg<kbA#5sh%+72=XI(1`l5!pGFyDFmkr4sxWWWqQ"
    b"*^%fey{pDrO+j$J^{UboU-u^CigPWL(cwYP*L>WcioXr{Nxq|@mDfqL59N=<-k>ihbK0fXEvn#${@$0Rw_T<4fGffSj{cJHqsx4Z"
    b"7jkQJER9sYVdt<_%T802-)gUJpOkz>uVIB|xLi_e8}mH#6osIgL$XYS7C8FgN*)_EbwO0h2cBmCR%T=kb0$^*>5f%NSk*ByM#fl<"
    b"NPp9D!1cjpb50iMQ}i>a4<74kamD9ye%(xMZ3V)s&cIy>SD@rO1#G(p$cm_x>1$*cKF~lK)%2kO7O*^4i`vCk>?^Z?Za97-z8mKI"
    b"PJEW>&Uj>#z82P)#g&5cls<mE5c}AC%!Zqw+zR|99fE|U#8Uh$X8&4vPBVUQqUGzg$IwsVWSuQRijb5n`whT{6Kdj*4@`)>I(zuo"
    b"j04TcJe>osu`rmcu&Tx}Cr2M_3}0@*FvtkgxHk#Cz0E)|w^VvwSbw|hft+khWo=bbb|D_PoPfR)e>>!l<m;KN-xgASLH<6&0EhSq"
    b"rpt$%M|WQqf3DN)(kl|g$Cb79|B3VmSiwRmoksRzLAtmv(rmQ<X<0I@6aVZq5I%NMW=R>2L@FM!elXt8?sk?dWLpX#*RVKyol4f+"
    b"l;lqkpKkHSQ3g<_Kw|byH0F)dpAusrZaf;FxV}C%KJWw_6GvlypaKM7mpr+RPSadK&}E~KEWnf2xn5ln##hnuRfcz`fXy^OkDpz3"
    b"diT0OkMHD9bIofPA3#l2)Btbd*QM`MF1pKJD_M14>N}swJ{I5|X<b!Z4p}#45J(SQhq)2_eKTa%t3{~<CtzdXF#F3T+`+iHS=?n~"
    b"-!g!8{y$;VGP`gTbgGTVLVA#_Wj^Qkd{rhVtr75Gz~D$oxU<Fv5#6j*zerWzCIgGX^_Any`#@M4=V(D#pLyvf7ua6GZd?vI-wD4R"
    b"(q|UZS~OmkCvzixE3;ohbO;7??jKe^`?Ba$73PqfRANg@;Pjc~=iEGAiII-FH+UF5miaW0J`|v2MlZmN&5RgVZowFY!=)K91Kx9l"
    b"Ez9PZQq4=4UNGShOFSn>6fSrx-YYEV^PKwT8DP>G_lC>^qBEYE;ex`58*-|))(cjM;eCu;&jt`4G~SkhD;64BV58@h*3u)hc<Cx~"
    b"c--n>GbJdFu~oi?E$nMQacDsg_E_wFXo34tIar*5{D%@E08o}{LcIT(7CQT_RxK1Nyi>BhD*>8g5FxQ&D<OQ4*~L*g?+%hnsl=#~"
    b"^kKUHA=0cQ8xUi@%*c>B;}meP_<ptYjUqR|G>U2U0kn3hPC43OP%IyHL#Br0qgh&J+tlac)6PEXjl9}wo5vah!=fMhg$KadPK)|R"
    b"Y~BJSDx_IHFLouPV&u$fh~X)rk1%)EdKr%2$iAJz%e~mR=sGm~x%8>Wd0hSw9z%V^0kHa->~Y>+VWQhCYg}US&qUwXHSDny_$+D-"
    b"3bb_bDFI;<U4j6)MWEleFm<embICdaF6_(b$$H#2o+ks6=*sM#`hO9ue1a@?Ak=i!0!aJ_8qBvjeA1cA&S32f-ZIjA49Y9%jgNty"
    b"-Y5sAs+-84^O%&F6gYR9_DpimL#NV&{#bdaGUTQEmh6mGcd;K)8og7(W?EpmD{W~bk${f#N)4f&GpD;6fTAl*@~qXIAnK+C-9+Z5"
    b"Xq<eagDmfp799|H)5x1HKU9zzVPfS-PS-jpAHeeBD3G%n*Tx9w!N|mtjeJ;8NM$~}%5!DFS7rRvg0E(mQi>G)0Hx?2uM{g*IE;gS"
    b"xD##cI(1CKvYe8-Zl6YlptObJ-`N&qFpcFbL$w{Eb(W`D?+Yd0IpM`P7~>86VVns(HfF0zZ8~X>71Bu6$Jnzk2W#%+-`*4u6hg9Z"
    b"DZi!wTl)EEHOvL<Lw@TVP#;fU6`w1f3FpbCOnT^5){SGINk3qDR)_-s3}qvW<7}}An<*(K0yQbEv{wOCdzQo292e`QMS+TNN}xDG"
    b"%3+pN2RD@!STdNr|E93WS@sSln;jjCMS&EdIl&y(mPgU3GyZY5g+aL`h>cFre}#eGh!(kf<~)x@FxB9{eZ{FleUcUHT~*2NB;QQ*"
    b"WMp)DRIFpXkenqp>2Mjl<hp+qc&?J~g4bF&?soh8j|7ir{Pj+73~m<O<R)e0O|In*^}|}hzPG@5`l+~-ZZwsobtx-+lL3}~R~X+7"
    b"2qFkbZx!TT_1aV3_of-&_5;}Paw4Hj(E(Jrdq`biy0R@TMk6tkby<(I^1P*Ad{Q1T(G8NiM|gt|q`+w!Bpsmmp)B_XPngS?n0K~z"
    b"VqaLASPE-_MZYQ(+{wP}!b51rV`6A`aa*VKZuEr?=|R|+C+QF2nU*&Xl*i!MN5Y>BaYJ}Y-&6Z;mmQqMS7blHoEA0}XM0LJA}Ee`"
    b"7P?o$<Y>eC@wM?joG`=UtYf-1q{eit@l_j*j*IK^N1C9CC9Uo71dz5C{+<bB7KF`Q9rV+I{VTrP3t9PiN5Db0=Xd1(WYbE~OF1XD"
    b"AW?+#6=I@!oFTB5$g!VVQOLS(DcO8l3+d9HZd9=CI$)m^eGKwj?=Dr4SSkEo1-hK%<>sML6W{BtqUCXPhQcS}>xN9L_}zA;O%anx"
    b"Pql)0&3z#K2Yr?}isDp*2qE$KN&}2RI5W|#1Vg`R@nsYzt6l=zbwkLP7o4sKHkdH_sNA7|7F|Y`)4mO(48A<d_0hnWS$YD+I9rub"
    b"9{0$$5`qIavgK$yWcz!k1C6|U15!bx$(3${Fk!wqJ9G%pazE(XuH0L!G$6{nvZ@;mY`Y2)9HLf!Q&t{cQ~|(8qq%A`d75b;JF6z8"
    b"<J*2g0k9V?-*%Tj!F}?yh4VA{2Re8Un<T2<M!}M<?rOCZQj}H=1q2-8)v(DxHo3Dv=CW2mO`H{EV8Xbnm*fVrRt_<J_(P-Q8OE2Y"
    b">j}K}`zHjb)&og1KtLW<Kmycu&KpS(c*)X9-`ZJvhqIvHGxOgms>SMcWh^FPJDzf9`}CD5-H5#nxf5fOkVq_pF*kB=edbR*<c^LG"
    b"?>26;ugIO|u@{q@(ElrP@2+W7#gzo;io-}@3!;Vv3=bQk+n4*R*BzMXWK?vQgKLTDY%66F#=)q+*nH(KWSwX}vJS)guojBuWi1mO"
    b"1T$B<jgzrmfdgwJ=7bJ;C=TeB(%IJi$?X`dtO=SrFFl)P{J?tO$5I+#aR7wGzFn3EZsgvE;J{R^k6o6{+&7YM%-FrRp+j<;B~@nR"
    b"zAX5JAwA@lJ0%8rS@45`YDYW4i4>KUDEf;`#?xV@Uxyo8c6@xeAQrMOgYo2Yd9ASn00+z@{$mGy%<Lc@zPSkQG#_|sgIkfDCh2C*"
    b"+q!}dy`(V7Z$*?*lY7KAhN@iEGlS^;<Vb*$5Qd)!<l3h=J0V8P^*E@HKe2H$e4?o2iW%rm^6e0vwhG8`_=mqD`c@|L=^=Tt+S@31"
    b"eNFHw>^$W5@{F~<EcZU<If~v9jC&y*W=Nmy#VoT@$f;zJNrV>xa|J}7qAOi~@!AKmH#@L@gZMct92R&{quJ0&9xdBUEu`qQ0aOgh"
    b"FYDXcaTx(28`*q1e72nXIq$ENXmlY1?yoDsApLgOx0(6T=8+RAY<c9RjRG$YvFN1}x)XfcC5Nb0`Hw7yZq=pa@IR+#$u~bUZXA-E"
    b"DtCI0^pWHz_xmDw2+I(%@yIgN_JQF2!<mCU7RsQh8FYs8$-y=t7YGId$em}m&ug(zff2b!MFioJd_J+B2d)>N4R)#1Synn7BAc37"
    b"Ru_)`PhgU#L3<<h&+{zo9&$<kL?=$_t0&<wTsngTaRWM|@03rc4#^{d2He<wonZiM#Y6yOsB3qZk&o2lRo~=J_U#Z}{sRhixp}|F"
    b"?z`-%)xl%6%g!8=HSqkLe;>jJ`0Ysu-)Jzdq>lr^@Fsn*oMl3nBYc6X5%!l$;Xgv1q*37p%O`Wmcx6U!^dPG}Xvch%V{y!DSb-93"
    b"EtQR^TsC=eZ|wYGd#2)|7*?Oez#1$=ta0BJT5!=Fa<gnCJ`?DOhOzB)t&APp>eZv(kPX&4kcE_STpb{jjq!;FU5B$=xi1q}dSx*_"
    b"xESJ^8UU+jf6t{oeJ=fG;_J*d(7}51yiRZr@ok=95}yfsfTned*LLx(SDLx|{82Bv6yNm`KD~)g9F)^M4P(TA(457Um2XJjKOS1y"
    b"sSMcfVrzS&5egLs!Pvh8@2GNuSAa}~)!*z0l=PRT)U7oQ|3_rD8uE>mA_fvg<rbs#K`w2RLj;AS`lZb)JhBcRm|c_%Q}p3yU<!DL"
    b"3u8(~S;INW$i4@|Bxd6pT)2v17i?gxz$d1qpJ5Dq7wcd!rW^UULjjGcq(p4I4jG*aaPH_-ObP&9Hf?V(>2(9PWaMGxIGP_x-=3xS"
    b"%i0EGRy2quo4;R`eUvBnJzD$1_y{u?J!$|0R46K}I4=JA3SO73C=Ncr=IUj*-4zoT1607-(1=i1W*kNO6$%e`gc8NuHUZj^)@lm#"
    b"Z2DGhk8guUv_6>GJ}P=l=0%3$hNm*p#+2TC6H5j=)KAK=Ld#R+plpY&0&tr^57+8S0;!8d%DTMlZj`VcTIj`^L7T3FwzMD)EkMe7"
    b"^q@@(ERL!cHUZd}!unkctg+0jFo7=i6D>rBDD$L+!gK)r*Ev-y*4%)jIj(chhZ1s2AI?4P5flTFA+sgcf)OyVNoGuU4{pHxas)+("
    b"878V0-2czryX?raGg*4?@{facc)!$KFQBQ=0|{NTg1Uk3iO|ry%RY0`Gf4MH_sEEm(5S9D=j@#sW<eV5vTUvM(}m6}Vs^05!d09X"
    b"U=y=%ed2V*ckBBSoHNtSwteZT&FcUe;%iAW5D3)e0J?-DNN;^?I|h^x9snU7`GK5pmV_XjQYn#zW8cviP^xc55!jU_3Q}^F_C7mh"
    b"7tS!<8)6MChFM1_^~@UyNu%)W4W;_!%V+W9`G;@5pxdH@woTIJS6^7WV|s@#eB;3jlU3>odI|hk7$5zaC-N%<LEI_P9aQ0<U*L11"
    b"4Vt~uVph2afavZ*2!IVXO0W>>*{+%5wOIUe0MHDelj;t9M6_UNaF3B)D+!K4X5bHKp6B!$^&jO!BJpR5y#HoKnDR{Si<C-40!iKo"
    b"WF#$!B>?@eY2kpCSB2QXtQ-#eyi&155_4bA1}#@kFx?B{-5RzzEUXP@UO>TdOuq2~vI%mIc(2&tcs^r6OG@57xx^ZKUOK_S1kxra"
    b"c=}}$d#6-feL$pFmPfnPRow^n<%V$QL@xvZxh{n)7>OljP%y4qc9oH`zSYvqs{7j5)pw^VY%t&OHU!3EaJ{V~M}#EMqaZ)r3E$v7"
    b"rkz3?tCcz5+Q#ql<;12y#n7uEM)pmSQDvaf<k8_N+_|N!e7W*317ra(fX<JkWUw`btyzlx)zavbuds%-^6qEr!V9Lmfiq~myl;7J"
    b"gmy1LZqUk)7kHN;bw_=5YVLL?fSy;k+71za;RHa@b#_7`+VS+Jd3_UD6a}mJpe>t{-3Kwestk8R7La;O$=GV4YUP>CPU-ck{QGwE"
    b"aIqiI8r6-hr-w^Q5_uJB+E!%Yj&Q46sTpZ?^e9}CGCfpXvPvKr=flO$gc6Ylg)<IL6@#!gOEgr}y}F|dN69x<0a!<nKgEN>HdX<Q"
    b"zs#PkqKcJ}!>t`q_U)1m*G>-Dg(r-<0&Yt!TYzV;lk&|K$h{6dt<4osB_?f|$7w!-Ct&+!1@r;VDEi+$0g}|V#S?{efYfMK<f5<y"
    b"u!bY*`kif#SZNENHI5Wsr%Z~#l;y2J`IT{{yw?)F>=le<J6v+JpeIK1{Pb`&r#*UaHCK`wzO-&zh2=-$S<Aa5fz$lRa~wI9aR~y6"
    b"-Vpn00ComJl0@uHhs1U0fAIvrJoZ2;*sccGsk|X^N?aM90ps;hJ}(SUAOa=2pNw4eK>cpL8Rln6GZ?>yWzIURmpmuiXX`WXA)CX~"
    b";#{|#MaoS~a|hC$S|8HTG~BHR4wdH)3dUC*IL8BjRyY3Dc4yjISfu)ty9I-1lE;KQ!6II^S};i_;O-__4MNhQK%TR0w8V;2RViYL"
    b"DUI89@F-wQGR<DMs5th9LQ$f(S<pyz5Mh;rk<JvkNVQ*FDeT*5-|=FxuJ$AA$88Dp#j5g7&dqw>6{*x7epx+bA3}n<Z>Q1e!gRCQ"
    b"?jg95*Pq8~Wk27HM?q@zEjHtA+r*W0?lB>QFkb$QXIB=Ys_@EqPvarZ#w)GQ48pDo$dbeR@FAVqo?eZKUFSTPlT6^<I2Ks&0h~;a"
    b"5ool$g*RWlLg!S6gXNToG9mZ{KS1W90o9TEdd;a)=Dq>q9eHYm%|L!VxF0!Bq0KE(<P;mUZe&GD&1}ayEcj`bOhESbrJJBESf%X{"
    b"fQAB;Hh)aBbIwjLTw*6X@|n^35~ZNGAon@zW?i|$Y`%ygsgxib`*{`9>b^+Ljdnf0NbHKyUGXfPPKX8dgold@g_)vL>0dnoW@!jU"
    b"c27_^KW1q=aYJU78q^Jb9iVS+i221BFpZ{rwpx;VM26vCW6r?hf;>7>GthOr$;}Bk(;~W>LOV^aobEa|&^nB8Y)-2fspRKQ$t?$E"
    b"YKFg!Cb(BPQ$~<xraa`k$TXG6FaspsZqFDLIE^e*Zy`oCPYT~0c8Ik$FThPoWgX_hpga@s$;vYUh<8<1Wzv*N_NS-pcTbq^3P>sF"
    b"O1kK6X(z6LL~IEBsVkU!5_`b#<f*y8IResIM92c#M)h|`03P3WtTso0DNx|TbZRmR9zaO&!-7TZerT`AS$xNu!w)JcGu048At>5|"
    b"3AJ*<^zuLzdyDj-An4UJ{JZmD#!g3O=!ZNstJ>?TrEAdWvsN_rU}+~pD<KC=K?Qk#F?Z@i3Au&cCXiSj2+TlaBM{5-f6QZejl834"
    b"gQrm0Zlu1Kh#GdnguU|gEOnB$mV5w$pz8TTtNY3eW^+Sfc^LqVqE}aPJ#_<~7;P+dL-2AMrDXI$N$MwDDDuWuml@gQAKU7$oIoYr"
    b"Yfp7TM5qff+v#yhtXnDvn<;5&v~(YY{91fwV?y_k{6WIxX*y&ETpo57&no^cy3XxvNwOj@1j)_m*^+Bg&@of(MyP*QvLYp;mDF#C"
    b"=EIQ2G*bbLMxKCb!wmG5a|pSSRlP$rdj^LTgn-(iLR7DNQOpCm-4AqNCd1a9cMoj=&JVC8QMPGK)ZBWykjQ3pHlH4@-`!xkA8eE>"
    b"5p;(kE?w5m5yYd?J5cHficZ+a`1fT-Lf{37-5^>rg@pgz33TP$j}urHk;nwpVcL6+DCT*#*G+A1sb@AHq?c<loe;gzTV>IzP+%r>"
    b"<w+$0iUA@j{{Uc3S4RtkB7h2@hNnj>@cHCvgn89e^+sBs1XWgIG(HB25yyB9D~46LS#HZXq6<ZoCQBZ$@y;TMgoZX{&=2dE7JbGL"
    b"T6ex=Y-}Ebl0sG`w|S-*NTy2C{fe-nW-B6i&7L;5u6$uOXTWhQRmB5}!MFeyH(yAdo=1;QeIbPw?12y9`}6w0dV+8W6|>G7{7&Tk"
    b"!WA?;T%26Njw9K-ZBs8HAYW8iw1kF!rLaj%GIM#AhmGbuJT?`~61_FQZIr<@o9HwJm@@9>VJf5t<%mn?Q49`(#G<CW_K5h{L*a;$"
    b"g+=$G_k0qk!U8Lk10>m5tn-*r>Jj;2fDe_L!;Z48Z0SEZyZ&M-0su$%6obIc0&CIl1!cxrL(4lApp_S(t~y0}>cDuN^&_slU^X|%"
    b"pVEE=ba=t%a^eRMIcv`<@dGG#cy&n-SreUF>G(nZ2h0oznO1vK=7l4eAb9)a2zuvbn|<XnZ)$m6%GUjzHKExY@e;Z2J93?Eed??X"
    b"f>+Kf`>l`;RRy#&!@N0bEOa!X8keu;^oW6C4%n}fS5k2ivDfZlr8`OOlSW5JUY&}^b%z@s&SmH<VUgQWxP*w&4se5a%AZtG73s+`"
    b"J5Dx^b+DvFNER{=NjPktM$d)?Ju)=Xrll3_wS+IOoH3eRxxsWlgrb;xkli7-6E_reXZwXvH?R-JXJ@u#=M@H=&?5SJN+RM@xbOnf"
    b"Rdw<L{|vHy>L%iZ!k&rAVR;g}6Z|XvthAH81kjA+n(W3_0FP15JFD}NL94{)yDK-K9N0^xxfM>2SXN#l&m~28?7(l>*dKDR&h+##"
    b"O1%>xH3B1&9gCS$IgL7nk^@kYyMC`}M@D&2M%@X6QcxD1@$NKeQov$s^q<$2baE^H%qvm70tDpoO2M5qz^<$}-Fy^R6><gJKs&Ra"
    b"W7IPxwV&>;)o#0-vw1;e^FV{Mk&rSb=jR@fbDi_#0jng~w55(?e7yZw)x)|2?5kx71-dI`gfgq}dm`)#2;al`2DG!?0=i3<M=)V}"
    b"aH?*QbgnPOuLm1t(xKvj#gcL<=G<>1NR1>JgB%4mzVgg!?x=LLuDrE}ACG`(n&Xf0PC-YKx!M?dz)ByLQdz>iovI|%U#$X-%ewB("
    b"HXInL(|*^5;ig*-VqENq+1GS#xF4PG$#BP~p8@$8E{UJhWq&^sw^ye7aANvQ$Za;;<zal3rOf!n_Kg~LZ_2~#QgmHQqA}ONBY+Z_"
    b"C(3Prv+Z_ZLKIp|Wc}!LKpl0$C7};F!ffjbD^cFID4BDA#pQB9vnAg*+fFmAR*CVNuJe)=?1Y18xDVYJc6sS2S3lsk-g2{o=A&tv"
    b")}VpN&Ro{_Vj(_ibP?V8Il3^~>{dsWqs=+nQ?v7)cW-8Aj+bA}Hr?(FwbLVvl<CB5TgNW=kJ<5Hw%P1vuy58Eez!ZkBnjF&SR?@v"
    b"oHIMkkug}2CoVXRN#Kd@cCg^pC4e@6%33L}bCv`JteV`d7*{cR1b@L~Nuc!uUL=*2lq_{)0SdEtG&KDQMNyEuX^eYa*rcJhxot~n"
    b"+l=gagR+g0mM9nhb1#sUY|E2tRx%d~eEDGc43d0hv*|`BLU7rrUCynhMzWLDS=S*JtIaSQyu$-r(Jxk~#cH=&ZPaW>H_N2kW^W;A"
    b"=Qj_4%_MCI(AoouN9aA$&edee`P;csW&Gw9`f`e)gc{yftx7jMq_+#TfY(l64f1>Ys~%O5npNp4A=pp#E#D2CzXW~+rFOmmYLyX_"
    b"NrZi7C9@2ql0<Dr=;%sMEcg{BAPZBtiOXm#O3Kq<(LFmwS9Y6jxEzvAKESTLg~M)b06*Iej5@D&o6T^*1}g9D+P-Ccuv{|2)(_ck"
    b"xugn<<wi{hoX>|Xr>4I|wRfU(?V~k`IkdLq0h60m$gLZ%EfkRVrh@Po)29Y5;ZF~dWE*HlaF3Md-mk#+f`}XoeQi`(QoSLZLve4~"
    b"ED9obF{7rGXz@|j+cA%qOYn%cJFmb>5zz;!qdkoJDq{kD0OwV=2IHlq7&WbgAdQ6>f6BOVWw{xq12j@e=+@3GPpS*`Y`H^~>QNUA"
    b"_GURe)qdNXuCEQJy<lg<5ipwR5sX@{0Qg63?#%KKUTYn1Epx~G7H-iDaY2Kl2>KKSU6gF^5x2;>rwQj-@i|R~fL+M*4ZBHE)NNe1"
    b"w&<7u10ASf=Jn!9*0FW((NE}a0<i;`!|JzdW0LAr;TI5A=iEiNAOJ7uH8q=I4yu61LWUxbxk?h~qRJwm4xj9bTj)pV!fw+Imk%2>"
    b"%(b=*`-kE3CHEJ(8%|XhA0dRfmAe^Up-?JR6z;X*j7-Lj9EP+0y@=3Zx%`j(7x}{5(ehBzOGdISBLd>i%nWrRtytN>XQ&{@O2xTu"
    b"W<*s!W>5*FbV^ymfLGExq^#I4qXWPAGJwIQ$JTca*l4QY4N;yhGk;tGHLI;kZFUTVA3MH}p^2euNr=JhO_{1PCN(I=WhwC$QB#!="
    b"yR7t1%p%VY(1ppS+e|A_z99*JYaOxK%wWQ{XPeP;r_`E-XUuLjRfgG-&L>tQMCK-|*+VjZp@PS3I2trrYDcqQEk5KOjUEeFDOL)K"
    b"m!#5br-m63<6&qPZnJKJkBE%_Qaj~PqV2`pL@rB1eQLdmQi@QDB8k~!FYmYK`YRpI)F)CVWAa$ki}y<!dbwVpIVtQcj+a3z+lEwc"
    b"o+);f?LVCe;|5>O=5kk7nvcvhi=E~JLuXB!w@n=^b(^kBfMZ03B;`eFbngNf0+MLI0SE5r5lcLBG_@exIPE7wrvxbp9A*#J*%s$D"
    b"$)N*q|A85>l2-!{VgBIbG}wo`h>JvC`S^Lj+^$%K@GFqT;kwS$iQeEm{<aQ8eYk%{F3dEuokp&BddE=tGG`t4+0>mh<Bq9jUc-Oa"
    b"*e#mut!D&m8*Hy>TeQfwC@&qNdz_GPJDSKDqqkZq^G}aT)4_rQi9o!^b*aBL^w+^`_2w4sCup`L)pK(@Up{GrV?XO^!cOorXdw}d"
    b"qnGB(jzB<*yr9<Q=aVAEbvicrUZ0dJE6qn{n#E4@fuUxZ0=;Q!XDf6ahGd~2gJqi^0z4Ov4H#c73XS)GB0yPC&8r{}PEQDQxPYd3"
    b"I-NWCj@}jP<#F^s$rBanSCtHH+Fb-R4G}JkLra<_k34<Go&~eo1q|^p3Som<@|^s}>A0}a%qE)8Y&4UR=5JP-x6Ry6#?FVLT^Wg2"
    b"(6C6dDQPsSy8#xth~Dr&w~|>d1js*1%rhW7ntqKrakPih!lNez2sw|i469l}i!?6V7vca!)RSuRE!YdMv|LhhwK4E#Up|NBPdbuM"
    b"f9O#EdMqxCGhedKe8D{PwtZXPQ3vdYk-A5~T&jHZ2-%R7WH?BgEXU#&kvGvKvCjc5-dWDZ*u6!o1SIQ!laJ1ZJHzvy%1L1bcE6Ps"
    b"Ia}m{R4H~`IHcW`ok|LYehpL5b<A>r0|tr%Fiy8m!=-iROXis`*k|50a0?Hke~aWC&Ed!>!_sGzf2=ek8B0Qzd<!}Oa=*%32sc<h"
    b"qrc1ED+0W7*A6ZVz|IPLbNh(Dz^CU|X5q3a3bqrTOxPGQR4qM#g8%jm0{x0WMUTt1YTq~!7uK0CnP<LWpLyHB!7ti%+$iBokoc0&"
    b"0G9AZiUU^wYyVQ2-)qD=;;E$T9z68fkTy&GgpRl4^pY_x5S7e=K7h@!1I52+u)}QG$5g#?;WQ_v-MzT2qI=(V3L%&XxL60#V9@1@"
    b"KKRwKxG>SoHk!|jG?SI)Z)Tde?d+%p)FQoxM0y#}-6;Jc%h)XPS*8j90LZ;Q7*#UnSXqTE{`6o->h6g@;V_kzd&rPdVxt`-nW(r#"
    b"-Es~~s8I4usrC;_pOro<82UbGOiJZMGPGuxKvzqu>5VgSVV(JsdFBiDnYRrbl(C(N2$Y+r&&tLgEmCy9<OA0Y5`A-K!w{h`G|UH5"
    b"=rQ}xEZ!IJ(d#qEhA`s5^6R>_U>;ex$!^KjboVc^cy`$OuTjErPzY%E7!7OKjn?Fn%@AJ4`zPYcI`bv-%opr4ZyUI!6QlcCLH0RS"
    b"oKbm5Ku)mAdhksdg43IDU#f2Ec<qy&74pa+RJf5+KIp8dWMpGCXY_Ev;1H{*<mWRXkxL#mbj#PDB1IP{(mFH}*uapF1>eAOCXz#C"
    b">A-UL+nKnq&V0!{^9B3N+XfC+;IxT&Qsy%Gs&wjOmJ=31`vZ&6mf1~sE}$qK!5~g?T6IXYalmDQ5ANVI3SP(DK989jdY=xi%e)*3"
    b"&mI+nj6;!@kQSi>PzI=lf7Rl;n-3=d6b5hPm{-=BFPUe)V4r#0z%5Mt$R}F)d~CBPls%Z)%1LB96BIZa!tHKb)48U)!w%HkX`Ts%"
    b"OXfj!2SN^%+!1?sdj-alqa;Z16~yIKz$^&}<KTQaK_k$1JC>^flySY&dMYZUZT5{?^vXK(CG*S|>@#m0xY40()XyxzN<4zX5z0+#"
    b"+1+GSBkG30KX+Jr!2~5lr0AuchKN$-oOz_?!=aI*>q(hBsY5(?dp-N5VS)KWtrlw{+pPy@N#5t18*JKuE}%>D>xwB<jX~mnxqle0"
    b"tTSIS&wRl?^R|JT-rSCDEh>rWIZ!AcWRy19Oh(=Ym8*0=M4%vu7A)!NX@1F^CqbU+(;)#9H=wsvlu2q776AKrgqKrMU<{Uzd(6lS"
    b"{e9Fq;(#F$RkJ_PCuPk7+ZzwZm38Jz=9w?pXWlk&uzPR01l2UWOmfIQ+j5``Ed%}p9d*4;E9jI)E5IjS;~D4<hFYj!;Qt5*pH)aR"
    b"tGuoK8bXx??}%U3d8G!D+)U~;f9S?k7FFTBC_j`O>|?Gflgh^k8qL3PBrdEoUoy{p!9Mf0fm@&$9n47e1Yf#q5KXe+=t-qqP!zrQ"
    b"x6eeds(jvb6Y|7s#Y#0+l?(SEo93G?PzD(ByD}x(3UC<NB~}+$SK;!E2Lg6zA*dJK08b@Fv9)#>eHD2EQu1$<p;y+KFPUe)V4r#0"
    b"z`@_XH6~EBFA$m`004q0=@ty4w-IgUTg%OK%H*X<)s<tyy}h6CYC(Zl4;$y`Cc(HOm!R!5Vk{`en3kHmD2SbXjl*57L}xa$?O2V*"
    b"ir~v($^mm68+mV>hYRb>m&`L?u+O}0;10IYAqR`ba<TzE0}QI{hRTBl&I{?c@=v@MATmOQ&Z0GDPY(q8(=b8g!v|&Gh1IFNa~VTN"
    b"6yfG*ORh!{r(0x4zt@VKPp)AnF!zk`@=A&B5P4=G8QwS$7uK0CnP<LWpLyHB!O6c3IikiWz%>%ZB%g#H4ssfpiBa0R7a$^fD^39y"
    b";q<|vpNpt!iuvd;Ro{_JYcPwm`X@yYJD5wg5wo`1<;<?(5Z)pA2*@}OzJQH{VCBsWux{^~qPNb&m38Jz=9w?pXWlk&OComErcwv%"
    b"^T*~&W_;Gz`e1P%Vw`pxXC+b5N%bnpD3hAAQxPOJh7m<_r$ZKOB^X1{yl>)`0&84VeB^Q}bWQ*t+aav79a&l(yu2{A08?q}ns$JD"
    b"302cKPQ`_F=1b<8FW6_^HgHQLI`^-KeNeI!cD)rZ3M(Fj5pZ%k>)btzrX<bahHW`zW$6h3xmR4&%R4)f1UXcEQ(uWFkOkPxMt53%"
    b"4AM{F)DLS$Xx1XE6YAjaDIiUya9V4P%7%7uZ?v+ntTSIS&wRl?^R|IonArQ4$cLgP#YBh3C_`6?PLd*(1llg#Z%Rak6Tr%E(;21!"
    b"!89q$5z1EXGnWpMt`$&d3S(IYB4SeXn9ytu(+*leai9ecH^vNP#(R;JJP+>UZH&jbe{ES+_{7%bw%<?3g_UMD^Fu4mWai(jG;f>P"
    b"B{dX^*)rt}R0^;?$q(TPl_SA&9IKMIBsEkaNb!N?L}_7L@<ecq<f`gAG;+K1XBA7SscRjp>{<nR7#&(-ad|mw5QrAo#UHGYg~fGp"
    b"htbL%dn178*~0{{I}aNX%&n|1%XeAt9+E3_&1~<-=9<Y~^O3>k$zpTU<n6%hoz6z0v}pzv#H|p`V<jM37|Ym;yd6{+q$qi~BuQuJ"
    b"14zDDk8^<6AM!3PC_<DMrHBJj)>C}AY~W~=L<las$@T&h43rK?1sJq+XD@1{AJPczNwvOIKyA|kp3V(|JK$XL=<S1ZVXm3&HJ=)6"
    b"CW}8Z*gRQ$)8L`7vh_HW=+VPXL*eFFgp!gaL17<Stg+k#U!Z-$ZZBdwr$tOry|Mu7Etf^Azh!nLf1j;ysSJk<ZH3jB@)~?STX)l;"
    b"k;o00Rzf5S$YJ$ifCwlL(!``&cyR7!X!z%4BjggcO_lqx=E7Vv+xxM(X0q3OWUzU%*!Xv1&E71fDHfRWE3*QGhiE>-W{oBu3$izx"
    b"r4k#Hw<wl`c3S0Bc0JK-lz8?4*Szd91C~TR40K3`upx&~6McMWd!}^(xLG96bV%{BdK?!YLgVM`DF390hx{a0mVxR-@aJGqlYB$p"
    b"O?UUyTv=;obIqsrn#tf#>@`mY-?Vqg>vSzl3slI<iI4Qp=mg8J%_xWE1ia_wIxHMYDEY!`6VB#TrD^1)c+{=xSXVL^$?Gx<f0^vN"
    b"<C;|NC@|J!cW(|fxmDnCk}t5by^Ne1qKn+}v4Ei)-E<it<(v4c93)DN#2{rax6jOly=FG}V|&eHu=&Vh^JKEQYx52c)T~Ce3?ug?"
    b"`79L@;=TovEjYttxLU;Dj*QAJiG$LKAeJ7P#_?pB1<w=flZyi*oar^@+W$+9;7c-yB(L&R(}AIu(?wLL{#)J0ho=eJnf=h2f@Yk>"
    b"uo{<arYVn?eJjXZSZii;&8PO7$>2}yHBSb=6J&fG$&94D5rsf60Wq;Tjam)l;6-Y6U+*GGc{`aBNW42$z=rfhwRsXNc_uD0%y<yO"
    b"dxQyw{0o#|+|-D0M4i_hVY-eW|4~`?hwDZNZ%9mb|Iy{h&~QJ>O!*Nl$~!@>t-D=WUzuuVTR$|_OtzX2j5SZz8uw0xJ({&%URmV)"
    b"VBeqzqp}E|fs{OT%$mymf~jP9r*ooXbQYv5um;`CgwGrVZ(NB<$R)wj_9)4HD;nfb$O5l0)nBwux1lGREe9`F=yBc9(^DNH*!$uJ"
    b"&2{skfr*sPxN)~1r7L^QY_R#*Vl$cik;Uf8WcS9C6gv_%DSWC0#Te3f%rU`n=`zPhUd7wVubgP85z7x!a^2nv3`Qj*OG&9mb!B7z"
    b"z#y-Hg@^I9ODYu*BtXYOMKh;!1F;Rvzw-M^TbKVDm<NXmgBb$tT9_4y$MXQr(VX|%y?5#M+jM2InN9xOVl$a+KC{_88Ex)by#<}o"
    b"`c0nZfz$vTkxXOHlFy^ZS!;mB=I-ICy3e6=^;05xw(kPUzE&dhqqbE{2&xF=%b{g;eQJu@0mQ^m+j$q}mJek5MWr!xqj?bwLoKbr"
    b"dEdV;_$cHB*tFuLq*xxRjL@~$Uvu~DTp4U;i_OO-o5|+SOg2w8`!^1b(*+qh9H@-6U@5iH*vqx$%B-^db3HkNonB?nONjpTsDS5D"
    b"(ne^d*y4@rt*fN+&=mBMsYGC@1+`2F5H-(|!dZ6*qwb9%akWJ2pt>~T&^jDfVc4ovMlt*4eJVxqybrgu*nc}K7Z#h@<j*ZOlgZ{Y"
    b"o6VEa=C0M-aj~NvjDi-NqVj2Bp7L^nm@T3C4gmNKJR1zRPXD%#XS0_YRX<iaB7&0p+U0;NZ4y|z0U1VOu6pG_Xs9?%<av_pG45ge"
    b"D=M$x0!Nj<D*sBQVY(-!<bj7Sz_t|JEN>1EXbM{A_`9d)%3?E{Y(BTyOh$iZvw1T5rp-g7FLgR#<`8n0;VXxrnkWhGDyf#KySLmg"
    b"RcOw%mdVS`j*Yy^sHB7d@3CPPzOJI_TB38R#gN8C1x_aP7xE)643@|g@kJ2h2^Mil9njf@(rw%**nSwddaFAQ6X849Kj?W1YK-yr"
    b"!MU*6%tn8~W-}RWKD63AnQiXc-2>0)4Xfs?MGc9qG~}M-|7X-DH5_1Go9~xZP2OI%{c7^3pa51%RINnPMu=4Fn$JfRenAV{UIMTI"
    b"pn}U*bq*&0nxqy1xx&QSB1(U4aU}CKmCx&r<SJ)`jv%+o^XXy5pN^Ng{bpSmYi4WBr{<c;-cQUmPxij?SozM`Dt|`KxUQ4?s00a!"
    b"ECk7>P}6EawC@09*lC0DG%G~&?6ef+$&sJzDE$(*aPc1uSsA&cPPEljbv{b2g({z71?DLzfM%8&mAZ84&q|75C64-Bhi*<lwXq^a"
    b"YW$3jR7FB4svC@fH;>Gv#b!3yd~UOujQ-4K^JMf*n|FM+ZV6Y&{N&@*$c$V52ig&s^U?B_$MGH>mvTN*BtqhT)-Xlc4)zLVPew1y"
    b"F66`kJtvz3ke(j1k(VnvKqboNxss~#$C=GR{tWNx;z2l?Ro$+85H4N5V<*X#pR*eT<UtZWyuW>BF03`Pxu05VCUeb4_L?VyjejS#"
    b">404w^aCDb`L)8+#1n<aV$emP;%+9z9$<y0ayf@~dS)tw2o3#dapDRn6@w+nfmE$M^XK@|hwzX|g7leA41lqKbP~12GUrG3HlSUf"
    b"2fZsqfiO);_0Z;?jaI(!L7V&M<-$@kn`%C^)lA0z-B$BttbZqu+1tY~n`Mi3FHk>?VpM&e&n+K3r`vf9eFb#sT5;}l?pskN4G=Em"
    b"mLB8)Yv)3qZrTuW*KUAQ2a=5JDH7pqpKGXwk~di<C8RDfEsm5B?I4yLSz!V>RJPu0aeg^BMaOtq$#L(VoGYu%Y_|D=-DWcUQ@hQR"
    b";dkvG!mgV}HOW;)f0r3NQlhFLh^UQ)?XUe4?(8Fbiaj7X4Fc&CPs)t}d4X;VDp$(0u#7}9$eu!i)l18kip1-t`Uej-TH1uxLAyr2"
    b"I&cb*jw~@dMFf`XV9jO`2A*rFR35Fwx!1>+3R?Eze7JpdE(|ua#h)8&CX3BSCYvXl&0V8=^x6BwRA>cMbV3OTR!-+5GkbWzl6Uv`"
    b"7R6RZ6B09FoIE=@4hi+F%Bv3X-X&IY%@D(it>28slm<V>TG6?k4h^p}g{J)L1!<Dd{f3fwJn|CdD^>D>97m@Hg30^b2A3w9*+%o3"
    b"k!G^e{LM`Bww*)KcOz<bsga&T<VAl*$|FtmIU(|3rF-yT7E*M#*6!uv0q9ZD1x2O=wLRMwCj7vLH*5_M(QJRE1gJi|ldO^IW6Jdk"
    b"^LT_jVJ0zXOD(@oVkIA{?Xg+HrM&Fu2bws`EhFd`s@M&VE8RXS7Z#h@Wb?VrW-|ISo6VEa>7Ayq8%<$}nG!D1QUC(N1S;qcq+x?@"
    b"M5eO3mC<;5>u`;Nem^}sa2PgKO^-^5AJcm4szf%{KE_rab1^uM*|kxn$LZ|IQ?IxV^memfHpN<I3{!31C2BF09h(UK_;PZ5qUHch"
    b"cl+R6m}_QxKQ`A)_L`3jHcu9t@D8k|jy-7PdLWNOEgl(Vc`RdcDs8RwK=)uZ8_^%XvYg1$Y8_b+%?7uV4s;&~Wh%Y38}E5T6(P`Z"
    b"SXSCl*$iG6@7CXdCM`(GArf7yD%-aOZX_;~i!LAc{wDOLb>>UvnJ?I9-ZrpDlD*3t3Jt<-;#r!6lal3GN@#Y%DPPO&6(;#0rB#HQ"
    b"TncB6Pq|Al+;Us8Dt0Xt4^o~=P-f$DY=)`iCO?%lpQX;}bf|EUeB2t>GPq^=Zz}FG#w=1yz`VKKJ~1)ES#fwoemfo)R+`z&53Mwl"
    b"nSZm=ylv(X?cSO#DwfIulO*a)G{gcqAE=BMXnE3I#y0euix`sFeL9=wHp;82)YE8d#j;kBawXXPp`X3o3ptvgNXX*6YMPd1RUtC1"
    b"P}I%R70;597rI|VS4Q4a)i+D)34uD|$n*Ql3Ar-U%yxcirkU*go0;ZqJNNAq%}12HkRKipHH(G4X_RgVgTaQ&Y-Bqg)QRZc=5Pvl"
    b"rPl<&Pb#VnB43wL2ZTgSHtJ5q?JP5ST9zs>6w928pcv_>Fu8<&{cUo!0zYkp;HGj|A?eIvNk!->5v*OieM&B@HM6-NTWcnB%_sJn"
    b"CxgvRi-$)0)=z=KG$qNkGMPO4^bG|S$weBh67FU{B{JL&x_whm6A|Env~CgtRQfaL4_l?SPn(K&>n`*jeJHq)%GNlVPK?A>*!ARc"
    b"N)FbREKGhK60&vl(-RVju<I4ol9(rpC=#JeBBjRdBXeP{ne8>78*C<vKQY)mSzO=AR7M{+!&2=CovdCWngYbnsh}joc6S#D;}gvn"
    b"d7i6$($hSJ=uNApu!_U#?%I>8yvc#2zYVS8U}<i;tjg*E;>79P6safl#ia3X*X3uFJ__Tuu_@Tt0kJe2l@Ke<oj6aCppTj>xBLHB"
    b"R-4&u^9{SrWcY`6n<vBX+Px(*9q<d+Sk}!bkT7tf(I`aOuZm+Bliof-1$NvDCFOb5T=hChjE5V~K!LG*Uak#YruY-PQ7Mw#Q88pL"
    b"Pc5(lvR!g7Iz@;juje&DeOJfd5ib&)fx<s>o(GNcZOCPg>2W*gT-j=7V?ValOvaiItTj*Onzv%k=-zsLej!4VeAk25i~*k01Swty"
    b"#&v&ol-ZV(FiUQ92AKv{7Jv~!hse5y6bK7&hs8|h9&&(3UKp7^fUS@V0h8;rU4ZN$`wwh6%VD=}^<-4Q!PtfuD;?2Zvib+gLo<9c"
    b"SP)8*uex@-{eNY%nT`H}&1N#%d}y_KGTYp>dy{Na7F#hJP)?Byj=hGg37EXNY)jDR`R7)<g*{wJqIvF4Id+`gdeGqK<$;!0e??(P"
    b"C0Y>8i@vX+I-3$tHEL3-BwywRFYu&{z;4tuXBnXYa^$xSM3Ma9!h#@O`PAlsqg$<wpL09nT-j?DgU#m_o5|!)EH+OjzY%lfDCpu_"
    b"lpk$%aUzCdnV4q!bv8*-oWm6mhT{?)bl#HYF_k?F*!+?V2o#+2nnsFQD9<W5qu)2!eG^#PmB5ijR;&0}cRZ4EspKmRV~;fP09csD"
    b"7X<|=gQ_h@Ueed+<I+I$H4Du*Of+xXxYbG^qrCTQc+x0nIl!)#l@JlVhH_C=a~KevmY_<jshz4#!1)}J6~G1S=R;kxwaV<W7lpjl"
    b"Euq1FP*aAcBo|0x^TAW%L16WD5OkrbsKdIo*&=zEl*R3Sv*pr2^EC_2H%v5d+qi`X;FT=fBKpM+b%17%^IelZUG-{KxGhjS#?YB9"
    b"+I-r)^f6P1L%2nOh`^;?l!XfPXKB+=?|;YhPjJ5~oOLEPVKIlGt2`KNX)b<~m)GSVoq|+@vb-l?)k~8l!$ORl{OtvROMA^?@aOiL"
    b"$zbz|#pcOm^G3acHdDnCspeRKlM;-fX3h`=aCol~Pnvg-vMA#~vDKfASs7b{xzlmTdbOw|6D%lDc7;xQL4?#b<s}x1$K=zd%J$9S"
    b"YN1zRGhoHRZUNV<E*37)15U|e-<b7WnrOafqxpuB=4~stbX1EOQgJdX)%D1o;8j`E<+t5<O<>d_<j9qh?CZ>3uni&03?i^GcrS~d"
    b"4e$-mc7qg89ZZ2@cSDzE+wz^CPgE!&<xPQbv^*D<J1LL3wLf&Al6R%mIpQ;@eN(<qqknCxS#15-R5RK7M^nw)wr-S$gbes&EUM!W"
    b"Z90Y0R7r^?1p+2<=Y2sMC@Ah1h3&I|i;$7Ca_vC!9Q4klTr3Pe9RgS5fo8lBid!kYDq|@{dYz<ZB`KoR4=p44C)7K`F=Rji9_;;u"
    b"<A#mqdq$dXSZUrib8CZmo$SbC$6FPNf)eWJfyiUY36W!eBWM6wV6yB<gIArI(Jr%+)>cbRby(C3-bdA<B2tg9z5@HJWZ%mcI3yF?"
    b"$Ky!dDgQ;3K;P#mDRFl}L9EdN4P1G*@0TPuY&739(tN{8^R}6sihuq0|Ms8%&;R(>zyBYI(l_KTsZAC^aV1c8g%y5DtL>~AEC12t"
    b"rVHQ^F?8P!e_0L}Js<RlrxW%sJ(cL=()X_m$VoHghDr^s-RB?5uVmUTd2^NUR@(9J$x~RBo_gYS-hQFnOh^Z!Z*#v!mDVlORVNX?"
    b"hJ%?<Ule&_S^IYDe-#73KXZBAl8*gr<Dw=ia00@_sHGoQj#)sK!{?*x4WN9>9H@qahkR|I3<0DqpI564crcM|1kt>F-irPX#b_+g"
    b"!#VY>haeTc!Mu!m72^mOu1W_yQzCTNqR#;v(Lyw*uzmfFD3i1kBc%eSiSOz4tsgbBWeKNyi)WsV45(1DZIiq;j!h2gp`t$jSyj^`"
    b"E2$WfAN<te)5ss?+{xei;fe1KjR6kE8tTEJDC|UbDcbRCG9CyHBmo?b!^t587h0gluMkmK=<%yNoGRrjZqP2k`8WMXJ*}F_23Wuj"
    b"=Um%emOMF}I8@RF2v>_Fl_!yaJ|~YGn8%aD%8D0I2}qUaV-8)Iq}Aer^IzH|XiA24p!eahqB8?gd_Epz13^-e%&Z*$8`6Xs$*gkn"
    b"8v}v{X$!B1FH^izfQ*G@^@v{>B&iq2=9z<&gSye&#&%|3q8yMcgWq<r&oViK7cw2~+k`j3ik*BLl!7Szoc+d3uIDv1IsC;ap*jFu"
    b"mvrD@V6uVc6ixcWUj)J6@={)G{*?4ZYn~Ji{)9Hh5p=`yKBzwf!VE0)9KS%xhoP`6C%;ZAd;&efHHYA4F*<>6I{LFH?p$1x&-^K2"
    b"1TEFmBbsz84LIP*-{iYXF#7p&axXkm(MXfz!)2@}Q!p1f-hQ}1Ee&ot8;7?_;+j+=&=>gQi86e<N={Oa7tx{UD_7&(NO>)gg|O}9"
    b"9`Zt==dxni^*6%WC7)Mb&ojre(=0dYx#hhd8-?ZibaHGYwLl<OPTYx8Q^|T%^D!EG1Zvq>J9{x`0u#WjcZauFJ`OAk2&x^TI6eHp"
    b"N@BDpH%g;1Xu^}<sGDh$<mBp>*A|76NZBbN`S=SdNF_wcFI{hq_Kzz|*oT`TKd{o+lvm*-)UdbG0P4hJhNC@rakg*An<&qhJo#e8"
    b"@fRZcS|Qo0Zi$Fe%ry3KQi~@+2<k~l-3mS0!!Ja2oV;ksm;TFt`F|h(>tFxzpa1!<fB%>LH+ibSE>-w={;&V|pZ}-+OKXAF$SswB"
    b"`CtFzKl{JUOz{3U&2{a+IcS}-+z$D7{F7vn%pvukY|084u4>%+UzN-r)!XgQA`&lUyX$}U=kLz{b^Du)4MWC;$G`sf{z(doIMnF<"
    b"lc;=-b^Grg|GfPKI9Vl0)t~S`{^x)Ecd_i>EQQ_w{XhTp@6K2GKmOZ){f{l9*Ko~sj>vTY_9+}|SlA(=3|FF?+rU8*bO^B0sfrY$"
    b"fZ*WKQ(3wt7SUpQ+kRBl{xQ#D<*m%{`7AoM2Gs~u>`{Chy_q2Ydg?+e1<j&R3SDBeD20T0I$QYvi!EC{-$4yU-f7z2S-yVx<30x6"
    b"M{$(*5L1QQm<DiT&?-r;afV<_w7{kGK}_-ir*vJtB!O5iMwR4fD^`If$@R3X0*0yUCXS(|VHBT>{JGY~Sa(~jsDo+8uvVNXv+GzR"
    b"i}E~)&GHA*v~FWyx|Foc6-A@3`p2|mBrXDAJ)J!LZoE<JHH0^o)he>J_w3gXzWmtD{EUc___B;@{tfd>e9ROOYCWRcy4~nnx^I0y"
    b"PpL~>WT^Y3c0^`YPL>UHGOAQy5YmU6gwX8cvGOY^k3R)Dcyd$4B9@0Ik;|()$tVcYxwDRf>!_;r1{+$Kv_wqWm=O}(_yFl7>XqKU"
    b"lc%*lShNYlr}9>_7ozBZ?I%Z$%?2g#Qwv3zHmu|X5tda+Z<qBU2Ge8&rJWtB-<@E(7Z5R$nB?IwOy^$s=@{Y#cpxG`UTdc_usNY1"
    b"xe;_!TJoh6+>r3>PGA8SK8WX^E59o?U08X*f?v;l;Eww>0}avl+$6!MD9|eW4E&hX_K`LkLWHi|Vz8>36iI5^PIb!w17?ZDkyZ<g"
    b"IDl-|o*FYEaS?068}vaw0{JP3HY6wVJm--VM*ba*4f&HH^t&k!y>0^nHRu7T6}e+gzHDE{zmi`@CxxICXR=k3l{JAF0UF7-WwjZ^"
    b"j0D*tWllIbTNi#X-4POK<Y~~QMZap#c1Osa3Vj5=IYOd{F5$F15d^3sB*T$pFFi8M!ui4xg>Kp82)0iip-w>vKNOW@QB>AS4Y>Qk"
    b"9hs0v=u#Luz~x#s3b6i$o{Z!@R@u^+(%#g}K+VBQ)Jf+%?f}{$(t?9YNgV3B7UJ|jCW)Rkb}*4s5G3&?$vK!cCyY~+EbQr!`xoTW"
    b"`Z!X)8$fmaU>LSAz>LsG$ve<VB8c4OtlU^L^b(bv0I48frq2tn3=0Ji_0)KpE?v06bU#RNEY3gTLA10x0s5!`_3KWc3#ejFZiZao"
    b"1ZBkc4~mcrC&)|Jo%`bi2w)Moo`5WAV;5B)R2yIT;Ptb(5#BS33Cb)?3s@?o5?~_;a15%j#vS4`tKm7((L6&s0S{97l3XGDls7xC"
    b"Iac)G<3T$2Efdd{7>_eU$!wPuQ*RR*GQOg<8$+Ki%Fj?*)&7qVKzSsr*oXFm@;!0cX`U*)ZXRtyBvnyJ$+~&6vbn-6;?q&2UI%U$"
    b"J}})0V7OV_rVD4^a)LoIXadNo6Xd_k{}LzkSL%Hy<Y|`zAFwx`)0;l%PvVws6;?Hps?9VscI6AC_XZx;!9#pke#7ZlkK)sx-BvI$"
    b"B`Z3<s}<FH$j9UoAh|lmnDT*0I~tAh$E=}6X96uYdM{p?Hf{G=blZM@_h~`(D(Ns`_*C9{m1YaNfF2hnXI4Ty4ecU%MOnGY83pA="
    b"$MbZQ`@0X!<^*~_lFdnAaMiu#1A_x69f-{dOzr^ILU#5yC(IlQ-3Mfx9KicN(37=`o+hX@<n`n2Lt;;gRMhqq93$bN-X#@qkkq2F"
    b"=0i9`eIqF@eqyV@>VxRwp)|70445s(UNwrz=*lN44xJ7!^GZR7v;}3B_=fzq=crD~p1w3~<N`8=qFps^tXEDV`W)2qlI+eKCy1oO"
    b"W+d0uxkYtHzP>;ml47i9r|ZHCrn`Zm8x)=d@AjS-V3C+X`kNDqXVFHUgV5}sywH}C0w)w0bIQs(_?r(l80)T2hIpNJMB>K4<ry=V"
    b"k|LaPH@P8caLWCWTkB7kCO!0|aI;F7f$9YI!v$&}zZS`0*fR!C9g1AqI7WbUSvis#9yzY4T%w3xbnG*vr6W^KjXIiYa8F*V6rBhO"
    b"AYf^h^G&g2xna2-a(qmH$3u&1dv>fYJYc#DqEs`IIjc+EJ1#I%n$DYw>H^8v0);YTlJXZ9OnCdv1MJUK`V;xS2X=K$ZHDVwk(Wmk"
    b"d85==SrxxV<{y$RMq4f!bas_yraZJhPq~MJ_?#A!hXn5-x!lSs#d4H<?gAKat5GD%C&t0haRPOi+kbG$pwHzkB+?`}Lsx~x+u>9)"
    b"ABga4zg<S&86;U)x)aAOLMn{?T$4|l9u(iRPo;t`-23X!a`!9y&F+Ah8ht9iD6L;OfLZqQ*FWq}T53{shCkRp<(S=kISX>BR<z5n"
    b"=I`B69g#PyY~O%2C1o!#cLcaE**S3cHg+6?&88XWY04UCyIM#v>52Lrmm;I-z&z_1ck_jEM$mAgr4Z~SU|?7w&)PReavAREe%FFj"
    b"+QXN$H>7S62Xxm+qD*}$S*;S8*IA~J92l7fsg30WE_<M`!pf(!Qo@}z8m`PY!+w@9vy@aTJNt$GW>JnF_ABQSxn=COykq~oDALV`"
    b"TNP`|ee-_^zBX+lD^FyCaHm0i$XXL8%O*KTSmSOBEYhl^Wp=(v7ZS9clI!JG<@$$pMFAP7$imA0-Z0aJ=S9n3L)AT>DXEXpG~ou5"
    b"$i_C@R`nH#BXh8bh9$1*_;z9P%}81xe;LYBV8U$%mAQn`veeLC^`|6vuI)5mzwm+SPJl~A!Ssx}PrV@JOn-BJ^+I<7SQ5fiku*L1"
    b">I7HDdHc-?!v_%3k%qnSLG>?J#Z->osun3Q0_O8{UV#46LduG_xPjNL5J({Hl;c@0p-QriRyOL_B`keIInwe?fhQl~7QUju$Kea~"
    b"q0Y*as4Qg4RY}j3fVy>v_al!x>AeEvAqVdJIIJIv`%;5*3-O1!{F4W{d4%iYqb*|5a!>#*HTrv}+9JOjZ-(_!0YQ;nmWT1B^`L#2"
    b"FHGZxVSEDn`%rw>d&VQS8>f+2x4kebaO-aNuf}gNYBbs9g0sq)>EjZa0vZKU?bW1^fn3Ucp8r5w7Tw8qx-UZK(5puYxq-FHWe-HJ"
    b"ZsuxqehPVxQGa24sPnP)NL6%G<>$y<a!p>+I*ObJ0Mh;s+V`dq^ZQWMszjX>x{PVsx<2TkP@&+_zZ;gOTP4o{p;}J)|9^La>0T(R"
    b"HYVpJA4-7NUQkI_I+^p)QYSQECi3ZcSKf7k9HBI2jGGU9PU-^?rT2Z%y9%3Lta2~sAgQ=E#+>pL%Gb$}mXadh=3J0;kx>w|4W~I("
    b"Bk%`!K{5hi9uB5u$7n<4D;ve&uSQ}@(mbU!57o{IH9#^6raEww)74rp4*A-c`j0_{r|^N5r8iRzU}Gtw`B$o;w>*I)*^;8_QaSLN"
    b"Wj{dbumB5c@~1rBzx%;-M|e=n$|200>LW*VKTuOz9Vdp~O8UqTn;RgD(sUy(y}MuCFy29}0X<C7u)g{N*?@#>xIx+CRP<T7sUCm|"
    b"kbLmqR!#Um(F7VSwoC2d^)^MnY;je<@Di)pp(#6`8JJ<V#Ml?Ac0FDy>m>PQeQ-HOvrh$kVQcUI+>~@$uF24<GVte<@&c8Y!@e#*"
    b"OWK+HHCSFPq66|o^2_}>3Gc67Fq<2s7PPvM<;k(?i5nz#l2tvsp~4i;Zhc(NR%H6g2@ofYF6C<{$YZ}cfrFmivf}PoYNL1k+6O7U"
    b"+Mw(ymOQ-R-#nVAk~YTT6+JD<B70o7X}{%G0WOW%ol3Jt_A_|Fbag~NuV0pi3KaynE>x!mu`vQa(9Kr<#!Q|rF9Psk3Rbz#Qt*s`"
    b"uQRRW_kkQ(NG2VjqYdap6xHta)LAo?sW=r%Oi4N^+3WIVxt3Hnv({2iX%m0<f$2_&sN&E$539)eg%eU;A4PQmJGz10JRASwf;1O}"
    b"n*+Qm=e*^BE#uld?QnZG6^>(3hnWzwVToc@qNOS;-K6i0tPh~n;_cZ4gLxy^4%pQTJA*61s#GGh_UsT1Qmr&51|>kiSaV*^l>}{6"
    b"Amna8%2<$BhUM6k9m?-4*H%ZjdE^<CZLP77{qSuKS5mkGGl{Czv^bUPCvSvZpNGMS_PhP2J0Jphs~Uors_Mc8j!QHjD?AY4P;?J+"
    b"F82o)#PuPxs%#DAzmJO+)UO`s&Co5=VogwzPf7AxBPs>5t_oDBAkLF+^P@?^BS&0m=FT#VsOv1SoGLMXtZVvOB5+|CeQX;P$!ylB"
    b"su~&Zykl=vWi6?`>!uFbf2~0b1f<kX<WTrsq$i^n0qKJ_2ooYkb}bD{ii{>`iZ4k#O`?RRQmporgXVW1nC=9KTonXr4=ZyQUf|pE"
    b"Q?Frj0u1o=0m{n$#R*}_;?)NgJyhfCqCokp54MOk8tqIELCAyYlf>OhdLUO70hP=KVF}@G#40F(MbPc1+^8fDm2jAW5;=4fmqbMZ"
    b"uw*F3GUy9~IV)I5PSK7)DW-*`mBoG$BXaen+>svER8X3{wT(Yn_=2DfDx=ZUAdSn6BA~%cEiK(F)<TjbH;Q>!f)@=L*yZf$`1#5e"
    b"X7k0SFwpcsAJj31GZ3wg&(2`82m?c2J6gKvm<c!!)pPpY6*Y{=`s9iRQ&ySitT#`fg_2o(f8~f*10APySsuVeME^i)44QmCq4Dh@"
    b"X8}xmk1nf;zgRtRp`DE~fPAz-Uy~teaguq?5x3}y2q0FQ2gul3&r2<jL3*&WF`q9wG>PE{T@6RCX1jz8s-1QFC{fZ*$wTTu)Up^>"
    b"0qc3RMU882JzT6<H&BueUZL5iiM9|e$5XK1l^0BR1Fa@GA(=&7_m&%w$el)dn;U{v@f|9<+SATA-B723uX};Q3i_CZpZHfV43W8x"
    b"B@HU->B(Ly-7(aw3Ls6^CFI+4H)n-xW=V}F31bYWNf$W@tqrKLX-els<RMG-<t50$y6<;>XBvZW$}1wmFGm3$Wk`3a&VXf&mX1cZ"
    b"Q8q?#p;u<hIFem}NR;_jLEd?7o{Dp!%3>8Euc%nbHzc&v*FHI3S3WS^39Kkfq9nCjac}tm4Cg%JQ3t?WZ8yM{`<oBatSj7IKm~cY"
    b"VZXUxjCp$MC0DIwz@rS5fU;UjFZtg-!S!%A^$P6G7Ygta+bO+@1mRdAec05g^Ku_D*yw<q(U|SSe+W+<oaB0v-1<63`5_Q}&_Z_m"
    b";5fMr|5A4RmK2$=Duysd9B`)98k>@}=L3)sE(6w^6-PCD7K!bk^3`XEzbh}8?gj}eN-8B`VR=A@8)z#mZrIAp<Yr3U%?UtolZGHa"
    b"*b`oOA&n~L#|t{tNOexX`29dXo&L%fPI%Se^1Da_YZO6IEoh0z%LxC0Q*vF2#WuIQ=PP&=s9=!^XRiY4C9vbBx{+Z?<XY%kSiOa%"
    b"vkk!#Fm&|l;IF7ExHX@yP3j)sD<U%P_m(2MwD!|mfan4i#&K`?PFjZk+&%ov^rsVGH0P4Spq6PMOFdHZu+w|?G+sHu3@@-u>uFn-"
    b"1vK!B7vP9{<T72$-3e8bE;|H=?)w11AT`0%jp#05`efG3{x=VFe$ow=C7+AMPsm|-+8F{N>Hy<U7B`h^IH{g12x5S-wUXNDCRh^V"
    b"ktjd}MUvI!^CE5m8W3vlG91dZjO|5Ta7ty_pL4uF4(Xf@pxM8@I5G{#o{40V+_BO8!O~#C&vA7ZR2D3sN@c7C-NN*hA-M)aa2m2M"
    b"9AJhA0&M*c7C7H>04vMWiQ3Fp4Kw1Q|AX~&V`CVfHxSNk+k5&Rm6!rCAuqQ8Iz{%BQ-Cj#4g>_2|G0ePD8Wq+%8H@;*-@ezXsnz_"
    b"(3NsGEFU&eQYGD~>9H69r+hK;ygSHZky4o<eu#xh$wG66>$unPtUL`IC|Nidz=0<;K^aEm+qN4I`+Sn<52O1NP-$3qXc&M8_KeOB"
    b"(uMh^+fM+JPZyAcddq(2=O?OLpLE~S(6M^k`aGYN&2*`V-!gs7q*Et<L7Gi+IFKcojpjfLjHUoY_Vw=65V0Kq2?^lZ*=Y*O!eVV<"
    b"BZ(G9UE0%f&Hxr#h*kDjuQ(Kzy30d~e!H9}9pxYh$4(TQ?PFh#WC#U^9l9>DRy8no)CfY{>^3p7lUH~}jb_9T9Gyq`1Pj0iTy3l+"
    b"gwtbn;Rmxh!qU=_q6Kx$g)ejXfkebU`+>+M84P3BIeS(&$VIifVgZYi`^^oK)cUZvLDKezl>Rf!Pqo(?Yhk>><<tw&y@*tP^xzwH"
    b"CG^S}(OQYWAedOOg^rVDliRvi@Y^?pDWuvyO{!=YZ!~QYWTu4Duq={Wn^YM$``xu5qm|>OJnFnq1)s2{$6!;GfV9;<ynws9=h~)4"
    b"8hdgR<9=!B;V~y6A9c&fh{j}QYA*NLuax^%9vYbF?Ad7N%6`)wkQ;p64@IT8w;YgXTD)ODVn`aZ25ssa=1&DfH$FHO$zA47zZu_="
    b"4n3913W9^HyTG7TK&hriNR8}++)JfcCt=T7Nr}%+lX?kge^kYdxYSm_B<1i{l|tV$3El1onDp?o47>`+sVYc~B)fiynu)s@^*@G`"
    b"y!>a$wo4u9JJN7$T6@iw=5&db4vO_i>Qa~X8Z<n~>E}Bm_r5USbo(od6$}fO+3uU>59=jZ>nh5Q7yZEcVLV;kx=eC^Gkz!}^^Utk"
    b"dZ#JNC!|f;DX(xOgWi<bZf<%-Did^fAh$ZDu^`=0<!qKloK3DS8JE1m4rG{fdu}TAlZQ%QV!K-o6kswGvU5><$N-B-mHZe`DygZG"
    b"Twk`>yxW(as1M|6M?&0(`RTKSYv%k?TrE8V`4NnPlePAgEdF=vO*bFS0ZC;L5{hqGj|}lN&FkhT(k*tuJJ9q!^QXQ?w_aD@(gJM%"
    b"&H8<np6+K+>I9~@l2T<IIC?hBBrIol+4|Ij#PnV2jgZzwrI8`XYYYgd0i25n7c9*MIF6+rXk*=utpMZ;5j#-e_JV5<kQODWic}E="
    b"pvcG>>Z9%p0|ELt7;6TMlFcR<hB6q2Wm{0b8-RV{$(1KX%4Lw~E&J1RbYZ;d)*}Gmz+-YtKQez<FW=I(@89;>%-^i<#!H?@ZrN@d"
    b"za1m@L&+eCxxC00Od`lD4~bi3?FNdq*lxDbqY^G;)^$($l~HDfkqlnB_$YA&B++-2ql~g{?+wTYWMws?<<4MwmcMhls4LYUlV%N5"
    b"c?YaN1`y8VMh{mK-65*Uj=a3)$ss#0A7ehDppWDrHD5{Bmy%wtJX{H<Nz;|}rkfu?VHSu)mKoxk<`3(=CTTp-KS=dITHlS&P|vKe"
    b"ir<Xi2&cEC3Fs=(4MjJI2Qt@(6=}4>(7m|FzyJYXveXRC#?!Ne{)5+jv+@9aUzV9*tQF)<ayI?!UIwJuCD=b|oPnW%Jdb7u?761="
    b"M7kmN3SX#4Y^>}J8K_ezu?h`%Nm^H4mm)u}sVesR=~65VDC!DC?kDNOcGHdLOGItUF_3u6dgGVvt!_S$aV1G`dj)*k{_5tVq~;@)"
    b"^r%ZO|2ONm(6qC~G!g_fGFXqyt?FuzJisVhaxuc)&?M)N&G#f_@M#aK6(n#W7?IZ+(e?Fm$`wL3N@7fhUjrVN9|y!fJ@Qg}$>T4t"
    b"g~TO5MUYPPr>QD~(D)Vsb;=u3cf2k1Y#z=4764q$i$oH{ZAj8Tn4vEd%A)lDt0HwjP#4ylZhk7H6OW{0?|ar$<SCWc+^pWrcX4A9"
    b"ier=LuK8m59?qUOr|BGc8WH!cA2_|V?E<RS0%*?yNH=WEitKS@U=;sQ^!}EF>sewek#R8e{bz*u@Z&&=0RHcxY?uq$D(NJ>Nq*X4"
    b"kGkwHA4?o87tXD_3lTC}spG*MYX_y{X93sv(e0r~Rf*v+z}s+VHW=hI)oP10B-2BbQYgN|f-yulNfoTm4%3DCrrRHYYZCiXSs1fk"
    b"J3z^D<S7e&ftB--0P%pQv$5w5_dVdsHiDl7z|;Y(+q>|F14e^jqtFd(0C|RL;uA*I4W)plyiD1<dqDNr6fY^yX3M7v3oZmYr5lYC"
    b"D3>KRDf=}v6hqGhl1^(;9+T9ztz+D#!T}8WH{IWU{qhf?02%=SxPI<)G6P!|OCI7&KwPszA1c#usp{x<rEV(70rJC6Bh!WHrrR#x"
    b"hSSAbx0JH4ZO^Q~7&^i8{8p_GIgy~(0g<_DeB`aPvpxZ~YuCcLW^dcxfu5Q(p-fVtbn-N;xCKn{(DY?29R7h0=prb=EdrGqV}Uc6"
    b"zmx$|#-TA1#Dh)}fw(L~ux}V7>xdl#gbuK$P?Pg4|9Ry*C=g*HqXT-Qj1U5NWBdSx>Vp2RzKjb?@NN8M>ozWqnNldJ^cSx5OGA-`"
    b"@}v@8XBpF#^=6pg!0tTcf35H5@8(M}ALr4US}*2hh4JMl{LX#zXR^F*J<-~&73pu*ZyD3BsVrYGoe{=#SsB<!W)LruFG_j2Z>8Uf"
    b"Rd&hK7-q!N<AlO)lbDpZO_%kJvsr0GJoRb!=SKa%$qLV3yvm`V>y=a>79?!Pc!aQ1T&ilNrFS+y63smZnNTcglI>@ml?<Mg29ulV"
    b"{2&id!hO=2v(t28yy@11LbuBFwD5(#ww@WtMw7Q_PBof{3STgFkk8(=9<HI86=kzsEMz*kycWONJ|M!|$SynfaOLChJIQEt$4s?V"
    b"S&6s}KPR#AaQDX+&o)Ka@nfo-C7}p(304+FNj1Ggad?awBnJ}r(}rjMl9z>a%b%AUV1d=?Y-JQI@~6v~fuezA!K{^m40cqJKyZ{k"
    b"cGd<n6$&sGMUbjqBq%}LMWRJMTWPp5-)#27oA2e57S^rq*`Fd`u9*iv!+dz(H!SN2NVm-g*i$E`cI%z4O)u;-zgfQpr@aFnJVLq1"
    b"vJm?lM0)b%Wuii3=u~cYz_q(8cSd()&rTFg;-J*<QR#6ObV^`2BKJ)RD|$NEfXx82V@G6JJg^A{ZYaTQ*kHZAL8Gt!p!8BnLSXB4"
    b"EPFeQtvTonx6Xj43IYUH%k=PmUB<QSz%Y3~>oi?iZ@T$FDI|lHz_OHcug$j#cuvvJCrZutuy1-DhxbSJzWMSz%!Hqt^$^@W4%`pF"
    b"S>G9`bUYUVy-K8}5i4*k|22iQ(}BCeo2Ms9o>a#A4206@Nh+|!x28^H*=-qC1X?W;B0*im;mZVAxWcYrR4jYpx081R(P%ix07v)7"
    b"fJ`clJzMB)g6bD1_cMV*=8v25NXyKR)j+vg&3BrnWh*3uuaTdBmV#e-z;qX|zfu&UDk)4k^#KbU?%4<O%G7Z5L3e@V)RvVHII!(&"
    b"7sMfG_2UA_C>9rN9!O59pTmMO-96x66m)Sk!=Wc~S^mc<CO#lA!G>Z)k)C^zZgVFvT`Z7z*rT*#7tWJ>wb4QX@{E(~N-Yi2JTYSE"
    b"r%qANM1Oi}EGSGcf`$wN;U9Rb3wfV+7D-S{8n9HOyJSRP-`6^f+<vI1ebwe5Q~{4kN*iH3DQ&CntSm?j#qG)gvGJ^3aODN0^^kOD"
    b"Ke=sN25|v^4L3lGTb|vJ$a5cgf&Qu&obE9fIf!L62+p05?EoU~PKc^=>1L2PK0s*&ni#p3v7Gzh6^E=Jz;a3@3maopikARagk=Pr"
    b"*trVfE`1QIsla6cB%cN@s>e<GLEkKS2;IVVC_f@tajBGq`@DgLUW#YHUT)^=2k~JM9wf@Zt-t?!5I{Q$nBB%gCNWUuEkPs9>?1Od"
    b"nANx?4K2EPr^E?M-13MzQG%VZ^<O!_3=h<%%$@Q^EN!0QfJ~||J3w;Zv~Jf9`->DkkA36uh50O|%;qNx!O#SH-K^Kw*08&CZhd{h"
    b"@)^SpEO3gn0kX>Oiz)zA#GfpE10~J78?ykaC05MRDbbfaN3@|hF$@Yo#Vyb$a@i&s1AJk5qz?&IFYdLc`RC_4ts?OR31QIAn;rRR"
    b"fn`EBg!WZQq!d9Tmhna~L6)o<lcf+?==0znKsGA_0xfw#3&3w5z;*l6uyx@G(>>AXfFw;3C7()Xu80UY#b;NjT8_d@Vw*zO<_lzr"
    b"*(q*qU;|$JBD<dvdiMo%q6j(HY4r<N<ft8Fc+O5;and~5*J8FtRRU|PU~);WrS>lbFwf3xMsMOKeF8dXAjgVZS^fGcD^9!N6&=P0"
    b"c=(03Jb*0(I#YUTfEadB3ff8s8Ia;sL{ZJLSQ+(<(0LjIFb8+HQmc;iNVlp`_>E)DiwY~L<PVcuN~$T$%QXnVSgAFjvpQ(Uc!<sY"
    b"i)8-77iM#Ygk*34Tjwn-0dM%jLn{32j{-3)BZV-ht(!N1sDqIebCSJq27r_>I|F83MMh6eDfNYXFY?8iXxByZ-4{8(?1-xVVu9pT"
    b"vTat!*x6#93}o4YLk@SqEy^#}Ag2%3ogOk3y^Tqk2IRHyHmszM@ZVHOYuaF<X9J22%*<A-E0SVNZ)9npLMx7K5Bci@(+ka|1V8Pd"
    b"#2vi=KoJ?f__KRlB^(7XYjsYuls-dpaH&Hi^IefBFkDKe-A;)*t{h>yCz6V=>JmjNr=F;iuZ-Qk?g^UJL5mv6|H4G>p`KvbjzzpU"
    b"_>NzD!aHAAPh?j8>%3RLd4j$A2XF;@;)!@N=iE22G!H|~qqBO$<A%&ZOb*&{6t*M}yVoaWzY%VIhyYGoTNRKwdA5G1rLH3-DRA^("
    b"QV67dfw2L?W^+VmT;#gbA&V#^03_LBS*l}Y)3Is9M#0XKEdM!Ey>M^bzVZgO60JlYt}-*%n{3G#(WsW3*Dk2WLj4Il`q}#Xl{3ud"
    b"4S-D5Zy>m~wz@WVKrq#d*zOJxq7pOYjj6Mk%jOKa4tDGPwXw|o+8KU-9d~CSDM2rz&XZg~J;<Cq^eZ}ZMTjqEJ8`t+VRQnD2)DnE"
    b"s=yaXoeJ*~&+-jw7(HrGzDu=2JO4B_1HWn^D$x}>Qq@Bv5jBHcSmhZQMpmUQIb%~TA)jWh8-t!PGb0eV8iWS*xfsJx#Nph*bX?J3"
    b"fMa0a-BnIl`LgA!W05Y-IL!(Yii#c0rlsfu-+~77DY@~LFU;l)tAwxga$9h#?1%b-rcFuDz6daaxlR8l&x1Sl1wtYY{V(x_@1VU`"
    b"zK{ZSkoON?6rH>gJtxs7Tmkz?Q&%hu=bI~X$S(>3*BRNR?(iNi54Jj}GMOPlB_S^x4^_FBon=-t;rc4!R0l2NOne6(Lq2-hBl!=9"
    b"yrj9R)|+}uiEAcVie$??oDBd#nR`r9>nJ%i{YSX#2KNhFmh>G^m&s%Ej+Y8n)U@vo60Id<l`YkqfC&afrS9}P-j2G=J#;-w_0-P}"
    b"+J!I7=8OW5m1Fs+vOsm>3`E;=3Qx{p)zjO$ZF|(IblAMn*ifpvZzRFK{pt<kNokWe_;#A=l9YKrO1_l}qUr&?N;z|ecliZqH14f@"
    b"meojq$aHAofO<uguIaWIYW8<)PUyOloLTbMc6#0*=ArnOXF$?69)P7`OqWODTQQ8RzB=VTROpdcPPx1wo*1S9fAFleB|j2giFT5z"
    b"E8$%AgZVxJlJUE^BTRqtgeaJZM=4Lii*0r&>Y6S{ORQaqgc40ny4+`#=aoCm<`2XcB=-hf=iM?a-~0iKkFAqG7;0+^AL7HQ?p1$K"
    b"2+$-6fJ1w=^4cH#ggvL|{*b2)Eu0b-j)S5S7256=XU8*l_`zv+roY59D)vHFz$P6og2R`d4o_>n5?|7D78Q?COIWEZMvW}dQm%XP"
    b"8sEL7`F`z0GD?Tz-VbU=mKvdX15dMo^eV9aIsCu`$FO4S^JMhc``(<yFbGAwd^<lR48T`d9@tY9RceL^H7WLUKFM%y((1KY8x9L*"
    b"S&~}Pxq5!oE<9p3m$04(I|njec3D!~JhI_`%9BUHa>1YAyzZdYDFTT<U}0oi+j!a`y`FvT59Xh3_J`64k+QjIxUcR2?&u%t@^<Eq"
    b"_^SL&V-65hUyLB_!FtHs+mifD`9GDpMlRRQJ}up81PGaX#?w=mVHmI=;sOPD$t(CnzCKA5>2-`YWk4;O+bSm%p){p&ov46Vk&*;}"
    b"842j)A%YS;XAexG9cXd+yGrC4c3goZ-$|DO81L0Gk1grOw5U2-Qaiv@y!2G%g#t};*0R0wh3U@lN}A1Gk&{qPy-`@pchBBH?wWv0"
    b"8$C~dse1$7+@e*%*q?vt4LES>><#4TKmp9GDC&&>lvIh_VhtzW@Yed5+tD2~-=Z!6^CAH<Kz$WzRNe7)|Byr1*SVXXGx+V~nv?_0"
    b"W<O^DL74g$7`3@oayJfX8yiV%8`QkB%_WGtyz;J6eEC@gjKoqNB*_JW3a82y?x6;9U<!Jpd%rtl0dqu_-N&+U2>@j+OsOg;SY}xX"
    b"2ITa=n32a7ctDdK!LHM@cHs}x9g<m1j*kkAy_~p%b+3_Yb$7@wRTv2DAYp1v;tg80627axk_dxcc>{LJJbNS3$x&s`GIe33zF@Z^"
    b"Jv>mda^ej>?~Bkj#svY!O87+BB8dE7?BqA3t1Br&z8%^im{5w7a;k?_6oAX13*~EZGYF!^#jp=%_yJ?y*#`7;iR+~5uCbOmw?fR5"
    b"|4cthTL?pINIXa58zrP6Rmh5!gK)2m20%ofnehlbUh)c*MZb$hbJQ$1%6PxB(8#~z2cEvA7tS!<8(8Y=#<RSxZFF})Pc``FHg}Nt"
    b"=<*i?R+C)b<_@@C<oWg5nJ&M(qfvae$sJ|e6Xn`Za?(ZF2V&dEo7=KUwz&gsotKOG+G<0A&Y?vF_Q%7jLJtP!6v+azEq7aO4e3}9"
    b"JT}+U(?(BU{yUxA4McA3;q4&PkE(w+`s8%}D*vPO$k40KXF~i#edlOd8CK%cPj@3JJ>Uk0|4B|lXg}h=Fl<=4aFYDS5NAvoeG#kb"
    b"+VT|TmG*>8&(>4IqbpyS%^3k&V!Le!m32<H`2u#*@s6r5lGWuJ$<lyz&HU{w@7o5o#>VEoZ=Ah$1(Zzf*%e7KB2XPoP2J5EjR93C"
    b"b>YuaS75~J>6G2by`k@Iv=<?fR`^j4+#L#CQnou`t-x9rVGu0wY$C(f2xva^h|$vqu6jsObd$~xCMZb)DkYa>$}}<II9k^0VU34~"
    b"k>w9p;#g&sryxZwkop}a56SRa{0t4yG-25@D!IB_RwPw4O;M+HReOQfodt+f+42h~nBfJl05Bxx{3<TIxq-%$o!pQpv$p*V>sQWE"
    b"+z_DegHw4htev_6a6_wUb^}M($lsp2nCb<2o2}BBty;3`h2ma`|90m1N@`PJ6_;N`t|@T@F>^~ZrC96kMKQ>z5G!K)<!pPV&?bx8"
    b"n*_GuNru;p%f&>$a4Z(F8x^47q)DQSFmtoYNX8&FJYphQ2ghN*wt!=Fzdwyf6lD+Pfa#qCaXiFS^#NFM?w}~2m?T1F)%pZ&PK9@N"
    b"t}g61-2osPfMBGxLp97-)aYb>Qq~&iwWbfc8E?~uU6lHKzd0|gkJ_$&vYz>%+)2AM$}&@}eQ|p>{;b~KvalVfuh@CZNIyW>45l0i"
    b"p3)>MIq}WaMj$Y;f_-%M^j%EKs@9PEjI_d5keSV@nJceTZ`RV8q#p4s7S}fGO3;~PKNM=)9VePuaAmco^n!~&mHg<#!d68ElXdBT"
    b"{&|{@K<)qVORL{Az^?gpMfS>Q)2-GWKmXA6opY<pfaG+mrOHMg4Nid>rlNK$5y?Xi@9%bxQQojSZKCCK$XCNbe6KX6uMHoBBHJ<}"
    b"8?Y#@f%@@U+7+hdl05QdZ#20#&JVD37GEj!PS1}d&{a!dNi9Q*D*zVs8ttF3^X&(~3K<0>Z4J)8m;1z!m04ldta#sA=LH*d1z9!g"
    b"$;aAAXX!HmdWT+kh7@>oz~hGNSkSwi4|hrke`UAnhO=}^qe|yFXO<%zlI&!;T;+gP?TjK<!|4iJc34OI;+5e;nW!6{VS2O6MzC6r"
    b"X5lg#dTsX>gnj_|z&6Q<1JN)efX-;5aWBwdwYNF5RQeb#sCvRU!7<7}FOj6hT++Y13bL{f40A^9F9WKed>GmmO5r-;!~;Z;a^5Xh"
    b"$mlYBZ|cYq8QsI8)Ou3G^shK(V4A=ofTv7xsFIzkP%=6HQt8+Pw)s@P_sVdySsvjDQkbJ8KZ`u>FkO$@kLirTEKd{%t<FWT+RoxK"
    b"OsWIodTM&=?T_7b4zrsJk<EArUmxqL)GxLV6?=LL^3&nxQpqx~;APXrl;h5(N4drGUO=FERB2s4ZDB#f15|^4EKpwS*CPa)7Czw6"
    b"pRx+wJ*&m!=!!a+wtT_gB}y><TaPM^-VOphL(8x*PG#=UAAS!e+_N^z6zQ=@(puGjguir2iZ*W7m4vUKp$p4RH=S)lZ8g@qzGtsY"
    b"4=BQ|rkid%R6GPK>&rW~gBM<GH=FU0c&g~8zia%)UAx2YBc!z!i4&&91uTKm%z@5f!1qQ#l0sD?BpTSKf*+f%sJ8IXZ<K(X>;a5|"
    b"yg8V-{uWDlR{7_m8)E2A)VWM$dkWqhb^u*(X?cKA&;j)IWL^lwvb*LsKp!brw*F_F*D54T!H7-SvUd9<iqJ<4XYhzC(@nQs-xg)g"
    b"0kwB-dl;W-*bd(my?|LVVYA(<qOaIKQkoaG_anO74tQc>5H*|a@?6BXY#+=<TY^;RegsQGM9pTYfE#3TD76AEyt!^Bp^+^HnmG1s"
    b"B+HU;3`pf6hY{kg<nrT935{}yvL8Zn^8Q&y4RWIzoEX!D4Bq*Inzky@NCrDLi*%yz2j<1GLnPrn4rrI6?O4?!j!##RaSn3@$W2yA"
    b"4Gd{Pd(J0E>B@Ao*=}|H3D~huwVl}xaeRKZU7j%d>O{&}m29)#K}Q1>kKILKPOY!-FFadcXxmDP*k<tpB&B%~VS6~WzrNZH%A;{!"
    b"bOi_y3oKtW0+GXJ9SUX!Rt;{JY?WZ+0LeRdnk&ioPQS`2S_a;ygW7mh`GeTnfIUJt0mPH|JAIQX9>6mkv~4%YBTS5>4ta0oieE|^"
    b"|5Y+Spiat@Z{p0ml-UY~sAPG9q7MEL+d4Z(7bcrwb4f}KSC*W7n4H{z6#rtf={D2KR614vi_Lyy5ie~v-Doh>uZ#|_G<iEMJBX*&"
    b"P+#YvX86M38>&8tc_dA`hs~-`MwX-_fpmIu5*>R~U4RK?zY@PfN+Z9P{!4H109~p`f6<(tvV_JCi6n(!8u(**w1FwX%D$ssp+Ko="
    b"=cbknq(*9p#3Jpyg+O7;X#KI)CalC`)#=>$%4)NjEq5MB<pWRGQ>#N9-RN#Lc(eG>1-$1?r*3%OHgnu4_fJg^ZbXhB(<8uyxf8qD"
    b"E>A;!xOQrKcuk?bwYQrR7fFNz&|R237rM8VXv+5Gz4kWxh^-KN{pnzoag7#$wJJ+tJdXH5E5-~;xJPEz*E|N2`i3xZtFc_-5%1v4"
    b"sl;a)z%}gwcV|ZJzBD_w%Q=tQXw`6#<~12!8Bgx^C@ZrN6yC+1hM)_>&9FSe5=D!7rE}?qJLK#q!(nwi7;c8;sxc`Ka<wlFhjGR&"
    b"hN}+3Y`EDhhrsxe@|o$?z2;QYq=@lkg^C{OFBoW{&MD+=q<8Y1-X&tM{0MNG&KG-nj!*!moghD5s#3ee{UB*QM4&il-@aqfRZ3Q`"
    b"EZA+PJEY4c_t<SK#c8lWvFfQ%l<q#Uhm%>xx3>YvOI40)CM46YD0I#wh*?7C^5P^^wCP@*ouv!o&9Gh~2t~idlXYjOn=g?w#Myis"
    b"b&0txlbm5cvXN=uC_A^ljp}T-9zKWFdb6320ITkno!VbtOx^P6WJBsL2|p2)LQOsyh_Vs@86f@?%H6am!K1|<@wvj8TnLGiiiGpb"
    b"{&QPf*({?(KKRa1An_#V+6vPGz#d^?v`-S>z^p1%v-XoHzSaeEKWGkEHb%Y94Ms9J-{G;PJc)5$amrNZ?8$M}mrjyJa(F+x%b~ik"
    b"-)s(G&n}d0<`tLvu6rP|zuulbpi(4?+-!>^diOy|j7{KB3$I;3N;<os=<&|05Vn#)h#`s+^X<$BDZVD_+ft^|cn|1h!VAZ2&#N+2"
    b"R^AeKH)SfYq!LnMJUvzN-7~?fgmrrHZFz{L^kHPl>i-z$>LMnKnxrzs(^<&{Oi_wtjXEdKy8^ZZXl`Nd^_+xjGJIVZ9xDg|7<*NW"
    b"7To1C?GzhaNMmKNSc_NX4%TosBY#}Fz;qw5I%7Kl_KFSLoIsPLACT^Z2=BC$5;o>VCu(y;hKq>QXspb?@`Cqc^<;Q~@4O36&Cja1"
    b"0igsolwvx1!Pi%KyF41-9_2lH@Z{tX8ZTYoZCnLFpHlLri+Qe|tw!pvqmEOiC=?MPeUD0=p<0-WSJ?z^a39%G)zTxcipo(^)i$3k"
    b"_U;2~SqLlo9ezo7T&a%s!4s)y+hGFikpr*Dx})l6E*7OCfrnlvq^qp1dbFKlp03O{yZw^3QoDoNK6gMKI?=lW8a;0p=H-5~djNbr"
    b"qAB~X(YXU^vx@^1bev;cj@0gf`wr+-kjlnhbc2fYjJCJ-Lui{r#fCo4wGt)Asd4XUsDx<GFl6jnIH)oc#g*|Z(kv=VoNW>@)1G`s"
    b"`cBlD03&i)WXux!>#TAxX84g_V17EJU6_d`H|QKdSP>)}6w@ZAIY3Eq3n{Tm1l~VKS9Y7l@VKn-T-lut`mWD*`=8F%U9-cC8+^9g"
    b"zjt~@;~OG@rd`zxZ5wN71sNfpN|bTp-6Tq!z>q+D=cgel1*!y|Im8^+#s&M16##NAgM?h-I8}0kiTo*S?>dXH93;lMN#VeI2lofm"
    b"?{zUfj4~P77BDJ0vh}mKfcdg!x3&R(Jw6vEn-6VXOg5j|?3csyzRg>n)EU<i;-TMFVJJm!4qzz_ZkM%1+3vk%G!-Ij1l6A+zABx6"
    b"MJKE5YH%y#I#37rxKiG?<tv*Oz;#)uiGCIrM)iyJPbGw0deS=TN5yrN^70VW0I%IKJZl9NVtDJwTo`L+Yd<yC%+~(dSo0Taw?MO_"
    b"zd=b#w2@EC{)h^cWGL1n<6GX$o4W6+9W95=(g!<j07zlTpatHfwQCotN&!9n0Kef64)S^O+Mh=$Sn`L8sNLEkgXV@=S{x6N(glm}"
    b";9gj9S^QEPs(a&{TpDS<Wu^I!ndUEc4hq=~t}Q2#y=8<W;YV)ZjA)g!(<Kk=4P4rGJS0&|@It<zoshD@vh(b1I$XgB*Bk_@Y3!1N"
    b"3~ep51icnMas^@BW^~XFerrJ0K>Cc$DKZJEfme|&20G&0Tn_Dy-;c+Ik>*=gn(vrt{$gjxdBlx#k!1=?eGAqbS{jD_kRiL^-9Pot"
    b"$=J34P#^WDX>OC~*N|H}DuyxZEHHn;956Z&wkd;@UD85_NU8ieAaaMx(9p9&9cPRaRpFH0+tN}Ym6UsiB;Q*n<HAVuEi27;%rt+o"
    b"bMOUg9+Eb0yT%e5YMONEST1PHw?OpX>(|Ir+X9er`QPyj+X)k)N;l}v%PJ(STYX+d9^zgN$_*p4MxKY1)6GiZmGKqrcGYZJ&Jf#z"
    b"a>!#D{WS2pd<|vUw1v!zE8%>2>zrIzYi4slwbsn${@Ggd7jw5vWb}=ResVr(kjo{p4#wu1oq~K?LAUcZ)(5&P(C_w?!%WA0glfdu"
    b"lwUor(?|B!ksoY>SxIRJVKGE82aUn$#5A_U5PYK#y*wlh-eJDcI+8iKjo2Kh>ytx=fQ-?;b6~DaHM6beLu1Wst@*RL<}daR{^*T6"
    b"(;<Ij(RyPqlg|aIHgYw(w-xTvM?11Ppk?-q6IXG(yt5#$kj6FMFD>CH&!8_2)Z|#@_t1_aLtufA2RA=Nuq%+=WgToSGXa1H5X}w}"
    b"eF$MUCIWXjF%>n;<95OCC+5OhGn@OVwPrT=&(@m1n7f6T9p79SaAl`7kJ-|bj;eYLS)*!5z7b;Bn5N5MV>)}#K`jNEoe5P^w~EJs"
    b"X=;ItppGd*a8L}>b&uiUXSpND>y=?Av9rDuMA|e}F{I%_*Z{m#2!~}9T_z9Ky;byFnQCTR&4<RC*;?~wbIo7u-FR&j#Y}K1AuDnc"
    b"upUim=JM!3vKH;GyC}@v3b;M*;^|}<^q6Iv-yN};=uslOSRnQsb)KY7DT`-TNNtAPfsK?}<00!S@cJ{*8XyC?s2L6SuqL<c8<i7P"
    b"zuynYg^}i4R+{gaY5rp8rfRq&li5Xg(9AP0j~kph)3Qd*7vQwJ9ZKLughvDxuroZ9RDcK`MVRmk<FF;iLO_fCvm|$LV386;Ylsme"
    b"g;J({5M7o`Qn&%p-*iJ3Kh~<)s68Zevy_S!^0XPX?UZ={mOXn+mVY}lS4NxJYV)z#X14n?v(2;Jx6K~h@|wOx&}|;zH40`BFVMNA"
    b"oks}`xAaZq4e^NbJ}9Q@?EDlZQPgM{4!5sCq=Ag$&L)#vgzP|ageCH3L<N-Z?l4zYiNuoQuDIkNgbM74A6hGL(gnHlZ)Gi4Mw)L~"
    b"X})8o`HP)fjM<62p&zyEc}U(OF&02GL|_(v4k^ppeIjp3!80lo7Q0R>qN<#AlDjv5Xg@G8gO#a_Jt3%bIJzK7!g@v&x+_urz>w!H"
    b"@FUgl906K4;N%l6Yc6P`vu#q{Tkp`7k>*=gn(vrt{$l6Q57>r1l^Dc3391VX<(Nz1WXGf$<@bg?O7zSGpzaE>%g3?MdpD+!<*=w7"
    b"={QMv_Gy=bk5+svUk1xx%lQawD8h$%0Q^ASqcoL6px)6xl7Gj_&*GhmMs2G3t@iAdmF8<^n(x?Y{$l8kn$lMWu?*Ohg08LtFa(cg"
    b"RbW#>$gNF0w^69U{@`;tJst>bpe>O6(Qny7l!_R}pjM4K<Fp{(+Il=H@Jl{aIJk{b24sl+!3CmD;TG2&6A)9GFp%Hsy<J&pzGkNR"
    b"j-BQ&h7Pfat%nkns}Fpl{%?x(sH#^G{V0#c%^nI<LqH1hqgp#XB2dBT$UVBl=p)1Gj%0xAb1<jOYv9ycUXKWqF8M9)NQUFB!Z^Uy"
    b"?>~ld3klUBf*|Qo{d<+pm6hgeW}5HVY5rp9mWJ$rUft)1?z5r|KsMqPgu;q*gGcz5tS#GnP+3G8y60~U3<egS$b49Si1Y(cz0HFc"
    b"6r?;~1|1!{o{%axw1GoAdJeg9dfI!IpO7MAs=GEzpz~&6@!lJAVWs(+ndUoon!gyjB_W+?TG!PZa0Qn5m?Tu#^XLkp#4RbxJu)09"
    b"@hs|@Z4n6jIUzAa$R9W9!NqkYh{5#mg5UAn5sI_4KeRt5B#F<UK0M;}bviFmISn>A@mww`HbvSmCnS)+)%?~d@XAW_H8ah3>@<Hd"
    b"bc-Q-=T%NTR2HZ+$Iy5q1F%TgTH#Qs>3+K;N(~g0VLG3Jb?6XPFntgv9xhmsbUQJjAEE`!WW7Rc+xkXi=3*A=@&kIp+d?}t!4cGd"
    b"44gx)?V@B)r-aQK7vfuS<jP9(H8ah3>@<Hdw2QpB?TmoIMhSt12DUGg62v!MS7@c(Bd~GEWlKb3KpxJchy*K1;|nkJ`Y1+_@s<uu"
    b"8@mpYr@`!fWTZy<mZcat-^#&nRkFCCApGGs`C~}iwbeOIcQl-T?|fWXX})Hr`Hr3DFNSXCV>DeMIO6<fK8-wCQqJkJwS4ofFk@<W"
    b"TV|{cA?Ti2FFQRWJYk7pXFUXIxem&F4Rb)=f%x)A(Xm|TTN#KsWn4N?c~DD4_6!D>n4JAh`#6+U{7u}+STnuVGrO|Ve9cVr9Xrim"
    b"3>`u~nv0Njsg`X6s)t@kLRz%u#HOVDDb~P$J0#ojK&DdLI4+0N;{iB3psAM*iX_A;ofUDT1}d64mlWRV&{CD0DL6^pkIE+A!P$uv"
    b"Q!fo1YHp;BDIAUmcyp-g-Z~x^R+_JwX})8p`HP`j2pK(9*u6_qK{8ZKQG1~~0+cQ?*e>P%2so*{jWXh%Qa$NP6ge;}G3$Q>F2j;p"
    b"%zNZanSlUPtGWge=BL?)u=4z<_rP;CDey)Bu0b(~2Sk!&d@vIng;{?;B^OqjubFASW2gCxp+lo-V~Sy$NO$UC6iqx?Y(fIKW3^sB"
    b"$<2a>1m60RRr%-igs=i7nUv(e$H8dhFG^BocX2}4EF)SXY3W}&XmjZ5*?M3A20U1mWnxeC8If7V8?GmW7dqJY`es*Fny;B@zGJ8P"
    b"i=jKXQ8N)Ow<OVNEdrQVjSl`FYWCp<Xns2$a<(9P@RWO}$3x!R3SQEO15FB@XT-0OrcMJ_q~adT0oF{F;X6bW^*F9z>tBhg_KpKe"
    b"Rxmg%@F3OJfJXelwDkM&xUkZE%}nzhJI!AV-LjC*4vdN%8VG1Xc;=BAya3aJ2)mlSxlfAPBz#M7+m?EIK$uNIg-xn+@Ei^PAaArA"
    b"gQ)DZS0fMhs)(MYwzptQ!(ru4Dmpgj&=DK`Xjb2853j==`J+{`&Gz0>#g&!jYi647*lGS^=$41<XxG5rJ1}kZUV->a<%{S_LM~A*"
    b"O1b&Oz_8A|y83e7GlSTVE}__cK%PtL#w1yuwKy8m3^oylf(c?dA`M*u*dY#ifJbds62dSZ07k44S@Y%&F(jb}8xM5QzaEh*E6vx;"
    b"G~cn){Ke3rsisMY*urLEQ*bZ+5RRMtDjGwOy2abYE)P{yzR%d)=@Ef~8wRtK4x)l`7$rn<{{|o(y@u@B4z_g#p&{iG#Y4fRqw6FV"
    b"B5O0)kP|IxnxJ{57*!hel1qE*h+J4{zGkNRj-BQ&hHg=0=PhtSk}p0aQ|rJUd_!_xH-Mtz4sKU7^iN=IK$qmSt%`i4FE(zfT&w$7"
    b"jxH>Sjeeuj2}Pt%4-k=7BJBBSejL1)piwDpkhas7f+#B;c>4WDlI!0CKVMmCzGkNRj-BQ&hHkkk2SkpuoDGSZUUy1ic0*~cIr&ZP"
    b"Vz#Ttq9Q8dA>fGVbgm0K39>R$%^emM6NpeKu9+5&LZwuArJQfewJ!`brP$2JpW`)N!>`yefN*Cxq@&}ZgwgH09NJqmnJX*J*UU8E"
    b"vD5s;(Ct`Qw?~gc0Zp=`jAPA9CdN?)Kt-P<-|vM`cu7T+8#Ch5W71NBF1WPg)RT23&zW=s+vi~YB=2vlSQ^6OlHpslT=LO<jlr55"
    b"-6|0NC9)B6)NWEanws8vW3H?;Uo+Eu$4>JXLx=R?h7c(+U<|OSh;R_BgH-Dfr-G)sy=8-q48M!Z<@AB^a8o(B5so8*1el7Qqa23j"
    b"3qr%mDwXUZlE?>SM>&^ck`I$T9qhq~mSEUV4MLIih$Q(AtZ#2UFjrQZubFASW2gCxp*@o9T~%}nf$PVFK(bZg*do;tJUDEZ#ru(@"
    b"1%&HZ0ZQ?-XXe>977t2&j>d9bL32qfcR8$3P<9`Jd#e&~n`)ugS#m@?oLRh<|Gdprmwo_Kc)7NKv`19-Drgg=P*54QG@lzO=up3n"
    b"Fdn^eaxM%vi{<8X)6H!Ar>2`{+v{7*H@*|&lDu0z)ACVRKm?zrD$+G5tM<*#3H@K)9%#OtPH^OMNNh#D7sYuxl#9q1BE{rqHSaf("
    b"*@p8O_B-~3-F%1wDqc`OCsh%0t0OBBJM8jm34M78xRk$g)xBcQ>1)Wx4a;AT(1q1zG247>x0wz9%x?2+_-(s)K=ig%VOd^PF8d73"
    b"o8$?!s~n#O@6SC}T(rm%>bro!Pt#r>mFy*C?(GAW!LT4XQ`9!IMKh|~Uh*bRg{mW~+;f8w{ancy14CEHv=A+-i#K5iXiQVa)E*8h"
    b")bJ$RkRKTQddQ`wO-geVO3JrS(xv@oae(=X2h8k(&plwCUGRnnhD7R?0>L+?#Nu%K5}-)SGP@|*O2+T+f@CGnX4t4qq3--tNnouF"
    b"F2j)5Kalj!!a~)?2n=2KC<nW)%H-n5hPa?AMX#xWe7O#x$04EZQsCODmiihbePqw_Ee?ZAE6vx;G~cn){Ke3o0*!_)axJ=rPnIQB"
    b"d{8kj8oNs18GX5ZNGfbha$<8hr8k#I9Hp*gW3uT+KRTR?3qf>BxC=w_l%Sdwn<?@Ak!Qs$BoZoX^gJ5e`PGe5ZNNmc_dJ#Q6pp=0"
    b"`ZXVz$OZ*;S1YU4uP5fhWV6`(smW%x*?eTQdA8czHhYNTZV+0Q83P)d%oA+}<%E{56o&-CQf`g|Jj5`(#jW{xp7#`0pA`?vp?suO"
    b"Rt^p+9bA<?<ExOH1v$)6{#QF^JyHxN6anz@@(UqI%<>+KIs5&qQX2mV<UJjmlt^CUJA=hbTg_su`OsQ3n`{1Tulb9?J>HDguUr`C"
    b"YeDx?Yt6{YB8^`?q;gB{u8(@9uKxeHJC`Nda^$-HON|3vct3isAJCM>fn=;%8%Z<vL`KuU%a;R)o4`TFBjb)Fip{RNH#5Th;5huT"
    b"eeVb@bU3O_@i7u%CBDfOtE%pMV-(@V$gZrvug+DJ*jU<x=v>N<rFkiStex08LuZh;GT5uSGBOhO4lHu)xQJujZDs3+CPr&om2!FG"
    b">^w2rY*v46v{|h-ADL~w+HKrhrIvFYZ%b_@S1UuaAQ4SR2T=knEo-Uy@{4#|uGy#vs$%WAuLIc#bkP8ocYbVfBt2D_S>cqKe3{&t"
    b"4nzfXt?SvL6^@2`Lo0JDSG`Akp%C8hkTl6BQ;FN$n4w8Tv8%l^hkR<Q*^D(GT5DEw&5!LhKQVY5m)S2yVqD$^c3CCuVq4Bf2;`Z$"
    b"Nv>8yc{SvCbnTG>2qheQJTPoZA!?CkjH<Y^si8w)A3Xhrxri;H7S+n4tlFk7fLHM%L0(Evhfd$d5-wh3xmtNdrWZ5Z=RUVf*PvB+"
    b"Xu?|w@iTMHX78uwn$_MPn`?ezZ_jH68EpaS+o<Atx`j59gcg!GDbgjjzD5G)S(%}+VOuydjJP0HksTt3Qg2(E3kR~VAkJv_mU)GR"
    b"&O)&$*Y(=Y7x(3)EYwo1?sPjIDqWi2cZJ9lD<eT-!lg&xGEMsTV$2g;&1S6m&|0&aYkq96`H8_J#>`GK=nc5n(KQkyh<X&=WWhl@"
    b"IIrr_NDe1I*Q&D89W!ARq8y_f7(>*HtKmuE%~hQ^qO1H92O3>DkLb*HXd2k{%KYc#MXppxqGvxI**F-zFYpJr5<|Z7L_Rz<&&)NO"
    b"y`P$ER(pSJuK9_*Q#-v&7|H9B<ZGwEydBCy+Ex*zQWj!;dR5mE#zDvdx^~j>$UqVSv#R8Mdmu*&HCOoya<|vXwuyp^<WiRfbrhB;"
    b"BucpOP@uK}O%jBDw>veqWQ9KM8>(K3wY+<a&g-d_=C_$?evh5zCx+g)Li*wmD+Y26NyaW0QB`s=kTO0cRO{P|U13yQEt`zAr;Z0i"
    b"iUKS5Zi`n6fvz78p2*La0u>btWoK@e10ug6L9H7Pj;o4Z_ERK8j7UM=(Xyk$iRsJ&>|3GanU&_ZnQ4BHo#rQo_5(7=Y71hXVsL|p"
    b"P?8p?cQR=Y?C7q=@M4~##4A8KYd!Ck1>PO0@syMG=IiF*1WK50B$@qW)TA(g-bLQl=(bam<;}9<KLj}Uax%fiDbMhZC1I1?A|-o?"
    b"BN^O6jrFZ#^2AoN8EZbY)~x25AKPnwV(`dQX1h0!(-}j~Xyvk*Qh>U%B@>)ncCY3s^bj)51W?S!BLj(cCH03O&mbMKd9em=R+OgO"
    b"B-KRjAqQ1)GjT}>#EXqktB~}IE=!kEgx5RYUpfSk0*V;>so~bPHNVxgduFcL?ETbSv)cP(bInie?RiR@TSbyMGrFSuR}3LH5a=JL"
    b"820F1qtf>va01&4xy2*aipmbHSE{$lg3T78mDX7@J^3bXa%#5Vn+KFwZ!7f?kVk|eBD)K>u#Mx8Uy|3+*O@aSTOih?%QC$@`P4`I"
    b"?;MwBwwldY^P#n7HP`&uUh@-!N07P0duh#On41v*kq>49763&gwz0WoUxn2G+A0b38oDH>Lj$nHRXK?W>mjPNO<ohd9|&IMi_G_~"
    b"LgGq)6o$l=gvhZ61@Vm3BX9!e-H%2728<Q62ay%}kzBsyFb#FTP}^JQ=83sxv-eYT&1&zD%{4!<w~N^+XKj(_#Q;4>R?bAe2F+%&"
    b"uV?~1ZMW!Afl(?T0RyAz@u*Op7Zwu4cQ?5J*At%Q7r_v%vcZ!!kp`E<e&+CPLp{hVgw~!;@Y9|H7N=yt6PN@oEX^{B*ZVnv--dhO"
    b"t?THSt!6XUd}ys%%{4!^*ZjobA>HArnjP>`IUWUC28(7yQ;spmE>d_FS2!r_vw;m&E}G*(LB=tv_+GkP_GC+;i0>)vy75Sz6&izf"
    b"i<xw|V0%ZP`?8ZG85mH*?8CgmS)r1bzl8mWl%RP1x7J&qT4{cpndbM{X?|j8FNbusH4yXQMWxo4qDmrRrJA!oKW7}}U=;Ymn@Ts<"
    b"quPlF&H)KM1bDkomBow|C-G}P+CkzWg6W`Ux2yt<He^cbbp-6$-;r?5!q0s#5IjisZa)~XS4*`K-YI~dT4{cpndbM{X?|j8j~SFa"
    b"3?o_Ems1B_AacWKJ4@{YhsY}jLsKR4Z8^r)pVEJtG#QG2h|4@rCSRt}au`uRxs%C@59LQPiUIscS@m2buCtRJvT75!yrlykbRbK)"
    b"cRDRpY*__GQrE1_REOwutYY*#Q`g%IcAL#`^SR|_HT^To%~#Xkn>QmACBe?o@RK`+G+pAHbqbDRqe=xmo+hxQYEhYmBsDsX>?7<E"
    b"P*6c(dASoaAEn%T^Cm^13Xx-5cJU*sGTNNt+bgg>A%`P3ervPMpqpY63HF61@mNDwFus+!KDE>QK10p#vDEy;)Sk3<@#P@du!N=-"
    b"pwV~Cf7qbmfIMx@ayD`Vz%D^nxj9cO<m_BYhVOOnE~-r5Hn52FY;5Y}K_fu(4B$@^Pby16T)UH2N$e%c#@qIXI1e@K1aaf9LQyqR"
    b"<VD{^g~78jTBkm3FCUcWMw`v*&y6;#)#f9!%~!ikd*|3x+9`6&!PnamDgpr^mykt)PAWIAL!XzFe<09h>IG-`DZ6Vbb^{1U(&MPw"
    b"J=@<4EbWO64Ndhjmm&dWWVFt5hXSp_)#CXW$n9aZr!!i&_5rE}@<|q&w>fn!tm?rlE@eYpMj=kuhF|~(f#~b&7t?bGn9T#`H@U#9"
    b"KKRrH=Bp20cR}yCXx>Z9F~f2Tz?)_v$#08dIvLIjVaO+1!Ie2Anlts>Wnq?1cI~O~A+p<s8BzCttP~rN56u!8(j<7?B03up;gYW}"
    b"48-?H_^C1zf1bBG1Ya`d&r?yGWYVK&>;bJZ%vq0<+!emR<6$E(c+z%x<^i+2!2Bj3nAHiN`oMg3!s|ZZK>hKb|M8Fi^Iw1b{a^m&"
    b"kHQ2535d2!OKGnLdk{^k>$E`r%tZ7-*cXlHw_bi0l{}ziEbX=>fBK^n(O4*-<&AA$TRw_3MyEz9(kg#t$-DSeiarhgQYKtKlnyu;"
    b"*C@fDZ2?w47L~!KG9A%ff4XRs0gT8_OTb6NlOyl6h4SM1(GE~Oz(m+|&Yuivdd!zqLnT|Ok^ZTtwz}9X0Sb!k#P_~_Yg*4%Vt}~1"
    b"96s0ahybccDYS$L{mv~bmRL^w)zxzIHaVln1-HwWs*%bN<q21}-`hnKlXzMV$nhz8m{@HnP-0&FEDwiO^~wb0`o};A<(0FL;jL$~"
    b"e=Z9z5|qah`RXb8LQbAh<<M=eFestW0g-p@Vr)Pml-D3{UK*xWFqbJG4h;l_0a^7Z@#f;;h)$(E9xFA+<wujAHMT(x?q!H4KIFB%"
    b"er8R)9#W{KayZ7y)(x>ks0Z&#k{kkm<Lifx&(vKi$DMQiIdF8W9C0QNj}(p79JL#`d%*=c4PLojug>*saVM3EFM9+6Q%-fMaIfoU"
    b"0!Xxo9mI0^$O50J)En;b!oULRVQh^D|AZjvfP+$JThvo4VI=VKu*>DoBp!*sb2+`Cv?y5E;y*9nlm@@}loZGvLQ;T0PLY;}qlY}5"
    b"ye=mjz0|i>8$*X@+0Y)$s2Qy*L3(<UYKS5Farr^1;w7Nx^$&)L$iqvxS>G)+knbW1n}ptjf%<mPpLAc>OS)s|d2d<tAA>(a4k4;D"
    b"w(Z|PK(S_HXvu}k^GmP*y28T6<vF0Eg3?wvol$wwJo42`K+@B~Vy9dQVL1>z$dS_0QMvdSsV2&pb`5V;mv}O_#o@WJW5H6XB#5W?"
    b"K0%z3<ZFJFL*QGYaaLgkI9(s|0-~aT8s+{)t5-q}i8I%?+HeC~`10KLanMHT4SakT(2b};(Rr6=Ac+xO1&BJ=r_P(u64K^5w9C5}"
    b">3YLN5YF~l`NhqJ1%#&$PaPvSXTIJRZ0aFkM7DQG1yD4W_p4l=AoQ;CkmNdd;SkVx^@`#H4?&do1ZYt{1^o!@1X%s`wqTnXrj90G"
    b">u_qSQeGDzz1I(I2w}_HBp<pz4>{MQv(}#c>S@8E6#Xl^)2xAATlxPXwL_ZIn|%OPuCYZ9U@Pp{okO;qF%*IQ;b}lirh3#lokFMs"
    b"Nmi>AR#)dJxVK3<-i~J#9u<bOu3Xb2G$1Vn=H<@}0Yg5pf?U5QDUoIbN%b|-NSemaum^f^pIrKK5m<_aYoZ}f0IdsvYKI&pDxk#{"
    b"cYZ-E{Vqnemq=B~wAn#w`D&&7T4E-9k(V#qbiX8~aH$Idyy@~5lxi=((vyEjImCLYZ5I<6rDZi+-hegWpcDj^)&4{O`mg`@_TPW}"
    b"^^br2@%KOM-^l$?jE0ozfB*H*|E2%Z$|n~31oAKc?XQ1~e@jpBe`xh&|E6h;WMedZ_$Rqt_&xehPMK6BI;v&+pLRZYd9n1L$mf{H"
    b"mhpFg{p|Xu`jg3`c2M#k)N=oGd=tt|-3S}sBsG$TU!OhyS$_kkomEu*4gdAezy4DUlTVR9{P%zU@ptI>|M>U+__x1$jo6b)WJFn4"
    b"WF9RJPDl)bKyc65Wc$!QOT`Vqz#V(W@_gh!<rQ5gjzww{l1DDsUQA0Nv@Nlk#>T(~6_)xG<q(R`v59L)Xx90CQoZ@LRm4;g7GIz2"
    b"aUTEwff>E0G>JatX|o$1=+^?Jr;1G~S}Om}lGVJ3PA|YMQJSl#tq=)7$XSbPyuC@JD!YTwm}7G*P6cLUjblQ^eWzfcipvtYJN4>7"
    b"H84FJ>u2J%EHwoq;(^^Z8aSZzXLPlzf}oZu**SDqe)FQ%_3{kj=`cLD*bI{a`qxiP?iNc7x9&GsJPeL1LHmxu<Jb(!36DgOq)wy{"
    b"9)g3IylzruL>OM(n}TFP@)lo?bTG<onQG@|m$T_N_8%Zrl1hO%7=I$)As|e~A~o`u%LJ3lMPI>CJO8Ph7#4pEc0RPE4LFq8e=U;8"
    b"UC)5q-RhzpBLx`pH}b@6(SGsTg=<_o@^L=9;~?#!?PeIyJTl$@>eZjyK1@fnfUx7{+Qg47?}i7dM(Pb3f|u<c2%n*s0^^)hDLTns"
    b"RG%x<;5v~k3mh*XPW2oG$hi^a_W6uzx6pG$lq%y*vXzZDo9dH6jYqF$yd;uKDcfq&CE0~z#w1B6*e;MC0wP5tb_!C&+r&E=hCU>0"
    b"u&|61NCw+zK5%y2+RqJ%erSdnhz0a5S~Ql3<dx0o)YpDuzZni-Xer?Uv|V(cc%VCgI>vIIB(WSJ>=O@k2Xq}d$ZlV@e*~sZQ~@^+"
    b";F1<qI)+ZNm_gr)6~XwzZKel`u@BuhUylb0-CdCNBmx|-ylE1NyW|VgC(7ZD^YD~+Ecx7mU$7IBFvt~8OD{?+AWs}2pf#0p8QyHH"
    b"S)<K2Sk<J+P8281&-=ZwPT}Q8Nnb6R>^rqR^@rRIHiuK1^Td2J?1!KlfMwa2=I-Xpb>J5Bt%NlgVix_3VLrIS1h`@R%s2MK-?rLM"
    b"urq1d^y$_Esu$}4tsJe7`P*yG_p}#KEzHHVTQj=Wa`{#d`!)^V7umX`5@b_UrJ7G@GnCvD)b0(=F=(y!jg>;fjspkSum6yIE34SZ"
    b">~F}QEzlaewFS;0QWIFzY#Iz#24QGus>T&y7~`~pV#Ppi8D`#)yvVn|g}7t_hCKitt<;1Jtl~D<SN*nt@}@gO6(9M*s3W9=W1{MH"
    b">s+oLe|AJlW4od|!ZUT1YdvkC6m>*p#jod1mg&G_M+7^9=yU`-H0-r3gsJKX^vhyaRKdn)Fdb1YvZnVtuqRT?=_GTL{7J57`o|UR"
    b"GZm(!Pg!5(EQoA{gjA4bJe@I!fi%L)dm+Y1@wrJ^h-aPn(!wa-?WZ6}+Tjr+lqhd0SAf>Zl?r{7-d<rsf}^Ue&9ovZ#T_}pe68W2"
    b"ARZ?`9jm;(krISuO|r*Zxg&e--;wTfC^m&7685nR%<ut%QIIwSAcFqvgIvdJw)jA9x)mePeE=_k=Y+^lmHfyDaV`t3K2Sb{uko-u"
    b"L4K_`0VwX#3FRtg(~s8N0b|2iN`fwThfHClJe3QPYf=2<!>ijF3AGRayZ#8|@d%Ft!G$_Of=>a9v43aXfX;DhW<`uwh+kBF?j^l7"
    b"l5{i_oeIQPA>`q8dDCwtRew(}z>$H{DEDQXl7S#2wPC=AEoY1IU=8T-+?cv-&pvpC>%?Q|dg1}oUErbAPNc-mrudQvB8xwqMzP}S"
    b"8R#A$ghS=zRTJzzA4FIKN?S6M?t+MH<&Ctgz3hUHzwSwvhhIUN%Onn~>Y}&?tZ<N&SnlK(w^0#(7Xx7~I??b+VM5vh8L?*(u+?29"
    b"5P=<)W|7RWP9+T%{-K0sd$lZBRwL0}a)nBhnbO(kkra6^_r%!mHIlT*8&V-PiW3n6fQ#WjBu-^50gJU!-5@{j;VoU4FIt0D>3&&l"
    b"5V^+=Fv9~GMp-B<#kbov^TY$Jv@TqN-2(;U1b!j=H*b4@6_E|QhzGJHNpE`KuCCe}QD6q-1Ng8URAw!aZAnblT;^4RLU}nNsCRk1"
    b"C%hQbC2^MA^+DMQJDz!c4J7NaG`>@vTw0YiP5BAA>*PPy>>WHPsH}>XilHc;DY*PN`O2()lqm$!m62#MMyjNk9;lUFKt`qjLMAN;"
    b"T)tsLjG@5oJL%vF`v2GkX80iMc=AmjG-tW%BwBrapz4E$+$nTFKkxzB5_sRG?(IIvG@Re`!M(>xn}HQYAb=4vDv6iWr6JJ1CWkM7"
    b"zH+KmWDqf=U{4o-@_!a(DpKBJTX#JSDzOI312n&5GfP4=8#3Tt1B-r3jiq~Ak$wzJ-CW{sJQ{haX3`q;0wGboH*J^#vK1yz5bmxO"
    b"aT}as%H$0LPQRsqlEg+2OaE2oO5FLx17^4&0{{P!3k-tW3(xd$fn+=0{nQ1<t!wnd1ucS>eai*E*y%L83Q(c5bJ7UoS#EzYCt0cr"
    b"t7-Pj*;RvAy@g+l*4xpNhz%naU@OW);E6kW9F7@Y%r;&tk`1=!<m5|a;Sg;{OWy8+#FRKOPG*}d@A$|;j7q<N%1L(K0g}xkOBz@h"
    b"bZHA#=;v|`MR(Jvwe6}_3Y!#;pv))cn_)luCg337x8HbX8tb`I`!oOfBm0e8E8k&1u(mhtpDT|^IWxsjx_F4rtAaTdg9AzdST4UR"
    b">&f-)puww0?nt@x<-STN`e>Gvw{$PVV8F;x^Q3->v&GH}CS^Ye2EQFAr)x5Ss4m_vWBtb@2z%#rM5-rnCUQ5_ad^b1uqjAV3=5%K"
    b"D^f!ipwxp&s>Hp+#9{$zBK1PcqOkEN9x&YnnXMmrzHhjoB&uW3;w#N(cR^x1HU7*6V0dXzwB=ag0_))ne#-?tRLwqnW5qgXW)9aY"
    b"yr5odq(J6+K_5O?N2tgxBN$~*%uMo4L(Uz4$Zj0N?(ND(h6qe#O!rVOIZ7pcuu3tyC`N$ywLt8l9wid6NZ5Z&E(EEj?lVz@kGOck"
    b"UEIn6&S7sTGgu4j$s$0ziee|7vyC{Fxx6Gk!M5W@!ebwp?u1eiw@(k9P*E}X>V%5M5pA%xuu-WK;Pg!pw>@=&B+G7f0t>!Mn^m^b"
    b"!PB~yE8u%4#8kg)GIY`q*H{WhwNm^UP>c&j6IVy8#fDeM$IdGz6HAZ6XHfwW;({!tr}hTpHg%P>vRSU*VyAy3tcWjloOH`}T^K|o"
    b"3AtZMJ}lJxldPrEFP<?U^8Tcy&)ucsU@%y@@>6a-RuyE0wjJb0*SA%x{|emxc&eUQZ>IU7)3&~EzR7E78Ro-5RDNi_S*eMq`E;7!"
    b"GJjry9eql$i~7dH70AX0<OgU7l3%>Yga&&?K!rixs$--Iv{{*{J58<`eytaUlogOKK#($;gxd5jBzKl{-L5qt?fWEwjfNF{OE(Li"
    b"dP{M(W~63feo>|bs9|LhWRBeP8AkZ^I3*Rg$!xopO$G(^Z|Hh#J07Pe=9^(Zz^|?;^t%19douJ}31zzdy#LAl#D3S+fBbTuu%9y%"
    b"-?P7O_4brX&MRRPqVonV4T6+aG7Wiwy0qDgDV1F87IH7-6;J0WQF2K7#=awlz>m5W7II|3Muf>4#_-f4h8eWIwdPbb1uHBIbR6Uz"
    b"7?V=kFC%d%IRg9!l{|eZ!I1_G@4qWsdd|Qe&K2skt&V0!N{`LjV=nc?bTe#c=Eq6>*!E$1Qq8$fO&^v+eEz28J%zf<XK;)l<Uvta"
    b"T+!eeK!_LYEIUqrzIMw=VqZWu*mx{<BI2GXLpO!II0>`sxo1j@?Z6Jh+=vxtvYcFLJTE*B2G(4ZMCCOoN|!vf#GRDDH@e0%X-V{D"
    b"z_Lt_lD3egWJYZ3X_B+R!<1WJ9+uy8KzhTWIvbBf1CQ-D-2p78@Mb@7Kq_fu;KKnG2`Hw-%dEFM0BRxaAUt!xeK3D_06hsgIqRWP"
    b"2WWEsy#s=e-!(k@<S&A=qOqU&UwW>P^Qo{Uo!;zT)=viN1?VCBQyV!}7HAlXAQTK?|JI?Uijc_Ys~tbD6EN6ftin5%CtzwTtc3-+"
    b"Fv!EC@V0aN^){P+1Ptvd=3o8ez>QJ0$XO1PmvqTXl#}OEw=)xn@jjwAcsff@>^8&jq&yCi<6e%^TZRw2K|aOaohu*MJ<Qf2%{ylI"
    b"s5E=#0T6B^;5x)EVK0W45L#oJwW+-}h;fQ>pdxI?5HD$xlo}PNqkL5mD7z?I(?yB$tE_89g{Pv{!xE~N08)9YL5L8KaZ(=BR^6Jt"
    b"DP%>b65;|_#@nws1hl7U(dz(bo5TQ3mbaBTwPW3TBW_`p2xgLeI!jMHVAKUFnGPUAYW7`UVYr}56do~jxIiKZDM3teL!dC4g^7TC"
    b"p_E^^&4UXFTV-{DWi~GL@!Br8UUDyJ8_`PKW<|pTrCsrccWkG|C5k=|vMDJRuQQ%{^z&MLf!}=S8={is!5yC7&BP)Mko%(IM~J5F"
    b"%&Vw}<^+;(#A`~K$VySr?(#Y?Mm~>)ZGgOl>oj!;{Lu3nzZMGK9NMp8X-1OJtLkX7D-?kaV1flH+|qViA;2T|kS$lToUU{D(0Vh>"
    b"m;dkz9JpvUziWRt-|>z4=5A!gKexUcFXu^WLBAJmkF1|+hm#=^Jx2Ld`nxKw$Lz7drp#n7zkJC_qK_yMsHSq7J|w^dg;>t}89=Y?"
    b"^zpPh5DA#@RyHKTVC(Qy+ar06C-VBThXO858ClwlLK^Z%Hv#&R#7pVp9cxKX0W7rVi?kJjfDU_vY(i0gb(?q-&|CG#Q}xURX7~Ux"
    b"Zbzdi<eg$*Iw2}W#aAbg${w81eZUY}4l+HR^sNhMz=zcZ6@=C1g6@F;ozyL-O@n$kptSn^^rg3*<oE%0b$}Vrj7cmfOHLXPS&L7}"
    b"zNRve`YPVb)m`b2DG_4{n0yW6m#yal2rL8`5Mr5!3YdaCBQ&mVASl;4Not+pK^5q%meO-D3e&`BC^7NwR0I<WN|7RkaEU6jBlX7`"
    b"s>F7nbv)IugPJ70$-4cM?O8JDp%cvTLX$VwBA{A!GM@)d=y=wYmUprHKq>w~7RUJ(yzYa-94wZlm>Vw0^z#kj#l7r=NyR^K2o}O8"
    b"%d^Q!Ajd1EYiyFBGum`7Yeh>?2u*iYS~}rqC0|2wT>=sSkd*dDF^j;G#ZgO)R|`HIN`xqHh$^eB6BDTVh=9s844Gb>$hUHDR<e34"
    b"&xTLF$Ft&9v9NG_R>%~hEa)dVNmJv_f73|d@)<(>%yu)3N3S&7&y63pr{-(?Ew&HSqax<tFny5S_JN*7P)!0OK#K<324d-K{peWh"
    b"&&a^<`wV?h_JgaFw9TJ$b5vjDj-?|E?6hohxVl0gSV2mYsRq?^W|0Z#uvu9547+BkXU)jOkaEoFg1n_}l8#GS7!*f1!yAJu7QT7y"
    b"`4-Es1UahPOM$uZMtZ~cZHV05XAb{|#+zw<%t>K{aX)PDnLn+k!2~?2`A@AM#!HexQL@zxkBlD~dDIP7bOi#f2!}RGM6#H|NGe+>"
    b"5b7)R+N|qvQD%GEHqwm@QVa4H<)q)0C?&!N))3p=?r<KqkOCcsylUv4E)N~h0l1%}m<9RKJR2=a>o;Xf8;L*!A3G-umWd|QWQfPu"
    b"c3z%$0~88WD%}tw-9>%m7qf$Q3`kF0VAKbap@KteHzYx7Irsp$+iY0geV`TW=7Zq^#6=2yj*|T&7g$@v=7Pvwzqz1$z#%Un@v590"
    b"043136JbrCkPeZXjms2nmCETN#gh`aNUXQvMKxE*3M7<T`N312Lz6dy!bG-&Gqx?rF)1rr739fb?z7W{bk@g|&M&O5J4$sx4V9J7"
    b"xdC7`yvcKs4fKREmCn-1Kz5VZ9b&Q4t-ld|z6`HKxy7vyBbiZjux7jC_U9Ah&9GifhnU-4*p%P3ei$!h1;Gh$%V)N$>F`uUuVNW5"
    b"+dh?nM~Rndp&<<%<(gyk?b)ql@vE}9{z_|nED%>(4h%t$yrQfJMWA~Gp&M`FUgAkamTXPlquDKyOA)#N$ZU{v_r8|(=_?9A-aV%Y"
    b"1w2k8*OV$7gxpxEf(lUHh{77lbgTR;1Ye}mVqJR8n33m^yte2f=0^1=Ik5za%e-x_6hHQX=}tg_FUX;SV<Vh=AZ6W5tEUfGq%8{l"
    b"T%uHWfm|ci>w<&5XX7Uiu)UKO4*;N~TacDZ7Y78z!^$1$j}ABh=_j(FPwwRLN+bd|FWDTVRITA}MKrK?@nVcZ|5FJpQaXiwh-z4r"
    b"2n1d7AF_?T`<WrrqSalezyRwmB}3^+yoR1>-MvFw-lGFU!h!N~uaxypq2`$?AQ1C&D%tj(RgP0K54e%x+Yf6-o(K>ChS-gR@N(Ns"
    b"q($r6_J!`p>xnZ=_lDGa2s1z{m^Quh>5Ss%<ujc@&!yhjFj<gM-4&HoCv`k}eBuj#-z2*Gg8Cjl=(s=_)D@7SBsSSy+qQa#D^QL6"
    b"R$OZc$42lkXe6<aoOPqytE`D4MgM$dVbs$14}H_@bj(<mma94S1WRQU!iJEbuZ`Y8sFRx(;Dxv@qu6aq*=EG->QhL|&m<OFMwJA?"
    b"tO`7)nPLQ(M>0U2GzX?=zd*wz_ZKo&Yv)V;P!fYI{>wKN<qW&pLDHp#cnV?9JYj|_Xass)QP^>x-4n!+xotH(0THWb+p#VKpY8|C"
    b"8=UmaglDc$<dt1q0k{*AfwoB7c2Ced(6#o<2~$S^d;WgWUC)=KfesiSix+4^QL~`d0)J?5F9Fbzbpf>yTsaC;WfdZd+Ij2k5%F={"
    b"CV|YVVYr*Oi{_E?%4s>F)$leyH39q&iH8)gH>p5s{<V**h-<l!<c)V@#K7jNE{^11vNI5%fhM`}dM~*W*Z~S+C;)Fdp4sFR7!L$)"
    b"#CqI%f9w&{T_SIHW4}(0HLas`atWzQwqIQW4hhs;u-vF_nWM;Wk&Ip9AOyL<0^$>opg%pAwueUo8#=eDOVTTl#KH{A0&Ic_EuI_#"
    b"!NNBu?%sJvkz4o2=;2d2QU@cRp^F`%y}DScJ7KzRXx#~##=&UpA;U^c|1NJ2D;AcnlszcV_p(y==Bh=Isi;q^+jNv-4aBQc@_{sa"
    b"j!^Mt{gB~vI@2)Z#9-%%gA$P#4(MI}X2>ggA+lwR+Or0q6zwjyK|rm#e|tJ}PrPBeJ0w&|RxcSh)H3emj;#I2ukK)f&I4b8#OkXH"
    b")f;kBpf<%KKXZleyiwhh+L+!*&Gu<MHSmI}>^f7r*X055wUaX>dHe=uHFUHYKgly>dg@UG@~F}9uK>lduKU^`8f}NlYHV#su5UWZ"
    b"Sy>H=F2qrB?*JOc0gVRM*!lpnXPJ#xRx$w`ZM4ix;+y!FY&G5&QAvgCjkb1~TNqx6U`v|^EqiF?B%I50tlRKVt{_R{nHk~ayem?m"
    b"Y7liN_jJadc)<)eM5WT>1}&l0qZ<<G{^ADZ2~m8eUqbP4Lt`zDCBhlNzjH(QwHGnm5V(Es>-G0l19gL()Ei2v>18+cXf~Vja;BhJ"
    b"l1K*rLfH->f|fU@S<R(hW{Qcxwi4^g=Mx5Vu7lW*p<r@b`YV1dtQAol`RP}x0E^PJ7EnM)Rz7jvPSRUnm3;EO7oBvQ(oxmVn<Z!m"
    b"F3#-%n0l-dDrljR)^#OTu9&64=A_u%E%LImAvv{8@kko;#1&@vLTpVmFs$xM9J~Q9;cN=xjR>IuJr9rQ^0Lr{FOWKfvq%!6Jly-e"
    b"FC<Nhe(^<9Hg@Fa+q!>;C$bXKICQ8Eo?z?Me+%>*#8%+MBjZe|2jqg1JBT|pLtU9#s;>^L1GL2z{+C$JiXSlSz@t<8#$?MoWV#>{"
    b"$itZ%<3wX>uhJwLzOis0S1gr0E{Vd9-(<iD-igI{P&b~&SlvT?1v+LHK<+JUx`LFVz#T%|Hjzm!VN(V)w>Ms3(o(q`*N$W|k3C^<"
    b"1@MKc%k_qlQS~QRz;++%S69emVRzQhd0&!qbp_<fiZ7KLaEgI{=L%T+^Wq8wm-#wro%&8!0E%>^Feg_?F#MLBp(}o)5}g?$!1V-a"
    b"g#@u&QFQ>99TwW$2d4}Uo2o70bV^4G>h<2MVk5!}D8<>`w{Wp1TF1j9E(0Ia9Tf%Buq(A>4FwbhodS<iT6E!FRZ991JDh1^^1vi`"
    b"INN8Z%2e1R!B3%*!K8J~&&VH;CE!*yKr^<hQ?hxn$VPum&z|_hbcX~q6N6sU^5|1MIYh3)G}%1VA<=4U{06bnrp16m2!s&I1WOy^"
    b"nM1}r?3Y6zQ)bf}Nr|$I8r2;^ar!Ju$CEqgHGPLR?E>N|K1>r((xAc?8?7KqvMQ06YT%`A8uxj0+T*FG;vV!PaVhbRP>Vw!*EaWZ"
    b"UsG<)F@@81o`c-FYRgL=u3s^{i5gwX!yEN@oNpQ}C`l{x932PH#ULc=1Yo8Lqz@W1Xu9||tGX0el%kAzKw37imP0FuvA;j{(w@1("
    b"3}474l4yNNiL!6-4Ohs$b{|lyE5JO$HUz6@D>ZJ2ZaTbVVI4STpLs)S_WIQuQMG^-{I%TY!y8a3<C?N<jtp-|Rr6i4R_;s=lBiX1"
    b"w^Gb%V;K~=gdm^U45M6o6+sbrn5x>7<Eg}l%O_{m4D?J05JlNs4B<QYv*_>AwkUBk=2IR>SksqQoR*$avq!CG`>NBJ%h88Y8WBHk"
    b"vY?W=$@yO_iimv3&1(nomRsjd>{1|ABzZZzft$d)V>jJl^YO$zafTV*AUet;&oqbK(Hp@}80_$d!Uy0T43$aAqU?w_pyD7NXFGdf"
    b"54|xNO@}umI7$%sB|v+Z^HWz)+e1Q|j;@H`K`h+F(Ia*NMQY`=%ZZ~pU<3siB+3i*GJ_V&w-!u!2&a6QS6wWisAE}4j$CegGf5t7"
    b"hm_}g3%3BElh`G>k(8KWSu{omRW)PyjfvM|G=a!dW4=qW2KrHOai)7&2D2-2?=i{`)+HA<O8h6uL;+9*)^yit1mYfjJCbNU@q!s{"
    b";MNCS>X~jH-H<)oYhT@<FlVkYVDYQgmO4TLUzOAqvatNv5q83~ha-xv4<oL={NCvZI&=oTtfM3Bw`=)#ZW_;m9M`2BN#=9ZovdE-"
    b"Rpdr>@nuX{1X-P|PGOEWD4~HNm%Qu5VL03Oj%9=VB9P0C96(-ZfZw_p4B)9Q2nRVP%n(R0wd$J5NhVK$sC~kPAsA+~LjpQ$uEHi}"
    b";2kxz5Y|B_8v*Fo7lgug%~}>tb58XH?0Mz|Gu%Kbps=BoH)+V}27i|q?rz}11p>?sR5u<8?oRjsq05xCK0bHEow#&5f<`3`_P7kv"
    b")eQkAx3U$OkK8aQwUo9rdFY5Fj|2fwbZ09m(E=jcoA$=HM@vF<6qm^jA5MhSz*xyr#hDVg5pv(VMk*!abzACQn0qM#SdEasORr!h"
    b"*@Q}3fqIo4^3hOY&d!2y8K*@`8=%=qS!c$odgqmmaVcPti&cfdU8Y*T4tyO1mD6E*Vz=prL$B@o@^szd4#RSyqRU?`hare;sj}L;"
    b"j(D3qS#5h|eW~tv!=v$NK!!Vky9)|^T@y|-%>T~%v}X&yc3o%FpX^b)7s!dRs4ZbZQb{f<38L29_F|iiqE~*RN}W?q=uH-y=xR!O"
    b"Bd?6f<&tSIw3Tn8h^uj-%fCPxMQ(ah*L4jgDa{eAo>GL0w}v<6Y%!D`Auy`=tObbeXEhHhAtjpIt0Z}%w*?Y{p06vHmy(r}7*Flj"
    b"XSSPRJe^TV+c}o)E!)v|DI2T_;{oS;<#8A#`Wx2gwX&JkD-qLf<|Fgx`bJ0D%eR8@Ht9~PA2e)WOQhcIiYc!YjqtaFf&zJa3ie`="
    b"B&B+nQuIK)vdx3N&g27W>#RlOb_^a6kZwUO)Gew?LTTlx4<>#^T$`uBtE4w@118XUcY#W7arSlmGT4zXQyHryCM_4V1?b(D+M!Rc"
    b"e58-<Hq&sQbyoGE;bvN{Oc$S9Zl>umzG-?7O0##*_P0c5hhQmvl9D84BoaH0prq{K)u4o=r7knqBME19P<%u27QjmYqij111wCyE"
    b"2lusNr#x`5cfvT%T6J34gE{W-q>xFcIV+?e2?j6PvFiue%QqEa8W{vL>7W9Ox4e8?_9$T|<HA7R!|!E}yliwGPVKE{9x&YnDLN?3"
    b"Zm@8dqXR(Q)WreR5{3QqZ3jvnpin+t_RXWY@SO*Op9f`l0K)f8i{4BZw5V$}@#un5efxF^NPAimFQmkv6D+@osF`30m4^<$7h3SI"
    b"4ISad&!Bi~$|sO{1^X3Qo2qaC=eY4-0*Z3<9hsK6yW)Vnh6Q@5P?b#4Ee$OTND`=IWJjpok-;p##JQV=nknj?VU9q6GbE&c<lWsC"
    b"RlOp1XbXj&FYLV=B_KW{cAh!F3=eQ}EKnwLpQ8ifFBHW?2bk%B1}U^8;CH;*H!g@aJavJYK8U%qsBiO>M^2cn(!R3@{Wt?hiVsRs"
    b"sEizp$s~~}yhcGoQ-}pe;@&AMttfISR?|C$dEb%szr5OUCh`*12@s}V4Syo-Z84~=bcs>wG?lB*%9=b1_yA82{oj$Du<ogA<7vzY"
    b"AcRKgs@ztvCYKDe5!51R%kG_LNC52l?t5mv8RmOSHpH@*tNCa>JJ)5gzN+-kZoQf2SF(06BomH*wjVWtulDorH~Y<SK<dDYu=j_%"
    b"2b}*dQ27D3Ckg^`3M_{^Wn7a>S^m3EFxX`G>QGUFn*(jx+8G&8<yD3|ATjaLigv5YlT+pl=38zqNE5UQ+~fst?xGaL<8jKwOZ)te"
    b"`~^%^?tH`K02a*p;AzRKYiV`Gb@`T{ka(XQH|_p%5<(>Ghjv1GJ+s?P!<i^Es@?$?Z`p0`hNns>(LIchEH~41Rt1=Oy=;3=rS6?|"
    b"8vv?WXi1Wz@@}k^0a+s?xbSDGkFPvEMG@d49m#aW&B2KVWrm}E?B4J@(jJxNLVL~MR~M|6vWT@$uNqT}=9Gd)8uQ!4#I=Mu?%<uX"
    b"WAMuM0I(D|>_$KfbWYLq?kK6XVrSQvn_gm5+dZmcSRou&6Q9{{h69insg>9iw|nt{{Y^VWoBd`wz`|6d1L-^V>opIMS8g6K-31DE"
    b"qaAJQ%RcC7)L?VxOH<8;2;i26oJzl-Ba1F?_!FBR9V$Ija0k_N{=Az?d65c$%s`LEUW75^6=ybW!+o!pG{!S2C8JZu1HX(9_>1C}"
    b"s>_^)^{zab{VLG-I2Qn+(U<2n_y0WF*kYQBH@UW88IrDoO6{yHo~dk|bM_oE$@eLZdgcN%d?4vl(fUN0qmE91Q-5^=@vB~)V5S!W"
    b"Y#N|oX6N?kgf!Fp=>+D%7blqR1!jwta-|-fkiYFleSy_i*t<c7RdqQWT1mUf(V~X^62>8^G!@C%-UA*-tHNIZMxLWpSYO!p_7ZQE"
    b"LxW`QE+z_5kBU`ij#<PY93wI2@X;&2GRaLn<`3S*j&W^s_uaGGOILM7I)Z>0t5a0SFIKFqyaBXQ+7N0;JDyzLL*#5u{14CkV7em+"
    b"Y=QMLDz6xho*<_yizfhM#j7VwcZKd7F{Yy%njd=NKChmhC@M9ud%_G?pgD(})`kq4o{05(fhGkxM>$Tk;UfH*h)Zc}O0q0D!!O8^"
    b"O35QHD{t&Bhcii^Qfy?>Ro6Dq@!X_66FZcENAskvbrcZjDWk7`%V|Zb5CMx+&k6A~HZ~`jHEMrfGM9vCn##;gj2yep70LI=Tj`hA"
    b"lBGy^rl{dn>TFxN3iNy~oG9a5J@J9*PEdf59L$mtrak(=-RbA154>t$?mjTX2@p@{YXUcDdEf=P$tJ*Xc!3$l#S5mp0nb)NOKwX}"
    b"!w)I9Z?432S49l~OF<<jy$;dNg*S)UDEks6yO*_d5O@&}pz?5XFPCcsp1@`?nNr;-Et6y+V2j|#b~AUiIdr{my%h5Dn#e)y(9NJT"
    b"d-^*gy@1_y&i9$V7i^kPKL?XEq>IWL1Zr=|37IOO)#x>SxonHlzl8w!bikf?zzi2qwCKjOD$Bj<16RA?!s-Jvod8j8($b^6;RA?U"
    b"E<P~B2}wB-)3){d$Om)zy0@+PKvuQ&rAl7cudGc49r}V?_G{`n4$_s@_5V)i%F$n9lCMI!zU+$#V5*y>t^O`bECn|Evy$y|LBYTB"
    b")js)sh>=7J4`gsA#=~b;-$zp=BOD_EqfTyMa$Cphrr3zS)+$CrHyZNBTi!yG_f{%3kRzv%^~`oNj7OvdSWC0vY`d5eR@<G525q*R"
    b"X*?sZc4M;k$o5GxbGO|~R<_!1hVgQ$RZS(lY<&+@ceWZON|xYTg4B;v(9mNCDUIMatApuf8H!9^!Q7p8@aaJ5#=G+@{d!2rx3&kc"
    b"1D0n)xRXf-4H!zy1_Sln|Ct)HaNEh>WhGU~%11U#jqhixoh=y_fssKPzL6)7@|?<|gtj!S9o*57GB_$%Ftw{+*}Agmr=6fL&m3U7"
    b"2P6xtS!0f}z#e@7rA%IYAQc~}_T~dKoRCogt~b4KzV!kBuPi>`CcOB-bSHSWJ=)E0HOzEDarN89{-I0=?F!9qAYpQzSW=P<yE63!"
    b"6#u77PcWl;ssQX4eOZsR8x2h!8X&Y8Zj!_7wELi`8a#@1>MJw7i1I6;BTSuSGcT?13L3B}s}(()$z@_9g<_tne5ejoDx<luA;vHo"
    b"0bi%P2zhBQJD$8`1z=7<Ri&NFB{#I)%K2zL@q!s{V71HZ4a-`_i+%uYXs>=S(-Hi!V*`1-4KMp4o%~>?Bcu|LxE(j4;zxeCPjCA9"
    b"V!Z=}m5R1rln;%7U)ab@@#*R60&<@4p}3t>MWkBl-YIcSR{EWGAt;fw&Lc~DpIb;a9HF`<VK8wO_5}qV!9b!gtVAw%;!-#{To^BX"
    b"k@p70sp``N`qe-uxhZv7@=F5k*q>s^qrD+m&Ni|s2xfTf$E)y(56o~vf-4{mStft<0>8v9UZ^xfE?zLx4N|3LAnSMXp0gK#;C=N1"
    b"Xqj~Jf*Eem<;z>xZ<px>@4o@MyTSM_UkrI`F*a3LFbd1XNR9!wl`Hkt^hypfyByis^KA(DTLL%T4F<W2Hr<%2Ns<_!Pptqp#}bFo"
    b"gUJMs6qm)44E<14y)$v%+*<_~<ocdn9L1hzUe9uin?+M$`^&OmBadUjf;doHN^ea!haztEtJvu~(dg-PJ@JC+Zjc;K@|=7FVHl2H"
    b"Xv#<Y#S1Keutl+Z!3;Oh%4)hgQCn$`9D(@c$Q-64GL7rq5k@^Bl|_Wb7^UEJ@`Rk;ZxZ-4+wg@P*fSdh!blH8dt9UiN+S@<i--nh"
    b"u5u^H<>1dbyy^=V35j&z!F6vkMN&#g*rqU_g}3~=<dvZch*@5235<tnLq`Bec-G%{ZrFTu1CEnWa>^R3`i2zbMJy<jZTOX9-jPYO"
    b"8KxV#@S<%_WxYgFyLxJAJ+t3T2S5tSGfTTp;R6qVW8FPq?k)f-dh5-UcU;hW?HkMf-3OZHx_u|?kq;&jNuLuUBCDNMo$N4C@a#*1"
    b"X{WjKqR2pI0Lri|$96tdjY5a_l4r(d{w7c)B@AlxKFl%*JPGL}JVD`>mbAKeXl(7M#$RMNI)R*Qo>1;t?u}X52fT}Lo17{*^OsZ$"
    b"(x3(iFe9h7yHgH9mLMAQX;k>kcr&ffO30N<-Rk)Fj5oimFI^$Jgip;kcl(R>{BwNW0X<O74txP64vVP<Q>DnHl_f6ls?zup@dzMa"
    b"SXZ-c?gTo57@WR|10$m2QRlapv@qzel!0?26@gczq5@iSM&kMcSg(}Kh_<jtfyT?+=Teel-KXkBl4DUS+#BN1;KvI4KrTQ^mvimW"
    b"fET|rGrCbUZ(gNu%$lh??cO|df*D@GA~_@#7Ipic6W9cCD~G^vLs5ciFNdeOANV1+ZNqXnLTU`<%H6BsN1mA4^(xgA`c2y?4AJrq"
    b"5#C6I=A6o3zK~|YW?6NazqQlCrX+mGZd;CVg8b0teT~}d0#}(NE$q{x!_JR*RL&N}I_gr$6G_bhs#{*`G?}lO?o3baeyF9G(~a^*"
    b"QUkWnX^nZn3rp4G^@T-Ef(tU&?K{e6s={D%Cw-k~9x&4dUPrv7Q{m`>PDHV|K(b#||0!#xefNU$hk)^GkDO3u+xG4R_Pd;2*>BDC"
    b"0^$g_V8iQ9=#;tl-aFlp1R*dh+2Wh*0TBUOrJn_O`PG(|T;G(rwCm6LRb^lW-v%U`FvD)xu)>lAoWmi`ehzf@kT}V|VKvDuD+#n^"
    b"VB#Xd$V#46XJ+akav2fZX?oHWV&*0)DOtv|P#Kw+mS#4r?-B!&@*qI~v!NZ}qlo}yPV4v2d|>WQNKOfH?_3|d6VORoogi<cs^i49"
    b"X=A1v@I=rY?ST^*TD8>)mfE|;6^u2!(51xFj&|rikS|rgB}VEwR)dhF!F5C61L)9vRrFA)@O`{WR|%#O&`muFMXGt?FlPOL<aE=$"
    b"?&E&u;mDhyc|PU$GOrK|5M&cAEpszDgY0c9H(LVoKYEGn*Ktv>E~-g+Zo5T=I%LiOEyb{Im$OqU>9gbo?iT$PxbAB=M=hsk4lvUL"
    b"fdx{Jj6~Xs$l(CGi`IU1fILg(_}&~~rU&4d3#vplCNu{Z$f>pVs|ym4or??1@IeG<%I3s=vgY>9cZ?2s_Tm-I;1Dx{?wC@+q5uPW"
    b"sxcdKf4-<+pOCnLSfQ5V!E%MMhJy^i^($?2tHf=lH1<xn%>;ydBr?Fip#`->t<>OU$yBqcbE5C8rPOyw(bl<I$ct(L%GlBaonO0v"
    b"pdHC{;A3IG{p3^np{IlO!~tgUz`V~sbAkElgM3pLw2xe1zW5;D-f}_jXAKT{ma}sO;FBR%l$<Xj5smnjikFlZ$(o^!iQ3j}xgL*I"
    b";7w=tD#3#AyMg|ID8f9G+~i0U?|ZK@own2NEXBV#nw=+BQ;}NR2M&yMB=RF^5$AZCjS`?m@@}tt-yRuw1(d_19_rbZ^@K!zX1Cc4"
    b"|JZJ`8g4$b+$^S>cWl2;od*V4{!W2kP|^-Krleqzl#GdG4RVrSL$y~6!IM-^?0Xzf5gYQ*%*nx*`=;!3l0tjda>3Qva+efODfPjM"
    b"-PR-+20#eQbd>~r$4=HKg||E!3HGx{2EbTp9#YkyEa{hH1hGqCct|%XyEo3!Gt13py7|<0vl{=Y?Pf9l9or`ro90h)O-jK6$CL`{"
    b"k?G015P`(--(SbF17(WUNs73yj^E?0hl40e`AXYY0`%@pDS3)xw{~oRlQ%+j=vm$bZ@C^N;2`j$coo^+5oZ$D<%`I#3ZuSC3{3_w"
    b"WgBsk_ejva;y|Aqp(iGr&E`){Hml7am~4J%b5D@&@O3)5=ya++XoYz^vGsy1Cx}xq?A6LnPMm^W<%RO@czP5f0BNAq`ZsqWe_(1L"
    b"c^c|3<8_8purvo<YbIx0`UbEu$cHI`4THb7CkMQVfH7L0u4JGK;Yv~E)s^={>P7?wr99GRj(_J6J+a(urkhV~H>>fV+HMx(-?4oX"
    b"^^LTM<qWH`SJs2ivB)^cHO<Cc5JO%|i{#YNnm}~ep2JWheTTQ%x=!V_y^~0Fz?K9$ZW1ZUYoz}pA=`wd!Ay$`o;?eqTOZc?agy!@"
    b"SmpARN=^*5U^H#p%8Z8&o4<C|z<zRqo|tSln?E(#tTumOviYISJq+F1Tng)bp!E^Gk((?s|97g;B2ljS@G_eV&{#Qos1npu^Ntmx"
    b"#Oua<3UK<Cg2FwGq6ItKZS)f5S_KFR8_vzG3V9HQarai5Y`Widai#LRBHC9b;#*2;gaF}c3Jbk2;<Ms-NYZryF~4($o)~U6%gv{z"
    b"o7MIYO*f0}@0dPF99=(1Dl`iJYlY>_ks`8DMq8O`@%b_05W$`eiC?av+2bK%uPs6qaAnJ>l)iF|t%TGvftoA~0b|?BXS82qM42#N"
    b"y09vCP<(S?$~q=85pgO@oLk^&Fm<BrklqSB&kQxc%~JE5Of^5WwV#rEM;kz%E;%zQ$yN>x<U;JuvtGeU@k@7=#A8?@>7pN{6&M4R"
    b"N+W}!0Wv|qc@XI+dBwt<(18+^Jb+P8U`N)k3`@%31sS!}CUy5=rK9MSx}q-uAU?$g#;$S(y06mGOZL6v^2A)T*=s&D*sK<tpPOuc"
    b"XmihS2B*4bNL?YQFYLK^2+9F4RU|<q(|M77MW@|WSz?X=F`XMIB}~ef1=I?VRq8ur8V5L#HhgFE_d6q3lz$CiAzpZZ+2*0HVS#8Y"
    b"@<Z?n=&x>yeI8NQ93jAb^SC@Q)ciI}&2KW*{Lt1OUG5NY2cHR0cc4w^XiDZL7a>Y;5n$h|(WNQGS4z}U!ttOG1Oxn$>9XU%=#Sx5"
    b"^iy}r!^_Srr{s+}0F+px<z-{aSMPz5Ws5A&)eoB#1Xj0O+Uo{1DEaVS{`<^O^V=*nzsXedLt7^=>!3EL{SXp}J{JBetUQ(GHL}SK"
    b"&F)tK-OhH|c2=Fw^9iPYHp{z)IMa=HY9qb~Qu}euPu>#`3#d{7$t8J<aaG`9JV((PbUkX1$?)w<)uCc6-G>1zb%=2nM}(#n7*?+D"
    b"#g(T9o6TbLp~+^o*?eHM`JvSV<`I=&)dMXiZ;O2?SiAwZrvr-6Bo)rjV~Z60tV23lqV+f}1sw;CHti=>p50ivk**1;!e2GsB#(rp"
    b"%btWA*uvuTsG7TU2;luNdtQf>FcO%~PQ8kh(EkEAk#^uQJbfPUeS7oVJh9nqMt^FvS&ja{X7fX%CoymD(2$u|m^)#!)My9&RMh?D"
    b"l;vN&b}#9;gw}$)V?6h7<Pe!hZiY^{t6PJiMi{_3u5&ZoLzIlHIcmDMl>lD;a-pg2p}430vpF$>assh8YX_-c(TlJp?guBr>z|v?"
    b"`OSm##9*^oY(6yEtTvkuj5a^Cx~DXEP0<k0M6l%B0euxx@4&iKQ<|y#99%Ze4(L%dYnXW*8#I0(>~g%quPU+(sP4I`3(8Da$~IIu"
    b"chchqeU{Yy@|VLUxJBeWoOTB$jTOR3u9nL!mE?|~k6`_Khvu23=C_$@ev_@{hsI8B=APBS!k^h5V;+v^EacR=v+tD`QHTU5BthW2"
    b"w8xwV@FhZYx&U|sG_+CX=ng#FS#ya>_tPAhB;;z+0*6z!B7}>a;v?LSxKgqs)!?k-?k8UIj>0&FT8v-M3<`yy{JM(mTgT>!<z_S8"
    b"d}_N{jsMVgvl#!5?LFe$d&153zFlQ;781ppnM^shpya<wjrD3z*dYp;Sgt7P$kM3f2(X<KZp)P@M{H41@zDWev=<l@OFZ0_X#pGo"
    b"PtPe{%le!YIGV>MHnaz{z2Je_VonC50^N0ZGv++8)ciJ6&2O^R{Lt9WY%{pJLF7oZjTW*WxC0`hGq8_K2KI!4tDg|sI?DCr&SL{#"
    b"Vvy?^mYj=@4VsY+E-3j9b72#e%VN>o+m=RA;6}@;ws5HDSx?uztWNf$%>D$P+?Vg<Gm)ImZ`MxFEH%H)RP&o`H9s`A=e~L)L1!W9"
    b"5?giLgw?8~CwEdSPs4~F5K=KTshwp1$6ic=c8;tqhRba)g@==Jl%Q2dgHwqwrOK$>>Ki3cMoiH&zPNU{<wQeJQ6}s@izTHd6*%2?"
    b"oFquYreQCE;K>PjW~%vpwwm8$tofm}qpF6vhyutKl^Kj^r)Gr-dhpLVvFP;z9kPm}vnf`6KGm0!8o_vDGcp>NGA=4f1VUSrB?@2x"
    b"OTF!q*1_PCn@+jP)!<eTbISK9p5e7DIy>GD3Gy`D1U0+24#`tf&F{0-{3c_~53TJRfgr8CD)_QchTgAyA@cX^<l8|8@k$&in!!Uy"
    b"AHuOHkce2MDs*7d7y^f#U(;2H<0#|n++vnwEXZ2{1Xt-W>$*Ls1l(|&Wd*%&$(<B-Dse_rZTtX4u1W;8onDyE7zFzCUPO6nwArlw"
    b"*l4p_{ejWuhgSE<(wAr0Cqw=ics_JmC0N!DNqe5{Ht5}xEqy82ZeY|t_)mH55nGA=DoKGvW0G(N#%G{gSs&M4AzP9gv=+Te+VSbK"
    b"n*tpGgIA|o*yC)mff?Q2W~VRE!1yQs9w6_zt>*U`Ykrfp=7;9?6jsg%YgGI%8=KrSy0`~hGE7l6yb@S^1%d{76Y`lS5Rs%n<bDzP"
    b"^%_*wdW}5MlA;Ha=6si0h#@HlmMi)<mX21Y#!JjW-4#O=a%J~W?)}kVXZ<&@U%M;scok)+ECIcDSf1N#HlxkQR-4sq^MT#whlY3T"
    b"6nQNftyE_!KbR#pN}lZ*Siwac+6!!pIY`VC_s9iHRefdyg4RObsfMEEMR#2H${Ivnw)na1Sd^h67l#lEs&VU9Lt>LZm!cXQZl~38"
    b"0m=s|ib-=LH@dvKlB-)KS6Tt&H7J#L>>}DWym5Y>TW>b=&FA);%>f_UZx#o<V}DnR*DWbY^sPi27g#t;jdLks6ivqR<bvwOvz~c5"
    b"fQSNzbAu%U7LtsKsU3(zx4o}o0z{!n;b~!xR(vMKf}y>zE>zd*fF2l2l0o0>T}D^@SQ#sO=;Q}AMP&j+BFReUGHUiJ9tsHn>z*$8"
    b"w`%IA4luh1%x`dk*?jP!3(Vq!cU&;otK}@U-npdx2hARxWXXR}t)Y;6OfRh0m}YqLK|yhQ$FqbEI0QM7K^-fL+oek_0MjY((edg*"
    b"a9-FQS2{fI_Jvj-hXW{+mmM}u7j~LyA~Z^ocJABe0Oc0kN$}2vCBO7&1M72C5j*$RmG<0zvpc|i?g6v8;6o3X#RczpfTQ%sfBwfm"
    b"{?C8?@%Mj$noN@P25L2|;3`e5<u0%E6y$g<yczO`Qa9D2`t+0@TZ>13I0R_>*-W)@4RU{|^avdeMa!0O{b`Bm71g-ZzHqVgv0$XZ"
    b"GugD1gRFbSf`Yd^6Tg_EpC<PYY%+*IwcQl2E0UNapLzKzhG_vbxX?N+f2u2Hfu_AY+a(#823GB<x3>S71LnsLwD$+kGW)It8tJeK"
    b"uXN;-n8_yI7ZAeuI56FinE7@w!ZQa2$yZ{yJ}cdy&?}hj((6x4B;`HO>^ZJmbHlk%KPTVVsZ0A8mMks<8TRpNYSSqP>_6f1SXxo;"
    b"Z5GV-uhi{@>LUYIyME&qRPmR+t*;?bZA~nsMa>a*?`C<L9QLqigO87cmm1li!^fe+8BrtMR#Urgk+aDJ>9&6!#JYefm*3bw4q^tc"
    b"f;R5(Jmk<hxn)4`9gYtz8zhw6X1n|wC9|+D93Em$(1bPsJ^Sy31QT6h%jxj@;ep6GvJSEE%yH__`IbPG^Y$&3v8P7mvMsf3E^`dl"
    b"N@B(k+TpN5%Z=_yJOmCPYz<o5tAUOMzQUp+@9`GuKs7ctL^lMxeqaM+$%^Z`=%+I@0%SS86cCgoNlKtfyZjh@Z<23T<lnCr2HjFC"
    b"@{9NHQj=9ZxvM)NHAeMO@`25r6%rEkO0&Nn7M^T^fh$~IPS=_9<2q07rxQoY?Fo_e^>h~Wi!8MG<?2gKr@)t9f}%c~2I2qVZ5KBe"
    b"2CQ@<FK-dk6dyFSt&i2Hx}BUs`M%ea1fv}ZUU8@J!a9DXVHytCQ`L<tW;n;^*Vu=Jp5zi?n$|75yzOwRq^{5l1$T0)lAeO?j^S`e"
    b"(Ply5J;v+LHkFE(7<&w(5h3c*q~5+-0<5LNDSe3;`W_ax8)@KdCr&DU;@TxR_1C^S2A=k7h}DPKSQU_9a(#$4GY5fM;Lq(nA~%o+"
    b"(Z1q1hglLIfxyc<aWyNWo0S>zFSoWD72(XtF1hWqJm{mWNw&WpmZr=qHoL16VYx@7!R`3<{yvZvw&r+~_7_mDuz=#y=?w(FD&bg4"
    b";OoJL$iXSk%YFkG+UmTSfa$J&fpd=*YCA;Fs*E8C_1jBQQUm0i@`>S)2^tg%Kx*ba4OGA!4+<^A<2wjkRDPr#QktlGO$}u4<=0Bi"
    b"2BC)M%|G1MP>^fy@${i6%mRUs^Se3E!TD8y5643^p-1TnY>>?D`JQ9|m>SbD)I>(U3{>LjtjhHQ!6RwT{t5;%AX=~fbnd`4H5Na@"
    b";X^5W5o48bbG@FxUxH>6UmOgD6VlV3vzHj|mE6*^U48h>KB92C<9|8qQW`@IrPQK_&qQqz6-M6<*{zEz09`JpuYan1EZMfCZu_T3"
    b"B|mS_gSzV>qJUwFV9OTZB+2kr$@-2b2t6s(4Z>Qxz~~8}hb`sHMT{&F#Fx2VUy>xrkmKgKW~Gv~>l8Vb>j8)jtO;GFaD79R-beBs"
    b"xbUtH1-J$`Sl)x(zy9CbfB*5<KmPH@-~X_GqgYiX75S0>{ntPLm;OuT=xx5z`1-fM{xSY7-PHe~6{r21QZK<gCI3$TsX}rkhhP86"
    b"MW#w}yQ+EnpHe+*PgeiQf-ncnKmP8opI!fye=0D=p;!6`_3!^2-vsVLNz+{aJH$r%m2H0Z{h#$WRMt%-ozvg&U;q5;KgF=WS$Z=6"
    b"{?9-DE;X6_m;d;;zj|HW)AW>307h1fTATo2E99+E>bx|~bnIJlmDU_jotofNQBd@@Y9UooW`*5T)lIIt+cNGkl#B5e;`Wn>eL>7U"
    b"#maqEp2n{oeXq1E8!)Rf&jH5dj}5&4AM6-1Omo9A!HmhW9=C;Fj#c-ksFEyH$uGm_SbHlHGGaI_{V9*Gd>XuJfC24B*CmMz$*QDd"
    b"sZ5$p&_A?Z;Op}{WefCz;P2so9&~E-yyYRa;XAR%!y4-+RixO;-46o4<h?^m=L^j=zoA{lml8X{P#@34W2?<D8%H)>FxiHJ@0i`K"
    b"4$xsc<^TN5>S44~^2<%H>ygpp0Cf~^<__WSI=)BYpCQR{<R(zdzDAwqRIn9B2z%NuE-VT|%%%k3JnxMH9P|i+LNJ8a`!EE}lc4*h"
    b"DulW)sW!!?Nvhiz<V{^mC_NmUu=Cf_<c2VRyzuhbPRS5D-`dt4^_`JjRRY6?qQ{|8`RGo3+E45^-2tRJO28lY?Zxlxmj@r^gtX<a"
    b"tMLh{IEgki;oq}8w_I*9u7m_EM%zvr#{qrW^nt7zx`Vzc7rx^ROWgzUm)v+#{V?~gZmaws9H-=20!#>(o~c17#ORZCwHe9FHhy;K"
    b"2trU!s5F6yatAg^Q&ItswhGU3B2c`9P5Ku7RKJtMC%@RGshOGKL50)P5A2dbyE7odrbNP<#tafOfRNzGGq6p$-LDYApnG*XQjdLL"
    b"h7$t1M>v5M#(Z=F;%x1?6S@y{vsMX-#{BW<18{!n6(6VzsP=-6+xBoYTo9W7UT#peB_!+N6q3Gpn%0@dv_m#k@>oepUy(|M^8#){"
    b">+13PM~WH*Ddfbu(_Y$6&mNSD&`OEwCLgO;j(Kkp=<^%dFZw4{KMo;Um!>iovf}KfrUCLJj#bE*hVTR%#n4$6C2_Rd4v6l%0`I<|"
    b"da(Hujs_&*Ph8qh9AJhAm<_^T#4^Cfy?OUQodo?4JfIFBZ;G6@X6KFeo&9!V&mY;}&A05H+-kd|P2GI&zP<Ij1P)p+h^@-$L2KD6"
    b"sT$19lBhwb^BO0ghkvAShK~f&v~$sJK#nrX#a?$#0>n{N9~Va7iEENWJkZjntx~V5eMDEQLSzot&*X=NNfCCbA-j=cL(I6`e=Qtt"
    b"NY%;>pC#d3fR`roT9%^XVkWumi6=HsS$aF(drv%Ix(k5rIT)$33;XYxJ}7BE=hX*kT@{}$kaG+djUBV~Zyb>3dfw`QyzFv!`z14z"
    b"Z;1A^JK4`f;#*Gk-dxFW5K7W5Z$grC-lI5eA<bdwf%5j1C2!s(`TMQxsMe`ZC%;@-nzHg{ySyK%oMDx$%J9=8F!NK`vMaYx<d$2J"
    b"Q{WYOeG@Wh0|Z69B`dfy8N=1Y+fnC93~+GB+ub0+UxvcWv|%S^Ur4UJEiWwqswCa4={OdDXuTQc2dJn}So1qw?ld2uMEPPq)SLNW"
    b"ez!hCKB2mDcG9999e_aA>VOKQYjZ%iKUNMSiY5N!0GGd$Q@XEWVoF1lr>3q<BCkE;P13#!>HUj*kK!&cwBV;tduH@*GI9thvHvZ("
    b"dAYoyl0T3cv_Ze3x?WDnaFJJBDlrP>rU*)T!ss83YoZG&j3pr&?+H!r@e3s|Se2~JWcz+mXD0rmD9fsW*3RqKPjDJBz&(nRJh9zO"
    b"<BM{|8cCVU&ut&3L(Z8fN(Qp#=cW(KnG%p?ZA3_qEbmzMu?~(JEsMO38YEcf7^2E0*%CXww!B7X6KxI3J(iBigGY#1G9wy<_JC)X"
    b"KqaXKbPjV_QBHMJt&FBLWy@Z4;dW-)%ff7NgQWonjTAwCO;I7w9Ht*D)QqUb$cHWGC+S)wf@Hknd&<BRMkgcTxc~6bXfv(O@B@8n"
    b"^)Nc9>f2{V51Ub(dDCV+Id>s>$w-;u7Ze3DWL;jR=@1W>Ows#S^|p9_l!Mgy6Mi?4&w+T5+FRo3MK2p>U)}^5TFT7yxVB?f-j86H"
    b"Xew8b{AnWNk|1O>0*u5GUg$hh5c;Ap3&$y)W=eu))hU;v+c>H^@m@hJkXv(0usgMj<T>@E=Jv#VGwo-GoCgLIR{6vO(*cfeo8&g~"
    b"pV~jouTmR9n*6f$_jaXrD+@bU+{JAB(i)XSAgWL=D}n7b-ac+uIgADR<I`y(KdK(3cdMEhWotH}{v&BVvzjs?{~oe4`668iayd-$"
    b"ZU-7S&>4bz==XrGjEpN?0yJ6;Q##Smq|YEu5?I~1B8{zs$xJG9YWPi;0X0zc7Gpf22A|k%rr}}>1%i^5d|>%7+$Ho&+w|fO4Ig$_"
    b"l*NqOc)}i;J+(_`zq_)xTv4WJNX_<Q0qHk*H_}TIHC<*hct$ZuLY~f$WJ82vVB;zgMY^}ec0SqD_ba0cDbQyC%!dI+3elBSTwX2-"
    b"#PaY6=K)EcNktwITT64}59}9chtYsU#KF<D>4YO7keBlW7#V>qG}WBl)9rv(6*$sU@B4`lOm_l6E+T|eRd;{%fkXwLzxu%P6fQpK"
    b"E(nOpLjw<oWc}6$4wd1$_#oKMHn{qryPz-)RpPJhRvSLBHGkW_)I5m<3o22Bj{qRZmu<Aj<R_sUZRIun(t>)DSHX(o;$P8Y3q27T"
    b"Cm6E57tWlX*0x;jVKBBT8<AySist8f*L97Q3d-;XL+^MMOH&z2H)~vpg^4$PoGPiVQC9-LD}QZiBN=deiG`Y^GQ@kv?LC@fb`|;j"
    b"r6Kard^7B?5O(QsBkaPG!~6sl=~wg77rmI@tw+ixB6Kq&)7kno7t5#hYz^(!591*XM3iPzRh`C{RKJyda1;1ob(s-bRnSHZEE<z="
    b"*g47$q<F-*E=RiPhRSg%(BdsICn1msPI#*mP_Srhn1wdZ21|~GBv9q6YudsTEo1p($a!_UdrY;8=C|`6p*EE}d&CvF)=<Z82qNFs"
    b"_7WGqyta{kgvq;XyFz+XajqO0*B@GLhUqE{uS3B7NWN$Ku-rHLLwE9>pBg^wmZzdG(Z(nB$neny(6&;BiJ^dT1S!O18ssoCzVuh*"
    b"0)CaiHX%&KC3%{1Mzl_(V7FG@U1f&Z`%0-XH2?)YeTI2b4-hAGy=z-zFaRMd2`vh<h8@14oM60T<GHnwMDki97j(}s4013u@Z{Ow"
    b"v?kcat>nd}eAQVxa?CsR27M`UOFDAfKJ<j?t|$!7Nc3X{>XDDWsA<xq4_^Sz)izR&OL*w62>SAicO};u^O)~kk=r;HcUPcF!ESWh"
    b"gw6<I2*%$Si`b(dT>736p<^E5foO=?!=5d-T|uv=RCy09;)svedA=|WBIm~-CZ7gYQjbav9LU?qr~-Oon_F>t2JJhNQ+U>Zvs+i~"
    b"MdH}Vi)z8_c^IN4?u{|0<f}{=MtUm&r&ji4#`c|ox{YUyI@P)i$jQpe(#Olq+<)5uWR<*V8{x<~_|SSY%?Ea)_=y@mv3?k@TLQd&"
    b"b`)zrw*GE>m0TW_>C46sh91qKP-~SZAw_|MU#P-$itu`K@*>IG@ggIxV`yN(3zXE3i}3L7<|ucRM0}|?wz!{IeJe?#{8UYGkcQC4"
    b"CEZ2OdR^9pt|&18kE#t3Crz<YnMFTB1*Fggrh7k10k->?ZcC`~Y&))EjF51#kw=OLOU|~IPS;t&x%bCB>X{47@BztB()nWBX>;E7"
    b"!f*m4k?AJKdB*Dxd@x+Vz@~8E^2;8Wnj=F`84*)NvtZ$t(4qYe)kQBfMqGRGTyZG%Y`P->F-?1Ak%~Gj0Sdn{ktD<`BQzCd{E4b>"
    b"gC|A1`sUfsSo-1gHzWnodI<5(GMg_^=_`ikL6_mg@u!M-slZx%B9TpNlbv4%-YiRE31`(--9bT-$b634@6ViIx)<PD@ufE%H^#2-"
    b"osgh#q5-pP$95lBkdXu{NwUU@{Hso=2*9MaIAQo8p=iULCGBL_51cTXoSI?5+fiBJYJtfrJoKtdDtBUqmZ<&t(v-yoPK&%*?EN0R"
    b"nkb~@PHjD}hS75$WMl@0$fJ&%hp5h|U0z7qcHHG{B|qWS%0!9S$H8^h?d3L-0Vy(-R3%UNhC!uMUKVYR!n9P^WF4Ga;e05M&K7lJ"
    b"Vp+YNkJS?gn7ap{jsjg!cG}(H0^}XX0U0i6fng*0`U<cd9-x0Er>?qczjc6{+Ddl^u+|F8^|Ddh?MEZxCTW*F+8@5V1l_%Fo+a!;"
    b"RE}_NlRBEc7<R7Z$NBZ{WgrxbTOPQ&x2FMwyZ{m!b+M|E4PPgxbac^&lD{}F0l=&<q9yi;A%zSZm4^Jj43`a>Q)RaCAWin_y(wXb"
    b"{6aw!A&t8MOcHramiVb4Jy*8ALLvK*Pj9pe-8O2E^e2+;)t=7R6IYn-i^^`QFE>d<!lg^CuJEdF^u-mBB1rbjet1~Eu(~3+NEUoU"
    b"!OuSN1b6G|2@g(%K(;V8bVn#=RI#hx9X%23_x*I8>_s}kY;{1z$zTsj7AZu~mMq@AM!~8WIm=FIJ#_(@dpmgfB)FplSpcK%-G3H="
    b"p!FYpX#`#hOA^4w=yfh7h)Gqq%pCx(n{N|L<$>4&O^dS}cYxMYbMtsPP-ZNT)^^J)^QD2$R?ayr3O8uWHjhRfy2ICU#M(Xfff-KF"
    b"Z95=I6ys+nG<ng}!3hS@_qJqbI6*=LMWH<E(OLb*33(!BS0~7!U%30a6QTr6xb1h!wnt9r6XScE-6?}b1QUR+2DT+yW@z<hKzpyl"
    b"$}<GVw9l`^pFQaFl0_YowwtQ+>@yL@9-t)Cl!9knf+igJPFmm_SBgF@);paz0Jzf#d=TjBCUlvqj!cN0cIKvY+3$piHg`tfRjarK"
    b"O{YB+n1)@&y~K4K!0eAhz-Nvy!xNN&65&V{_r}BUM9udUVey36yfTM$N01-WNnx$-i6eY-2S?Pl^k|0{tY&j?1D2P)Fo!v5@(;*~"
    b"DwRqH&7MFili1z@E>_)ZzyubAK<Xe|ergkv)Fp)>>ZV0w4L<B44v4Jfa8JyJWZnR6DBH<G>?W+&U{nBi40b=J34a5hQf`3v$Lm`d"
    b"uCj}k{r&Z&#Ah)w>quoeUs5MjrgrjY;=-+=16!4{H`jOscRqH58GcCUuaHjHw2|};H%NUoDLbYc7&;c6?$wn|yCSV65kc=UvGSoC"
    b"s>(sFZm6)XK})ibW(_|`-BdtV)uS6+NZ&-UdkbDOA4vv_9H}aa8=wpMmN40K#@dU^4GpT62D&eudOO*6z`Io0h<{1pk@xdO(+m2g"
    b"2`r~8(BMq>p!bc|(`&a#zAco5U}ohNn-x*e<r~Eo4#$c~lwA|wMB+iu9+<i&%p0p&;gVuv8<Zn@%cSHzl;B=`u*VGSi66{#1T3vZ"
    b"sz7JUdyYUUyDp&wH^_AdZ=XvuIKAlwxUd)YYxMzb1SQ$o=1-4&&?(t^tBXhu*RWDPI-RUX2ooBOJenl0wIn<;)QU07?ldryFjHu7"
    b"c^D-W=D&~Qh-*P|SiqAbtE~!AmzPzN3VDapl7-9VMSVrTB9W7i@C{xBo$g__gkR)J$$;-EEgLBiUr}A9WzuXa;zr&Aq+|hWOTN5H"
    b"5!94V_u?}TnBfAz1KRTUZ5JVZ<^!PYOGk6~K>k>YBFXDU3G|*1%+|P?K48fSTK|`QFj9IbB4g1FemPNa06-4_mY*RAn8EO@72i?m"
    b"{O!;Pkf%IDuI++EXJIi_^37cd7-zE5CT^*7(M-NZ<^(E8QU0}GVJC1tOF7><Q{o(rg{IfcNL32%k>BIOL_W5x%niMP)7BJD+a47H"
    b"Mh3K77}1qAsmDTeM@;%-`^|KKyyy}JB|UWIEeE(wQ*78z)ytu9<$d$lO_O2#n9aXo{G33i&SWAHN@*^*_vFQp<HYi?RJ;&K=I|Px"
    b"0nY9W^PDQS9*z@vu-pjH`?Ek0(w?-^HDMil_Jz>tlNUjva%EcKmJvG;*xJC*YEt3joRn2sI-`YADvOGa-HJOpkA@_m|0G$}ibv1#"
    b"`&?1p`u%2RbW0vr>Zu3+%ye_NT_Rrof$hex3Dw>9%1reqwi~}xPt*2j>sz+>JnAkV4;mw|;uU;EJ~)$EDa?!wtX5vH2AO(W=cTxb"
    b"M@ct1?UJ9-&4MUi|NHJzByNB++ctZIAQ<HbAt(R|Y1@j?l}HNipREXSR>-pt256SAGC?+$VRC45o^0rB$<>sq$64Ew1J9ty^S9aw"
    b"s#{c-zs?0KRsE6u?}-yk_kv0-us0{~>18ctxIqHd<_2Pwzq+A&0sdUM4@s|GedvX>d7*G5H!pN26gtmzw70V4kq-vMp(j$QLE$ZV"
    b"n1$H@su_!pd_rp+M${J*DRu;aZXtPoI#~_yX+z%}s_?wa6H^t~$j+trbCxP!godqzNw2Ttwk?+$GPm9`-UBRoXT)dFQzv!_z74w1"
    b"^%o2fts5@iO|D(OKJ;G{U9`)$*VX1ycrfQA>WTGcn$K@{y2zgWNA?f%Gh1jn;rY<|X*~9!1NyS@Jyy-uJCJA43lfkUTg?eJJj-Z6"
    b"zNmz&_G;@LvLJA*5d!zqPP?tD%qSsIE(eGu+@6@r(U6~|cnSCQTgxt7W?XOBlU}FLY>;QT2pB@c7@g)kL%sr=)l<Pe7bFUxW4TWm"
    b"bI{g#ys@#craK<eBo|#@ac}#%l9(<vj7!IjtS4SD-3=_8Q)-G$bhW?nLmqv{=?BIZ2S11#isG%g_J{=bp%)~Smakr*)(^WEx)YG="
    b"115NB+;ty>QtI~`?s^ddiLHg}kYcCi1jU-XTS2L#-D~)D56>yXgLd8rAnj$Wud^MX$bR=I3ro5aH7YG;9+J*xTN!Gt9TU0>ij>x^"
    b"W<Tp)X0^BbYDfk8g>23gGG#3kkfsiF%X;~t)kVcC*{r0o8^)YvS5#FF!)4CX6VuJzcGkxGUW0qfc*B!enBS{X|Fcswp%m}f?w3Mt"
    b"nl3r?RYC2M>HQeZ{<`F9V0$vOqkMZcvr0%+;p;4K%BxWdcn_Zln)P&)BAgyRV|oNMQv5z2wB%S~eyDf3^#**7N5FuzuDGMr1$WW="
    b"WF$6ug&mamdH56cYvn?$zZ&w9+yr=B^4r+1=+><T%8<4kRca`5&2ZpAP+@?_#+zY1$}!A(^JU=tp7EwzAJ`PvWr>tNHGf!d(JL@6"
    b"Z;-f0=67EAp;(VZkKB<}nQXP~#VDOs9*I+O=m4^RpG4`FD0O0?nSa)9VUA5FiOCZqy&CO40At12*P5n$AV|7KU$4L@0UyH3hC?P0"
    b"XauLM%BpVMFb;KP0}`?fhc=aEg>-VXN10uNWRmZ&?LV5XQ6@E(l5V6uE2S?$9UhJ_zGq%A-3@XZX3`#`+xY3|hr)i{S3k(N<wm>s"
    b"!E{H20$U15nl#SMH-3P~uq}R&zZZ8ubT^RYLN1g-IC`NZ`%R>}i`<Jf4mu+Gr7S{FuQyuLsd!x*f4TMxbnqhUkLk=31aCPji;^)^"
    b"t&O+tae}pvbsIO%9wktw=ZLHiJ;_CcD?&X7J8YrAX=8yt_2{n-C5Ocme&h-U@<XsWHfw6Lg3aN_grlP||5@Eh&yP{{ktE@n-DVih"
    b"SQQ9a+PD-R*iG`a*=>g5%}G4q425?LM-Y8AeAumZ#XELS0AKG#(c+JA9KtiC3rAV$KfMy#h3Z~jX6NaYh*;aHbY@$CU#HkKux9xR"
    b"h*2ax^P2G*DUid%!-IYyQ~o7?(64GEQq8yM?+Y}Mg_AZ|P%2oL0ExzZ(=<5xG7{~pLPg@5k%2crTg<Dd)8^EKZZDE0$Bp*K4lu(5"
    b"DqS8`r{)r<zjHtaU2}1OQ4g@`M<6m{Wq8X4;L0y97#?79N><Wdcfo8OXc`s4izz~%4hCfoaw;Cg1){QlzB1n9bwMjK-eLKh7N+a_"
    b"JAgN}?6+-)ts##Z=<KCC9}CKg35tA_c9*h3>afUy8}wyzpvDNn(6mXzlUM`|_=xDnCwlb~(u219)^;g~!m6Y$yV8Q9&4EzbV_14("
    b"x0#0L>{;iGm#yFT>^9wSHW|Utz>D*V<<oFNCOYabTRy;_of|>UEXy9Ay&n0xlqK+GLV!(!?TMyrKR*($Q*9F3;!%sYDnqr?HBDWf"
    b"ZF|O$l~EQVw*fbCz#>@1h9>_OLRgWcsKl`JD(?=XvHp5ja0+w#4}t;szx};<b`S;B0v)yj+&4BoIABPl$raM(N(rV2oafUD=`-Wa"
    b"uwITP6n^18{&;SD04=&3Z-(^}IX&WL&AwxNOMW+g+OB7EXJ~t5dry<@EpnX}p{EK{tejX0ywn!OYjXgSvX|2&ijm4l!5^m%61ypX"
    b"TUE4*p=(igVi3Au;=eh3a&-18lXRe$Y&mT3h0?cuJlk#q6W}8Pjid0W%E-m)*{=zEqAMhaxoWR!NoWB%$t^;Q(WSHpCHXv$R$n`v"
    b"rzggnVLdy10f4}+iSxjCsGE1=O}8GfCRIp_)xKf<*gISoX}a;zk?Xry)63RR3~}mu3D95w0?kor99cYUP;_%9C9i+2D-I10<pqV-"
    b"X&72jY>;E?JZndW#h@+6lQbVSOXMy_TEG$!V`^0Gp!o4?TT}}2s4c-D8GRW92dLNG5N94oSpL9kNp~mW2}~!wJWaE1xhVq}%<d4r"
    b"m2H+l(FCdG84~r(c+;(yxTk9wQuPN{KQZ2P>*4red$@4yJ~V$=Uy7o4Hqo(1=J)t?Z;ML>m*HiCIw2_aHCri?2_|6et-Q?SqMDWR"
    b"aBVxzuBvkAMRYPr0dh!Na8gM;%UXt=U}!-1^7?rthh5($dUwbg)Y_Ro{e8{=xgweLoFdeuOj&Y^3~&hQ)iiTDvU{lvA=d>0L-f2H"
    b"C{&ozE>3)xLw;zy>DEJ&(g`n7Y&@E;Et)UpJJPFqG2e9i5pst`3PRKJ$bS4j=WX47fFzs!raM5sN0NG}o$L=Ke+RBp<T+H>i6(u6"
    b"g;(N|WK02-I_7=Ph!XS|!6W2-W1HfH=BI-KQCelwR^N|sS#GP$GeK64eaYPQhAj9;0H|L9g%D~GL!g62U~1AvC(X!)vFO7xhlGiL"
    b"&bU<f0UnCDGC4OoIxKPDF0ouisyK_~bi+Nf+ziuE@XL%`FCE+OEJsT&?v|TwI(yqq*96^6yI(b)@n+oEySw#~oXPFFZ;#CHyP|iL"
    b"xn$Yw94ASRf!(nemLbEG?@^&*eH~X2LABE4mXAH^n=%|I$QH7$jw;N~9EuQB;s1;r5FvYZuWb%Wi?;*>3LVRcy=tI$@H>s-S{J&f"
    b"PYDG0b#@IrVswEeM&<rk@=%sfl-Gvew{7$V)-5B$rlU&x6XVUWUc$28@+sH7wf3I*X4=p7NZWq4>V9m#nf3#S@opajJTQMQF7&Jk"
    b"9cQ{3)l$TjrpV&J@G`?+{o<Y|q(5k$u>x^=N2zuoX9aO0uc*|hJ6i$};|7n<*odJ`EIF%OwwRvWs+CK>f-hVcI5Ail;7aUuv-qe0"
    b"wk?8(BST{VC-nvJW?t;CPu`O_vJM0#h)es3j(Y-bz2k`Pnek>?FUL-=P%$liV!oO7EAEl8(s=woHs9Rsr!dT$8IR2G0qPDQNBs;H"
    b"_uw^Yhx9H`>7txLH4t9paM4X&T8I!;oemVu6>&T8h@>L5JCTX=Dgq4<Vv-&K2(`A-U_@kSQ3gQT7n*EOxeu6maDA5BT<xcLk=Rbh"
    b"ZV-E^^jV<iqip5NxF9QzrzC}qyFECujU*S^IcIuex*4`tWj5r|)%L3Ka$?fOcr&f%J_MLFmor|m9(k|bdNa%ihkvX4%=dxubK6B*"
    b"O>$F!GH?oSD<Q#3Bj1z_s~Aw%$}fO1RUbe*?(QgI(zGoMuO8bGo(+oKm$1mN0g$HrL}J~W3RCx}lU+3?V5((<)q@H$*-c7nmE^7C"
    b"4Qg=8H+YlA`wlc7POcdH5N@extW-l$CBT@c*?lq<<mCksR*yuAkL@?p0lFBaFsEAWM;<WK1*~Dm8z6Q6p$E)x0jh_f#@)*vn7zxc"
    b"=$7f(sHS~^-Wn!Hopm!EqBE6W2u!R(2c@_^mdK#D7y!0dvv!;F=JyPfaZ)DA@oF_%7A&H%FH1junfa3Kc@`y|(^qpO26QrKLFAFA"
    b"qOUt%P3H3z6o+Ci7GeQMzAu-&eD~J2P77nJqWkElgY?91(+&5yQf?s+72pSUn`yWdr(jgFA8FPP4L8GbmNZ!#YcHEVH>CPljyqS`"
    b"vp}8z(USBN;%QcPLsI3)m&S65?kngjM#`sS1ZS)SWJ^=`=Ju6A7Oi22L`5##&z;x#btQ0rJwotAfM+89-|je8kWIhXNBF4BQb-zi"
    b"m4s*c0cDB2t^F!Gg$3}mu1oExLy3AU^qd4bp4n`M(HXp$)2ciD*lKe(JFqW6v-u;l&9pnPRrH44Jwcjn@4#!ot_4g(QQjEcJx99{"
    b"bOwOaR}YY9Rzn4NhD5`4g?0tB$X+>(%MO<5<fcq1C$T`QO6@L}H^Ii|<xPj)P!f}@3$-^bXU1(`S@xfjRA@#+Kp4i6mB2;hU>;9*"
    b"t1P6;1PdQo{7AcU2Gw#<s?Z~|>l5?Mv>%~zl{`vyzuDh2-%R_Pj)4t=ll4OfnBf7rxuBojS(zTWpr=ZMu^bX2L=@y>6062iwJU=Z"
    b"TvDJ~UQ&C3V-s|dPw`k3Gy0?Cg=;zL^2SBji(Q8X>3*4K5I!RYk_yaO%Xf$DnzbNwQ0AHoV~F$2NqsBYtIfLU-hU%kYtnb^wp1y!"
    b"nb|XIfHt>zbM$?!#Mfh3dSbV^8y?Z6`_yoAw_KN*KeyaW(<@)@4byvMnhkFk5n6z5NA6v*2W=}UKjkZ+Ad!KfzuH>@lqo?+vX*4s"
    b"@gzaqjZPffHn&|t0Qyf!4CU>d^G#K;p!~GR;4DiT%+pk7kg0ar?oa?^sKwmbOXRX<oteFtCChT4lObBY@I)i)2H%O#$1wE7QuE8y"
    b"gnG{hrkY>2GIsv4t>%ZuPB|bF>7WBXM;!?l6qSL>7|8LYSDBylktdbmgQ+SU4+wRiL|WRulJWbnVVXhMXV|Qeik?4GE$Air(X4c~"
    b"Wtm{G-ryxq>{C05&a+8URo832wvBp;SUJW}acmMt?K9P7)aPKPmft6D2r!=<FAOS5hP_V=CN=qE7ntdT!afyCq_B&9<OFl~LZdq="
    b"*JE=ZJHbpZkZ#?)FYRR~=!r`A-gab_L-MPLRuS!Y)?PpnHAO4^*|-NEV{#J@II@uCk7!hszLoY5aA{NS((PP9&<1@LbD)VFY(YB@"
    b"tkj#8g2_{`@^^!WX*tdHRu=K<J=7H!bn9_U2_%d4phK<l+^+0@Q7Uc6AVB-Q8=02m6>zTQ<0baQa&tF5&^o*!QSpi8=5D$&HPw;O"
    b"|J-zQw_VA9UblU&@M<E|U{`NgN^dYAO2jTWAIOqudl3YXm7Gd4IA82J6)NzZ>yQZj3B;SWmM()6U9$+2#1ZkSKm!8!CQNKgHx-zt"
    b"{O#f?4FK6pMnK6I;BJUzVxtrFZGcg5lGDV1iX@!g@&bmX-$1z}#S$7({sxiDmSMu$2kG{4UErA;%=81u6^VfbZiM)%8({XoxWP<6"
    b"02;_DeL7j?UUvjoy4?|GdIE89m6_VuP#(FWN2=N6F04^Ww9k?usb*Y*F_hK-%C~-3Nq=z60DVBi013kJm?6B5zK!GsEThPo-bk1="
    b"Ib)YcO4j>qq){88#(;F2_3NBN<u8%vcD|?d6QKjK!z_bY&;^;uSbyNatx9u7rMN`ceu41Ftt0g%*2}#T+wNK#hM=d9EGf^tV5S@N"
    b"s;q!E-3IucUXbE#K>w!~AV=~SFPPy5vUZi%D0#92oc#d7wOjm<33Iz2%ya}pefISBnszwC+4SuOd1rc}p~OywBx<Zbpyf$g1-Qmb"
    b"o#9^4pz23Vf&z_L+91apQBD@t%kANU-sW3-xp=2tJLWi(DFgyrshg4R0}!%czdehQj4u>TZnxY9dVJ)UYMlThWZ}?rhsf%-`h`hR"
    b"a4O%@&{N&`;3M>&EbW}m)DyGKFT3RpmS~YThPU_3Hoxp<++oW00=#9m`DJ&qZ`pkxpY)BnoFzPZU2Nd16*y9W87S`CJtZmE<HNd@"
    b"u9dsej>kt{fy7oS-Xc2hEI_~$<qIIdT7S`LHfC0p@d1m23(TFpShoG($dpTe%EwzkN%79v&1kLYI%#)j23Jj#@XAU0^%QwBBa+9;"
    b"V$Ux7%`l*Xo;+n$&&)Sp?3V-zJ&g@}@}~Lbm;FrzIc#d5I>6jLkQr2_ogd<X2l{~;ROO9jIo1wYe$Eg-N=?i43nvR~L@(x6K)V5I"
    b"=Wj${m7Y04l#z9dUXJUACZ=b`R9mv-xt|KV3u>j3W;6r@mtHW7g%lE$Q{qJ~`iW&#8sI5-&0tktcXGvXSvHmaW8IYRwe(ixg;&~t"
    b"GE=%)yO@CZ21dnvBrAXB1atQSBm{D>AYu(4Il<h$5ai+`pAS<e?;}5$>4*SS+UI@O<AEP~S~XkaWQA0w35)_fdF)aoTKim>HoDhj"
    b"737e!)naqnDM0SM9y!Rc_DKySse#mjb>FI^Qm78~q*0auzm#W&P?Pd;ho$+C6dk%eP?8#X8D>LI{xQV+^%0@%0s=9v4%*KapiR_u"
    b"&Xp`evMjhmlgqVBYj2=PKnE}%91qtM513yrkXl|LZEmB9c-IH!?u10M8o+h=+zICH1zkUH_H{2zjtkAEkU*B}nHM9o@<fwC*Gr=^"
    b"r6K6~iqx<iZGHiB!hB5E9m0H4-=cC0@j~+Zt{wU=jML{dQ+|S^K3j(AitF)fJFc=A0p(1eTunZRrdLIpeJE6KC6d^w7LR6B1(OOq"
    b"TTaiChDrr4b|4HukI3!v8@zg8E&LHV_sj?8?gY$N9h<r-`Mm1|^UDqFGpDJO^^p_I-3x3a#BCe?kq>&%nq6~nO%7f31SrMp)+z4{"
    b"+s+}gzxm=k4>fI+ymCD6ylO#%q9R}~SewxNTyv5tcZK}63UkeTX`$Q*o-^NBY!^0C#4uIvnE{-{+A`mD7OL|Esi7durXnMTp+X?9"
    b"x@uy`B`uG^Efcr^wh|>aM|xvJxCo<2h)=EhQ{Mi}3+C<y;G5wFm&i8On_f_2<i!i@SRnS|R%Y7i1;}2RpQL%Bj$ZJ0>Z<7lD264e"
    b"C~4#P>u!*$;Qw*=CQGs;Np|JG#M&fN=AriZ0c=6F0H|`8gesz{O%n+J-h5b9)J;T1P0gP9rW-?Kym;=W#;h{%aQWV_9hYI@hb$j?"
    b"HHom{#yK)Gi3RWi#<BwHUXFS!QZ;{nC*&$fE6W14Z9TZi2!M?M;mei;I#iF#G}Kur11G>Xeb;8Xmn`(Ae1vTPDWH>yK1xd{trC13"
    b"0?v3O_%1(0nzD6F_ZT}f$d@dvA*ia-@*0A<0408cpNtc7VnrdHqqJU^0*-f{Fo!FYxo!81U3x-pyFGUAo{&QW@KQ}-RM+jUfbbUh"
    b"9dq3El`j~12!k(RJy*KwI>mIGGnh)%`cU;NZ@6|f7o2<f9quHk5ePaFE|yRaxQ~k}?SjhVn?)`3;pLqZy@mBbR;Ux9Y2Y_W*ED_U"
    b"if{p{lt+N-GK4cM2t+^(n(iZ$yw1)g)ZREK-A}{A9~hVjaW+$M^{98t!i4aVshc#>(gfgJkj_1-TP`qPmkfw^)|<(EL^{i7*5`3;"
    b"4aOT7kUq8E&-6#n=9}i;HosH$XwW5hgItUt-YM}mrLN{?wD5tz=N;a?89APjc4)yan}trrDG@wk5`&hfn<lKNeK6hAPZ*~liNZZ8"
    b"Sye8>=MrpGr{bZRzT1ybG%s(DJ)p*xSOZCxeWN1cg^)e$0p?Kn=v{b<=s-lE-%s9uvZ8LxH<SI$P!;=)1I*}w^dsx?#||)q2b`S&"
    b"=68!K_u6|^FeEJUbWYJuZ7s^5BywyHx!rf!>cFwkRzh%QxvD%kzs$Ao%O>GGeYpms3uC5oopil~29XiE->e)rvJhq1D>W(LG%odM"
    b"X`2rEkRT#L7effMli*T<BvB<_@+H<;oC3CQMjhR00_63gy0P9&<})Auo%Lok-vIvn&VDmE07C80)|A_M$vraha>vq|Wail=ass*X"
    b";I2*u*vnf%Rsn`u;h<h0Q(om}BHHpab3AF#=u)6)@;)*Il6wU_QhA}p3Wjeao<$oGz3A#CS%1`a<SNFyqb&n{g#3Nk_dOI#o?0m6"
    b"1HQCb|4VKX2`!aSGJLe2Zj3jR^`4~u8{^Gry(}mHrTJ#CU-5$<o>2$2LE*HegAlhalb48*a|^j6CYd)9gtw%O-PWdpf_hoZ(q>yy"
    b"O>9*lLk42Tfi{?nKy>^N6=e7X=?Qp+j}5IfuQGNCZrlfiCF93cq?n3o5cp27%xn+ZiSl0U@LECJuzzXYKguLi^Lj<yS#BoNzqj0s"
    b"rkgKqH-qu!6YDz@)W-G;8v|3AUS}XA8masXLbe6EjkmC!jDT3;dq#Mc>j(_H)A>IgTactPPu}!QP9X)64$248g{sn9Y{4NlDM&d3"
    b"jAM5CQQ`zV04;{V4CB_FNSR1cRk=`07|upX_?^CQIF)OvpRA)B%gto^_m-Q{bn~U{W-#7-V*Pe3wF7$YDR#S!g0HY)P$bH-kd*D$"
    b"y{)gFq1>eb6qXb=&dWtW(GGc_aK?V>@S?nqK3MIO#B-8sBuRUx9tTy#*kBh7bGq*6Mp-Qz>}5nT2l{{?81B#Vi4a;sayS<SZWhmt"
    b"rRMicHNRx5`9ouOmavVrw^GZY17tIik=~0rWm?BbG`9Cxdx50NmU1@KwwgV2khs?BvNom85K!4+oT;Jny}`f$Sp?FhQ%Tvu1?eI1"
    b"OaA0Lx%AmUxpQh)=%k~B04MU2P~?ViIn7te?K-)!)cl^Q=9g?We`xHsPI}d-dBoWf%vRY3<rqc;7NKQSJKeigBhnEHkSNwHFDM8R"
    b"k%d6r7XM7J4zS0KT8ej_l-O%I4v8Z#InJouRM3(n0EFQM)avBMm;u`mE9}#+J}R0drpYCV^Pxh<b*fjtUNUzEo5^DHt;uGz*?eKN"
    b"`9rI>xMru|6|?D>1WAM?@CUM-HWJ|MwEkG$Q(HmuK^D750$~{;%b6*cu?CZ;QoC#-V0&`?r-N}p4rZ7i(5jn|EMP$b1>rN7jl*c!"
    b"15kCQ&Z!2iCi4`tY=AG!4%!kwyNvEEHNR)7`6XM;9~!$IGQH-*%(;`bQWGMvq=<o-ig8p%dTV<(a6z;-qcLl1S(c`mSg)!|73%qv"
    b"MvYSGp*yPvqI!&&!2~*WdZ|qju=_L9t7|F|p?V{o-bw;YrvwQnoyCB#XmH7WwpMN|HNR)7`6XM;9~#?f1vlIzAOWkAd*~`a9T@|+"
    b"AxuUUIO2OCCB<ja+5_RVTq#BA9XynUI=VN(>51^+g_4NA?mLK?^GN&+3ZMJ84hu$J7jju4D$02Z0jb`j^AcSz^JsHXYxH)Ob}Q8R"
    b"?LwyLX3gB#Y$l_>w%LqEe_^xvL!<XbD>`!Y?B&~Qx3Z!9C6O+GPgkO(@aa8r0DzWA!MCVl46Ak1Y*iB^B`uHO+?;Fb_^48OcHp)A"
    b"Ja`pVZGYsUZC)biC8g=l%-qj;W|e!OHbTjrayTW$7b55}^ZF~U51hqEi{{p1Gns6@wb_hDn=h<3e`t2+ozysn!T~q{25&s7aZci|"
    b"3?COQdb01=S_1pRi4H|Tt~$R&MM4k;T@?&+bfx?>P~~(Ug7PM^2D=wiKzF4neUO2cVpuy7K~66RqilDV-MsslZjneMmR)X6dy-i$"
    b"4&Kr@DhtR@`<et2v;N540=lu>Os0QtxfxA2-`Q>k<IN}5Z(&X^8+*k(G?--*nIEVxa(PJ@At}hoy@~lJH6(eLtk1h;;tl%E0uxoi"
    b"Sungasv7`^SHbQ*Aq7)I)xvo>drKZylK6_t7D8lLrXCYd8$6Sd+J7g`LtYUfSU(f3ORga~Y4f3ecnaNEY$lV<w>F#6X!C{D<`2#8"
    b"e5Gj@T7r`}z;EN^f8^N?Qbd6Hh{fkO10N1!2M$+0C9T&ELW+4KZdUTe>8l}PhZZ@K#(Q56wrZ&D6Iv@uE<NPpN|gkm5I--mWSTtb"
    b"^m2EHY*i)P4Dgi7yB?eA$k5P(rtJUlzJ9cZZY(#G>EBy!M$^rAwwu9t^NID_L3A(yG>8p>FWM&2V9|C7Jjal`(HHY?vrIa~fW3-K"
    b"v~_yUlsfWr@a%?1v~Kn(G-C_|*PdOVi6LQNLZ2@@Mx0ksM4gH#$Xy?%85vptKnG&%0i+xU%*j)|n&JBrVMu6D{D)ckt;J?C*?eoW"
    b"8I3kySZ)5$?2So60gK6k8{z&0xB{U~P)2D<03@G`?k&I~qk<Nlh3L<b*^b7<BOZk#*bEu=nz7hLXCj$U-toXTRQ-QB>pXKA{3L&Z"
    b"eHupkLO4|B^IT%M=9P!IGY62mG|Cd`F-|r@wVqI$f%|JFl)GC#H<p{p^zSV<qv_^5+s$CS`NaAytX6)BmSEwL?2*C|13Sz~S+;|X"
    b"w=^WWf=Xfa>5aeC_mrcUS$FXy%wSO0hq)G{esnd5y^#_mw5K`>Zv#cI=d+q0L|L|i)O&<UC5izo3iH)>5Uk`2U}fZ9ZZokg>W&fd"
    b"&GOm7b7!%cOg7)zY(}Ha7gn1;G<#3ry>cT*=;)z5qWlo`HfItBt*BPpJ4)~rpcNMh1Ir2@>=~kjTVAru(=fBRO{aS$Xzci2Wf@eo"
    b"W19$g<g{j#qM&0nSIv}&lwXy1Q4eAdSm!_jP9z{O>LG$1Tl#3d+}dh>&sg(Y)|x*wcN+&%u$O8uL&89DJ8~q}7SVH-55DVGZG#%x"
    b"@M0!EE@u?z1WF7h=>hmO8g_27LJ^E9>&#{C2mrXHz=SnsDq<XB2Y4URA4uQ|$gpPuVaN`$?(D8G2{l7f$yg?<AgdmT^om5g`W;mT"
    b"u6+Xay0hO*4)_K8&Ex>{wFk`L0`rj%wnIlJ7HNM*Cai0$P`r88QQhdX-@B(Y;G!)jN7iywUC~HU^USlt3*gH_)0ZLHu9=MTcz_9|"
    b"gcGI}8hj|_=J5`zv&#v3c8IEbJr@#Uu;MepFeEY%wS*6A%=hM+U$oc!n!)A|E#3lS9j^ew(`apm+9Xi~datm7Ab(ZfSt`D6i2ADH"
    b"L#x=Z1YqEZIVH*)K-bgENhMY%$OY0tagmtefn;8`UVTLR!$V8}*NMay{1}ofX>uf5a`LWfYaMWc8<`E`pzx12N@<F{iSZoeG4}Hm"
    b"*z47E?*TKp;5R&ACKs5meP9MBn2)@$VY*beJ+gS=L=l%z=aJ7usGv3^ci*_lGLvKyqB#Zj#5FsJrTC!qm6o(9!y+)TAId3fRS_w6"
    b"^a=uW;tnWXz{k-lZo`BznlmWD!#w~O6caNO;8-$L>Um@`hb(Lj$VG>s)XIc+LtR&*$_5Qx0VE|6Wp1C$S=@WW%<eG1<_|MD<X8M*"
    b"28Vp+k4-F@uo{MfhF*oua#HF9wNs2)v=9-#b;-HFFlGeeRxf6!QT40{_Y{J6tnrcshiNpb!anD=+hI>_si;z4vy5xfp3XxC;rT>F"
    b"<pP7rc)?DSe?AiX$qNeB9sTbTm2?UAO)uBb7(J0mfQoTCJCn<2^`To|nAsV><qI=8!~BLf%-|05nLl<GTaGhZD2xRaAM;-RkqM$2"
    b"VgdPf&Q<Tn#26$}L6XNV6y-J5(CQQydCCqosF?%Pfxb;nd)8@BM<7rpt3ldFNv}sD+YGO`e0d3Kf|lR>>`>|?kdK5;@(FX8g)7a@"
    b"aTTdZOFCHn$*Ow8b~79Q3$~ld_-|}Ce`q{w=&%3y_kaFB|M}Oy{Ez?fSCVf6IW$v|!yTwR5Rrj#IK5_}B>7ttRC`j+UBvB%1qTdY"
    b"_5;cT*}}g%ezGzG5YwV>CBHmBSGji>F>iqSr>BCO1hobK!Re`<$-V~ZT6AOkPag_DiX6*OggJLINVX9YW3n)cck_2L+F%rGfD4|T"
    b"K|6_GugSadEAP*x6kU{9YVll%ZB$1&x6^a8j>5=4#7}X0J?ekS4$9KO70x3Y<p!ERRL(19V3$|^(`x5oRaK~E&9!NaOCMK|>Tb}i"
    b"`Y8g}Cu$9oSw&gE^NRrsBYy!C;2@E-J+uTJu(k1IenXdzq%)MZcqG^*>*bA8qdPe^QpcANQ?6lmT1PNE%C@fclzH--5|ns$;k+sI"
    b"nwRS)>i7D4ef}j$)Iw3M$M%fH<Y5uwBSup4;%lONPjnlKTbM|5Oh;NqGEVI~$#=}$i=mYB_DtygB+5wkw3;Psaw#g+|H44Xq`+nu"
    b"R6wWSbWG68Rsgzm_M34Pi8m^f{&bu;#kL_WSI*Cbv=I8@Of%%Xy=<lGWl?UO*CoWL0oYn~>HLjgb%#1-VB6|eRxmMTbPvgARLN3u"
    b"j`KMH3RlvG=+5V5O&a6H<>v5#Vhsuv&r6ZD1}{}3O)vAZVVq9_6y#`68-qflJzGWeVc~t0FLOSo0>slrS$!5KtJqYjHcW0*(2mLv"
    b"PmRpYjfA+(Gg^H5lJZJPvY?YZ{hdKU$0uk@=Y`$qo<L^hmRlY+Q72E8lm7g=9qPBlWH!v_41A{5YSVe%Nzn$~4sQL#YEhUfF0W2+"
    b"EawK4bmRQD2E{d~l=AXSB)*ilzj}*e1SK-Jc#ANo;!}xw%lx4Rbx<T-{k)pw2w^rwPRsKJ<yF+!Yanp?npIg$7|*MVV}>gn45Vz9"
    b">4D6;D}{J;tNo5tI9Fagtu~soc^d|5i?}1AnXS4bVQ~=?5>f6BVfoOkBSo$)KA5&^M$iiI)apD%DHHV7=?J16-cWdNllOMtMr54y"
    b"U^w|UD1kistSjHTq=e>@OSbt}l}6vfrM|w4t5wdna(<|6)Fh{oxG9}J)dcA7<S3%qHE&r7o>)Y|4u8`<n_AGGx?g!#mIx&%+3Ri<"
    b"NXi{1Zk1SjvA;3_jz#bG{6aa%<be#0&Rbdzae0r9AbxRAA(b59`ez|bW-{^0+HLXT{DE6bg_utZ7cvqiqUF3;tsu@3@vFGFEKV*+"
    b"hUwx=k=MWe>;HZHpTGX`&wu{)FMrv;!5>r^%avdGU;p^8|Ed3xjMGU(LXrL7{_)TKzXC7#ZyMy=zbSVYJwEww_HO}25{5YSPfq0u"
    b"B?VUd=D&s81n`B`KUqb#$Xnch_UCuUzvWLw#SSD`_=}X|zwh5fb{BJ0e*1Ju(~CsSlG5(aKK`uFw&-W)?DZ4=^S}P_A7a?wEPwgG"
    b"|Ld=RagucX^}ql9-~O?sGCdAQ`dE%f*&A?F$@O1he}!26X6`}TRVv)ZaQ<3yDJVPgBuD8G0V$+tJA!}^DLfQ9_uS}#+WWy6Q&%gk"
    b"s$8{KRpoxMP#~AClLL1bQ`BRDSs4x?gPZ47<SSbk+E&c0|GzYAm)LMU17mm(eIll<ygU=yG<qG9AwYci?zpbnn`-u}ig^GeD6xNG"
    b"M3uv*=Gkf7Y7JU**9(ztQz^+0KiOe4dqx_-D)()t6qRj+H>~fS7Ud0NDx-xbX1Br!NCOvd(>&P}8|pM($-47twkgTqTJLOIj)1>%"
    b"fZ0629jcu`A5RRqn+s$scLCH_E>I6-*`eY{a);hzxNt#1!8F{uVD|ukQ(4%tuI%@y#a%6`jR>>J_pz#-1^Y+<uMYR3GSN|`c~`!!"
    b"70D%;CJZa&K#{n^Dqo%ohS2DpuuRF(|AS7!?R8CgwW=_p+BOoMrcu=$q2q*LS_7`!TBm?a5C$@V-?<!syK*8+9=x|=%*JOXaintF"
    b"aq;?zWHi#EhLoteXy++Q@V|^r+7%z>YeyLM1YCM8>cD0^v2Cg&005WWVs%7ejuX4mDEEmUP<c<NTqPX>e(i{$W1aEI5mB4$D#0Cw"
    b"zWn9~n(}-ODe=M)F;{Eb6%J=Rxe`pAvfucAJdXaBmotmmAdvUr-JxI!b{wefl`{HPn1<Cs{z0!qHgKJ=-^ugX2-i&M1bYyC)C{ct"
    b"k)55eYZ3>^XW-*agp~T(!4hHV_{bXS8efTEOP1uJ%fqxIeLz(-%P0en47nw#SRwMm$Q;I#d!y!gF|FDLuU%m_U+ByBsxhDB-~GxP"
    b"FqrHxuH748L(>C^m4O_6b4H-xP#zFbAH2qwzK}>|Z+UfJAf@<_^E!@liMS%x(46?mX20@;c)wnrW*Z?ndazC2RYlYq>lsdjJ6fj|"
    b"-QP=nJutBWFsO~7%AU&_?k<1JP(aA(QJ5N;;29qA7fD2OzwG3&$SM_BnB;@Hb6jHur2sj5xfxV}$cBR|nd8BMim9D~l<>TzW5V0W"
    b"#Sh6XGVQc4M&ty&ZAL5W<3wL1UM&trzr55izj1@v{DANV!!m_aX6Xm{23=TX^Mh<P$xL*3a2&bV{XppnB__Qp@BEMtd9%$Am6(9#"
    b"4(w;Z%-{*Rh4I8Zk<&dvGvIQ4ZB-Q65fy$h4@QK#B*R{%$t_x`)!g@_9Q?yRF}9u7AXFGV5d<npLNRvv#7IFF3W~CYjs$1K1=I@q"
    b"0G^W5aGB}22ioAu8;){8-;fCK7>N^N_bK}Yxgo#%!E6M^a=ldgd~H-2WP%nsUX^B*b77v=gph=izbz|~mm5cz?uo?34ZCqYjVNxe"
    b"kOQu(_l~ZBK6(V7;t1K9a<)-dj<4N7=c_K<kj7#A!wa&vp{1@%CtOQWhaQO4pkM+NJCUK0d)abPgQoS26ulXU$;llpcu61pvf(Mg"
    b"4x@<PspOV?_=KB7;t{MlEwL`som8+?@_GW+I&wpLRoamQ3DIv5Oufw>HM&ZDZ~*Qz*wiH2+Rp>Du;tdv+(Wv8hA0docgb`iq(r5o"
    b"&3jhPUCny!DjU4<g4x|bunoFU)^4y1FR0p&t<PSd-`5oA@$A*j2lA0frpu+*PyP!hpk}pSt=$QQWob$oiG^`N-01GotTMX0Ah>o#"
    b"N?wlmtE#XngWB9ojX+Ss3LuZvYx2ALR4}fmtUQpb%n9BzDiRoph|N4vENLr^<R0lTJmqPAHROZss3PdIoG6lb#i-M*J7`O8g`z?5"
    b"!Q&0PyDL4=WB3>01p;CstbuS6I_to$mYsgO0!l<*Rc@zMuytd%>4xV}^{QPNE_U}w?v>%Y-AJh2+HI3N<Z!O--pr;BXs^un{t_a+"
    b"bIxG{Y=z)>!C^?ICf6nRpi{ks{01{iM2WA_%4{o`FhPubNp1xRkT`88W}T!8C58USb^>Xf$IV_{UJ&{xG#&tVb3wtjeGsuTS9Z8^"
    b"1CaZkh8tDd(O5(`_OOByNvwDtvOv1pvo{rVk#k&8jo+AWcKfURm}0`>oO$jJ09m|81-k<rG&yHkht2+?YdUs%&9(V(Liy2rPTbM_"
    b"-TH)rhs3gJX}m4<LdxuzCiGTUQ$;*P@&P$%6<9!dKvt?;gKz5!!<i4~A>fWxDT^{SEannA1g+%ElHWAJ<)<V@Zl&kng{+otpk)7X"
    b"f=dA&4{%Usr70+TF)tz_@_=(VcDI5xM+qwVAGgOsb`Lv99T8Kl78q<i)1Y9T&aSPA(6+3qSvO8Fn-?U{28hlu{w%$^JE5T4=$@Tm"
    b"Bg7xtU><<=IDs69C<}a9eCY&<G<+PKkd#MT{`+uDsSn^>)xp<%s*|b{<iv^ox=yN7^9(2DjU}6I7J{TjXXyh(owr3&)s2<kVq@5m"
    b"GV7;CYB}s36zgs~d?%J$$aI)}kuYw5E7Wf!^`NVXI)oh+0la+4hIS|fT1q#vZ@G{q(9QlBazqRhE%|<!@%9r9G!2r+y0v^3Lw-zT"
    b"$!jDKJ(Wu&>qOdTDP{fI2WE2u6yCt2RXWkGe4x-(|Lg;8?VfzFxqzsbf<>*J4}0x{<m|DvHXl@7Rg(|83(6LVwa}J6ppsP{SMqtC"
    b"jv-i2(Gdv*4rz%A3aw#srXZ<hc(eXaD_RBH(sC@1o>G>yD8h^n5?bECR3lVG=T_!uyYdmR?^IRoo)NtXOB^by6<PZd2)FNro2F{="
    b"q(JQuHQ{op;N_3k%oQO<;@wo-RAsWrk;3_>{gtU!uyy&-ytjU-OZCzbX7_}|L)=bqCr^wryCby4?4BJ#MVK`?rhuCt=#5)+<h(y}"
    b";Y&x*Rw;uc(iW(P;VbWcNB|`{ag%pTN0e|5Adi{Fq>v|Dw4Xz35sq1~C8*FQ<e5TyQ<<vB#$(DG2BU>%Whv+Yc%=snZ+fmX{g2WV"
    b"#Ggsc1R6bA9ej{n$W03J8CWjV1*!zFV>=BOyKMS;%xKFw%xZDIA7Ai2iBA!AH)WKOlTZmh!QzS|{<VvJi`we4dUa#JIUJxAzlw7G"
    b"!v5WSxqz9Xb?MkU-`KyKU#U17tv|nQe^<cn@fO5fi6IsFhK^IaB)u5vCD&@>+w2XHC@F{9I@E|nakMw+2{3@?=XwZrQ(u#MU>6=y"
    b"mRr@bAcR#m!)Yv!CIcmA=9gSY6l-Ctp&;&ixKW5=GX$wU+z>-$-&lkPXl)H2EJ2*Sjs&lTGX6N<P5}pkaP*Cq46iR;VY)BSY9`nL"
    b"XYBpT8A0OhJ(#|6#^wu#;ZdQneKPvm6}1<qU%F!VM5Vys^3hA19nrdu+M>>&HLL)J5d=|yyrw`o<26;4(>W=x<eN1tL}EaO0Rhab"
    b"btdO@VaiXo1t@hN=HQF5JVw^-?vYH(2^4NZY2im{VvoI?Y~QG5fg?-Qc0CBn?oq@qo6UW?N23n8pF+!3@4*pmP^tVi-PX=6LRrOG"
    b"g}ki1-&k)p^N|vxA;L`KDezMJC96sMb++4&W_FtG$9yn~Vt(rkei!EZqjuiS-&AQw^LOhJ6q2~juWaY&&6gM9j!~k<;D`f*c3ZZ5"
    b"7Q|f(Z-`HIwi#=w$`rTiV#qs(SB1Gx2`?Sv26Lo^A_}10u)88N-k@cLw7F^E{>t#mk>W_EWtbW*z4ok&q>uN&Bi2;8+m<6gWD1=U"
    b"GlcJDq*Z8)6N())h+vLBom60;Lvzhv5YW7Gg4w+QbcPuqaYJ%x;ReKfI<3|22B#WtCpQ@NgPa2nIuJ3;y>tV#5N&WnCQ+Z<uzR6U"
    b"Id#z{w{$|DwdSAbXtoFo*)_UHjKu^kNWzT*VY@1xwfEFr9B^l#f{Z+@rnDhA1zB3Q3BM#E-9!iv+K_JmaHtF2QIH8y0|};YhIwaL"
    b"fH<lt9LkTDE@3Yp9vf9`V55g)iK=C{<kT@tG+g9#XAM#OAJWfCTtJ>EUUl#}&AsTNzNyx=WiR@*FU;nQ%z!{c;w(}vUHKvrvX>`c"
    b"Fg}AXcrg<Kh$<Yt8XzT-HMZV#zw!pftBwHKya8vv78~Ngc)mG<-kw)M?-J9>8!lwmE~Pql31j(=5LZ@cC9N_KpodGxF?bE>-$gzI"
    b"6!)S^3a+Y$iOLER(Wpo~I0+`UFS3TBY~FRR9l%dtp@+9Pp}7%61Xqi<$}a_LPvJ({AuI%U@zC?ayD+5zY&j~Kk~;z6Mlg{VKOkTj"
    b"^{R|etJ<N@=dOlq6<H^F346HlgV`LxOugo5D)(Yno^b5U!4oOdWhQ7JK_Htef+9bm5X*c0?8+1Ju{Aw=qNYtjsRyQAQdu3Lkdq8_"
    b"edUJ$AHY>Tb&I+<(2&T2$b{2@b-?IfrR<-9kiQvq$@feso5%`T%?mOtLd!pp2onHI6%!?!t7zMY{o0e{T`p{B;x-AHq1r=(15tCE"
    b"lQ#cczZ0U?^22@;<5a>tc||=m14k{th}sv#u%psSV{^&YZ;y6bSX9{1bt$Wbbz{BR%%|tyUYT#>L5j7TPen7#<{P!2p>MCfi+lS^"
    b"t$DEDQVAXH-^@>yr1rx6?4rHouifd@m3?2{A_Oa$;-P1-7!ngp$^JdYHgXwxpk#qdLAeC;PYWRYCBK3hX1*Lth2B9Khc<T>1aAv`"
    b"2Jm&JVZ+FmL%lAFleDx`c0MUuW=55^ej*O=s6T~yNiI<o3zV3`P+K-scqJ@g5P=jtoM0o3_C@gPlj_C+X7>QKb_$+waJ8ii5QeZ%"
    b"E`S8P+LH^+<^vk0WJO&?;>rVTzQF?)n$yt(y8}W-COMqS$D92zmU;;?WjUdVj8b<~%6@QZlr0<yVRJX44jXk_3{2`Vez`jH0mB30"
    b"mVBXYBgiwiOVYIuu~lqc@3c~kfg3G6kjHsGnQ4T`#-g@My;N@P-d$$%Z0*L~mvY+2XjP8B{{$x$Eq+>Q6EQG?cM>DfMb>2FgcX4q"
    b"k?P5k&h51q%;p9d-8|&!1+tNq7cvBH;n@qk<n)joFm^k4H#Bfl@Y{BFxC=MPhm<Er;f4g;pYdbSbN7OFc>$f4ymo_a7v%=;j>=XA"
    b"B&KC}#=DTQin_cwCcqfJ&r1qNID@n~gjER3z1N6`nA_IgZ<?BMl!oP~@~{HA9U6pcE_VRcnUIDH19CA%;y^8ebn4#G<){IqaTIcz"
    b"?&+hZh1gHT<SmsN`;#PY%=Jjf0ln~P(g0FzKyb^l!;J^b?gCU<wCZxwlj<H|4ktW&ASk)=>;bd6peW4>S!h=oxbQ)U`%39P$P9JN"
    b"KIkq;pvG!-W$gohc?<5y_@L5&OaaSoE$kZf-Z*9=<JvC08&*Nt3oA4QwADSJ!?CjFJyK9g9zGG-r6RWL<X$K5$f`Y;S?qpmJq&;}"
    b"3kY%x4-9*-7X^`nhDGGqwJkD3>)e6kW&9lpyVNELB$|D$QR0Rk-1?JO(TxN6yn_1OdBAKgD9Y&89yF@s(gW0i+LH&0V{9Hk=O`?z"
    b"9smjqXeJ$f@k<ZDPB3^NX@u+Sun{&F5MTs_1lpw!O1|n(`=cNqRM;;7pA9-u2A~v`3<TY1`n+*!>C$p&cJWSpU0#eZP|1RCSv)8a"
    b"HxkKH5auDGkYKXzdrzXhXmwIg;v-1RM=emMji@A3p20sg_qvUif$RZKD(qj1N*&-36=AD<-osr>T#PPjqwr-IgFlb*$P>Y=E!WnK"
    b"3(W3=E#o8Xj;EePcLEifXD2i$m(NZxn-@@2ORDMDD^6=C$aXG2PEhfiJUgNL01ivg8vcD3Z1i8daIuAuEGwT7cL2zDnzC|c#lW=j"
    b"d(A^g3b=q(BxAL#5URJz2@5e36lZRxtWEqiycPRZNSTIV1Il*JjRRFpb$-34K1~1``(|YFCv<Ph2`L9t>e+xv;Cay)$|n*UVzNe|"
    b"S>kG#EKc6E5n9-^3fu3DH{E)m4Mf+~hi{BGyY-Us5oMv@7{4>WTkinE=NkR{=I>E^+{VmVLxk0GvNZ^x=(I~{7U_-Nso!i+<j9c="
    b"^xW6wRG1v~5b}ycz4Am)^|Zu%n;ermyuT;7z<X*1uq8L=fY*1-dnl(kvI!7)Y<^D1<OalNK%bAn0yz=kq#maP!7*7-6lJc+zzYe+"
    b"!R007__eiWGuJZCCD--`))sU|W@}A1msU2HRqJ}^uj~zeJGk2z=c~cyGmCqZS)(O6*rF#Ou~uwAzmI7OiS#R^s<M~f)9&*UwZZfY"
    b"$}unbEP-?>jhXe2GVf4u&P=N%I$yg7D^F$C8?LH}7Cit$BxTYe(jA6t{Ez<_jUpV{-$w$;FL{rW>JNo^FF`~j=+LpQ^M+$eAm-(="
    b"xiQ&vn<J$L%BQm=+$TnxZZ-SZF>;gt)M(SKmL2zq=edV#qqk`20H+642S^ZJ@oa$6)coNYs4$w`@pSJ?2NfuZks+F29yTd+Bw7Xz"
    b"^J79&kbyWVdZnx97CBxa<)bQm-0A&%E#kLAV>>IS>d|2#OYU65;OpgHOo!f{_!PiaC5s*k?Q-}9W&psOo}9=eh(GJ!>B_mW*z6`d"
    b")sg+mWOLX|r|f&1&0(~hgdZ5aqYbuT2QFX8x&kvCjnND$63}0Ih-KWH!4AU6C|A}{S5TqChJ)ru{wJ!+Po2hH!LY&c2~Y6OUCj(1"
    b"STeez%qhoFxJ$mI7)d&#?S$?uu+I;ei(MZ?@`?FP^3Z)cOinA=+nU?@0ko+tY_5oqbgna=C*068YD>hyoezvU0aRfngDc92wDbWp"
    b"ss6_Y%2vSSo^|7_z1h4#g)?a%y_BwQapeYtAnTJG_!bf^Pnx!y9~ig~s^%8gj__kE=J{OeRd9$5C5Be`JT->o8KdJ$lUTZ-wf*kU"
    b"3}fs?Sy`8b6-GTATJEVy&gK1-0A-Rf8p5`NC<`R76?C;ubPTKj5}PF@fmNUj3{<@`)HdO?{l_E@ph#wW&ra?S%A*eLDnB$xm}zSo"
    b"x}b}EssJN+4q|0BHFIOQIV>jx{=o8*nVA_aH{EpJfBh5F!3vG0n{K;DOz{KTkLh<^M?eNWV{dY(feZ!BmaLAaGdlAQkOg=?g!OV4"
    b"$5omuS7iY>P++e^IMdDj6p9Vh8su=_9aEICp9DtxSqLD+k&!t-GUEwIHR%oeMFHF3BPn8b^C(>$pvP^W!V0oiDWAn{GPI3K+flJw"
    b"M5gTfVAH8lMfBm9P}#?=C(Q1OAkjq7k&Tx6{K361ydtV3KI%21A2w!n263(=eX?Zs9Q|EiBn8?^m^KR!Zq5KjqtE!j7uzB`YT>AA"
    b"MmXtZ9fP7kgO@qK2q__2cyCYDh@}-Fgi6M;T5O?d@BqP-4n@r)KRKvGxESR2`$oPGazQ$8sTKZ#`y1^}2il9V0D6r_X-E!Rva~*}"
    b"loV<1C~EF}JyGH30V<U=EF?OY5E;s8&+T+Zp%vAuZp$@x;{c-`h;05Q>!cCzEFIu{+rRqe0PU!p9bnW05c)_sriobHFT+b0Fn8Xb"
    b"T)>EFn_OVj2jpdi4V*$)Isx}x(0%WSDSlOQ48^)~J;OhU00;aIa%{Ybm;y2bah<lyR?8|8s#d<V1^(0Kw?=rwnwATA{~HNQ#1D|q"
    b"A-Py7dySHd1?AW5wAJKcG~IuX`L|^Iotc=W6a#BL2JOIzfUyQrFy62XEJ(h>9095GJlzhLB0>VSg;l6^=LEBPK?x$6Ge+UfuH67!"
    b"tv<V<F;{$cgW3JSTtPxrSuAqbZh+LiJ-Z>W7-u(_?gt5l{DUC8uHA4sSsHpdTwDmR9$f`lXGyL~V8jic-G=^#e>>1(y0W1y@5^dT"
    b"SB_Z_Y)&EXiXf{K3Qd+Xdl{|1+*cU0zin%FO1wI3719nm>r}C1^ZBDe1y693(ElLjmw-jQT9fPgu`TQInaPxlTqgqnjo5{a>3{~c"
    b"GtyC<DqjV-%4&t(c)@ILkmMDn6rMHr?{_c2<+sN+>IH^`C7pXD;^z?`g&P2p*`%jeuWYUTkXZVCq-pa*gUpqCH>U~YrwqqXKnE_G"
    b"y!1qCF}h12-qy`akPIvGxK(XwL&FC<46LZoZoS#fqvUOM6uc}o(ZPH}mg<_#I&yjpgZy|G*tRF3-ammaLVqmT9cow8Bui5iQvhO|"
    b"HCOh~LZWqAxy5yqKb(!!fhb@1j4?55he9B^ChhBS9tvUwF^GFNwiE9T={^%rEv^>YjVsLN3n&ISE9Lsg)8Ogm3X0`nhcs`lU}%E&"
    b"HuriR*-X?I1f^E{-*O1;RkJH+Bvtr*az;Y7#Xn%77>0q3dP5c>ag>fh*RpblCI7yxOlU=`C@FO!aBd+g7i)yFwjk{a_3B#{E!qX}"
    b"I&ag)=l?4=gj4UPqI83Dbk_Met8kuF53=^CC?^VR1$>HkX%uFIIXG6Wii1MS$VT>2E+#`HNR_Z?-^(CXn2D4HzQem=B}g!-kTA$&"
    b"hB~-w3grT$MVE|W#S_T5Fk=9x&T@SIwL8q_543x-QUHM%m_U`gLqJIEXP!EQvvMD^ngr&IdW4@wa~ulDKAe5&5SrP06=ib>?PTKQ"
    b"4U_P^;P40&_2i};b?5oqqMQN#3TM14&g(pC1WHDjuRRC~sutuu6x!jQ^(sQ{0+(*6ZMB)@J_+PL9L80pBj!FgFlVBNL@8<iFTgEP"
    b"U}UV_Dq7(g07`SI0+)#@KHoR8oaq7ZyX};IFigQ>9^8TTBfEnQlMa_00(DdmbPy);2@lovJAt=r15W8z@!6dp%<hOt_@6;ZmnlWq"
    b"{eYy`zAtt^Xj|?9A<|e1-TaW{Iv^uXvJBiyN2oOTvm=l)^Ez`e(tquqaO5f~cplfTKu7o@M(ag-2aQ}%nqoAsC03(f0vr_X0f^b$"
    b"+nfy%K@r9;TV53#A;ty_(V{lW!L#Pc!BxD)KI_R<hImPWM@cRLTIDex4SP9+g`zm#KCR@d)?e$MEHF_X>3i&iRH(B_22g6F+{#Cc"
    b"JS`b*3ORad+sYC=&!Ygug->sJn%#K8s2dnE%&Z!tk$7DB0R_at4-qalcqHV`pNJsT5y%q;Am?4_XXyu+`|98aIfe9;jd{G1)e#9s"
    b"+N4^;Vd;nDFR4g(AbVsjaaW;HFPF6B%aU6%l~`fgi0!=|VuTV74538G%k@=d1CwD83*Z!qPG;DQN-kGDbB<<-Hs7&5v*`w05H%JB"
    b"C?!bhz=<E~N(@xR(l1EI7!_xe?QhHj$>eNEIxaknnlkGoK|>>cf^)bnXzMJb$6=KR-1)(5j*xJR`C8c}hy2~-hem_cJ^6v57TKC|"
    b"$qezF*&X4P8(2{oIoQ{pkW;h{o}gXCgk~FrgUs#<dMr9jn_64>BD8F;(#>Aihjf(j$>@sP6f1DVRw9c^CiiB#DT|eGrNAk-qTmEL"
    b"4etnp@uULO7bXW+_!Hq&>NCcfZU;JXvfw2)$-{vTzMG+1r(B`VN>q0cMWT}o|J)v_bM(_Rrt-c=eoj**2n_L{O+$Sc_`L@O7LyLw"
    b"owE522q2qyg_*hYgxOsomI9vhWL<XU3Gq<}m2RG3-jM1;8VMxK<_akCaFpTbxN`+co=>h&#v^(p@?XbZ=k5#WaJe>NyI(p3cD5_h"
    b"EXBP;j1?rQpdBxJMRpV54vXfWMU3j5qFIE;S1x`iQ0<cPmJV=kkZJ;nae2y-VUEbE`PX*bQPwiId^K?|40QwS01S&&DN09IApS6G"
    b"`-9yB0w6AXI-<Rv#vB=P@hV?AoQ{=9DMYO`0nLn`fNJi{H<SJHfSHf=#sLPE@DW5kxFDt<^|AL|P->k<GoHK<tPLOHY+^6-GgzRM"
    b"Mp<R3AlD&(M+(WQ+R?i_k$TQR8yo6!Dp-yeq%h!tghafyS>m)HZL@(q_dub@4G7|cKouVA=Y@!Vb7jv^uIK#82S=Sm@u|yVR>~U|"
    b"IA+`nPhurnhspvu4rvgNII!k^BM7gbEUY{8&1AoU2)BLW0Hc7GVPOqEpbO|fbpbOOVeEH5c>#it4;Pm2aCcdt<kpoiLsuBw<ctJq"
    b"!?m@y*A)b^aso3%o0sc~ES0ZRk=RxRsCm)@nRysO909>zy4BXZvID~gI?@oyvPTL-;u3DVr1kD2Z_Qn#z%#H;8GJ{=C{rIvCFgi0"
    b"X?y-ixuYcB07I(~`<mNF%j?DqW^x1V={R93ZoGgNj~`)t&t5Q;SdTsNwi^(=A3pTi4{QqSK3!t*z`a8VX1&~t5O;(G!~=#7<%nxq"
    b"lYKXdL~R}*hi$nnd6X?(Phf%wNhxntorq$KN<436g`I3oMYSSyB8e*ZFnB9jcw?_C3n(ml_1L|!ck9SsK=RX$YJ01+AS)(|96D$D"
    b"=lGHGw7gY!p+NuSR(RaHz)U_!p!z;?L6lD)`NRhw$RQqMwVyh{mpBf^J$pgUGwb7r3(R%;cc$zC52DDHEVPIcJuqlNlR?hvTb9yo"
    b"Z87z@E4#bp+5()^z`E*JhP7Z`TM{}dhM*lNCav;;#H)oKoFBq($p9MwEZG`z4>)CIKFV2pWa~LoB1uHvJyZeKL3A#m$^$~!amvnl"
    b"#55}HLyxf6M~mym2WD~t1)&M`eCGoW@i<NHKRH34aKs4jdtqL(&u)P7EtC&eSKEsE@Zd+Kp{eji5OK*`q6<!qO%Bz2^1qE(618ra"
    b"?2}u@^OOeI(sGo$`hbPD%}5`}fF+FZ9S*0Z|D=!;QoFHE1l<JlEDi+UhLUQ>8;YH_*-CaIM|0jYnuZ)qf;bq(f-tfkOXi5Y0$VF="
    b"Od21ptQ!ZI$paEK*<inNff;>(Mtl6u1!nNUXD;ZoU>bJ8cMRJ~W4@!n6^89K(fkDk^6rt<D8YexjO!!IsVY2e4>&IvVysimSK>cX"
    b"twcL;A3E_8VxaTRyf|%L?vfFB&dH6A5ug>1p6EoM<TFi6F@qxI&JD#lRUiSc+7gLFP@g>=6sJPwoCplaeYCo69APF;7+g`N)BAH*"
    b"n9&!w!cJ-hAG^W~zWCG?TjX_=@0s~V`I+fbZD?5)kc;RbGguJcF5k=7$go_HbT9KpRALHr#Rvs&e5_MR0?1pW?+^~PBGs!dlF1-E"
    b"<Na730?yljNJJFY5T%+L)r?WA!gB2OCxommrFqy>s8EM-EYbx9E=9Pu+<5@~)e^gNfSEk-3l1=&2h8^_FoO@whfdg{uALfQ&Z|b_"
    b"1==dQAd=27;8b7{fjPvzSGLbux2v8+wl3Ed3P7PLxVt<u{ixCXjmjED+<c5YbJ;<;jY28$>IhT-9LJ1j^>&j^@w2gz%s|s&UC)-7"
    b"Q{99&CE7Asjv7Bsw4ui5pcT`JcK=b<c;^E%Il=sf7tH8}U+{t%-0-0nwu7q|>*-E7!YjD6<>Urf0S7Y<kVL`S@Mc*80YccQQAA%#"
    b"hcTdl)~do9X+XeRKH)7IEhEWQdR+&-ZxC(_Z37T@L)Za%0B3qouoHpn1d|1fM&ZXE8Y7ZlZ_09jeICGP>yWO&9bRF70Jb;N&fG1o"
    b"8xNSt1;5|{GrGY1f)C8#1oNR6x|kENd^sK&XHklJNCm47E+*PT_I~J0*A)F$Pv6L|#hl~>q%bXc1O7stV``r?a9y<2%R${*9h@ML"
    b"Uv5mL0|=>re_?`+Vza{I{2XyrBtaX<%_HjqLrT3^m9ZoP8`wW(U!(Koi%xyXJyG08tLnxFW^#i01uvM<4Zq<9Gq~YHFX*aDM}<CQ"
    b"xPL2H9K8zBa?GwNqaX+Tdx;_x%5cC+;=2S0$f?LFtGyBC$lUZ(P0P4Z=el;f3&_4{?i2hGP!2~6{fnyYSUIxO6kO0gK^3&Ny-o!1"
    b"opvJghf^K_g`@suNso_W_dAQtWU~3vW-}UXzOmZ;so8ysdJCn%N<|d%tnPpW=^CW41v(ShjNS{S7&ww=S_n5+ONZ_+VtIU|PKg07"
    b"o$DeV<-P{tU+q16C{F0&(xM+>E0Q>)<<=T%RPblnX^(^GW|XmrEvY98l8{SitQcsrGB*KfnS0KVxIbhkx6gv~8yA?#2fyF~Gy1^%"
    b"h7-)-1@oaBwsYyIzJtEx@<yq+My-kwK_Qrc0y$d0Z{~nB&?){Q$l#X?OipeVFLNvsNrcnnNup7~-U_96>FJPzv;>*zMy**2$Rrl<"
    b"^l!bB@u>l7jjG_#y_p9ie^o}k2n;)v5zCmB^M}KpZuLho`kn1&GTwY`y&28_)_OCT|B>~5aDP)Q1k5W}KTQo4NMzKb0_v%>p@^Yw"
    b"$AY%i1n(0R2J&Ic(A)<VLqvLvbi*qp@AR!3{hfv==8n?yk~%a8q#i<HttRI&1xGL*%!)*r<wTPb*!>pnMZfoK<irRy(aHeT6hayT"
    b"PbH6*beErJ#<YA?ZohMZnSAgoE-<4H%=b<(gBQ$)Za8{5+i8^uoe1(QsB3~Jz%u~HU?G2_UZrb`xqN0_ILDW3D;7DEla9jqQ;3DW"
    b"j?UDUzEK&lL{QGgDMN1(lfaC_jWSmrRfi<VW{{0>tm%eq;U>B;;VuYW9ZC)UvjFPOSo3?<n%^?l{IR{;?RFFjm~COW&MSA5M08c@"
    b"`(!CX<mKPSFI0)nDR}r8m!d=}A_i9-@a}wGPICBXWUONBr*qRzq&W5zU%;&$EXY|un;!J|PX1>Pxd6`BF?T*o@3{i$23jMhL4lhk"
    b"b7!sjJ#)>k*=zpT;I6pK^%dYkhwwR81mI;6QdX!wN!(o+PJAQMrUwcxm`d03>VlOnL$+JmX%12zz{F)>t?tg3DAb}}ETMoq;rx^Y"
    b"6w;Ivi6VRy6n=k*H>pvhGYhNSsVIR48>~U60oA+3a$~LeJ#)>k*=zpT;Eh?Yr}e0HAnI-*_$oAb9G%~&+}so*-evNq(+7$Vx}9aO"
    b"PVx}y@(dAzZKb*~9UPwCGlD&(Pb`CCM?1Z$f{EO`Ze&J-S5al^(1(SqH%|^lXN;lO)`ywUaFJh9Rmz95%|5Roc!4YMLvg7;L;hbc"
    b"qZ<d9$pgRO05f^OeC+}=`oMhVgihVC1=4WjdKI8z3OY3vqDOB`8<DZJHv?%^2nBw~NYQd-fqDkTAXhB|pJ^UAlhlTqN6oR1_y%#c"
    b"En7p?>k!wtuAtRy@OCNP?o5hGODOmN%|Py_I#W!b%q#<Uant|>*{8FvSw*v4`7DgSbAXvVV7_;OnSAiI3(V+)&s?w_Sv}(q1&T^)"
    b"j=-ofORSI>iP5=cVF`Luuu^`pstkEqD9~;@1uP7t2IQJ1=Lxg|)Uif7gD&qA$gp(Do<b`_>G!goqF_}=a%fl69-TnCf#Io46WfJO"
    b"6V31;^Tzba)6n8@I>687h7vu5kC4K5#+%9d?~ON;_2x_S&1k>*$N^hcwiC=cq;-L(06LbGj1wxrPzif!0802CUWG26RT}fUq^`r7"
    b"rq?SP<LtQ^wne3s2@rQo3I!+w8S7_O6h5?ZIf<uRK)0Of<4{k#lzBYToYpg4{)5toFfJ%ZQJq#42x%t9xlT&{D3H1{-%R$KuN`0}"
    b"4}9$aGkV}72OKqT9miti-zR8yiz)y^;*~8NGl&4C@ZPYz9%;a(PwLryMadIj%|O-~R9PysRxMPjk~Mnky8r{sLUNl>fXzw~nn!72"
    b"`R|bdRh|rnf0~+NvP2?S2^mADha%C^%mvD1m8%%a@=Qz1O#%cq`1Vm<^3DNf^1v@Rz)T)6U%SAJJ}{p-q0`E2)1*p#3wn>~1zRiN"
    b"V6N0AD^_-1d>1(Yn@U9US+4D6BMwnQIb740*TD2VrRM=&cv<7hTG&a!Yz6U-UehBD*%Zwx$yQ|jLm935&r_rta|?2kt0chw70`TY"
    b"u$F6qGz@q|S{*Rmla=dP;y&u|-q~*^2bixtU?vxQ?Ey2oz<oZ$kPjps>?;)HnVP5456LBy%Fy4WO!WA+<cRf7H4$vdZkY*2mDfzj"
    b"0ZIVS^7QQ-RA`wCzjTSZpnA4Ip(X8oggEsb5};XBTH}Vyn>TAkk)VK~?3xi|A{Hhl<(SR`p9T!!$h?%So&DVWC+q6gd^6c^zIA|^"
    b"Jn*#x%;<rS9MI{Bwz$f}a>-~IvK}0{@I`u`7-L1C^v$?R4rIkKi-D<y<&vuWY_^al<wvs<XkQYf$VC!R``mXb%CNG1tx`&QKNRE8"
    b"S_6<~tq#E%*Cr_dQV-$^0>wjxLxEcoH_&w-g%IQd3m)d2s%iXOl)PP1H|Cqke)F{h%;bS@9biTeeB^-br0NxMkL0B1N{7@&^4tat"
    b"1xBJ$RCF+Ya8kh|jkFxga=EM;2?5k`b?5w?pkt7&frep!^{pyKFij+{D{pF3qoERYYz+oU(P11O-Ad)qsfn!%n=z3qL2$IH9XoUr"
    b"kcesUk)m{~#3!Gvs~h{x<bdz(H<JU*w;nK~3(RLe*y*j5&{j?*z+R0RUI;qS&O@Js!38*o-m09V`j8WyqJuSWT2jezkjoZHzMhKw"
    b"LGm7nCG_dLJBnAmWdzdCB&vBE7;$BOjC|k5$y*L=D{6bbY%Fn;huHhJ*x15}s{d{U-I;5C&tCIu2Ae;&cv~;Mb`E1JQsk&yF)#)B"
    b"Qqh^L23S6{ciH!7Jpe_n#Bs|sPxcdoMNW2BP3NjYQdu5IxAqPM1JCg20A-$6O=iwZv5BV!M56M~mhY^XE+V8SA7#tjx$)Zkgq!44"
    b"?!H|$H|Cn(v)BBZ!RC)G-eRK8I_r@zg3eDaF=c&~CBt}XL_kpfrM(#wK@ms<39Na2(umFQ`olwczS$VrN9-?m9xepL7}XNf{fYF{"
    b"ak<Lh=NL~ejJ{YHpgWKD24*Z^HYWV4gD8-FaZ*QoW6j){YktpO^J@m1Kel)~X%3JZ4Bd>iAV}#EUxZIh{$KHUq=x)1nXHlwcn3v&"
    b"PRr~}t~}aGWHBenH<$`py-x4^-Hl9;$pu+UolE+aP=IODkjlx62?=Pq<AdwDE*y!B;?K|v)Y3y!w($7zvbizW{GPq$*9<m)Y;mWz"
    b"(^^qd-bW9$SqUwwXj+qX1iLjP3h`a=h}#%7p-BoCQ4O?qFzM1lK39?w`3Zx1JN`U01;&#SoOHY-Gp??}RoL3ehZ1NcbTd0$2mvZG"
    b"tx5GpXLw!AI+l3i3A<Y~cjlVkv)BBZ!RC)G-r*xrQT|k*D5qz+g&N^afCUlSmR8F<@@S0u!Od8Zmss{|C0AfLMj}5k@1gC0$$^QY"
    b"FI)$m`jL5j@suZyOmOLsOC}>}hypD26kz3(7io<~RSDa@C@~v7sNj^Co~(3SI?Ou2%Lb`Wi=SmxclMjf0p@EDn8^iSd%%n?_{amD"
    b"{BVnQ5Q(pd7JJyNGPL|jJ8Kg50A_zT+VO=|pPA8W%U-P<bY8_Fpf6IM<JqO$l{Agfz1>}!QF3yKcQ@34CdL8>H8PjGuBsVCn(#mb"
    b"mD-NfPCj0)dpA?tgA<gHSGKaV{?oJQ#&9!P{<Yy|viuvv%^zF7#Xm=R+QRKw3n;n_o+W4%9V!m_>?%v_U6>N72c&DsyNj9+8Yt1i"
    b"B(%*@r&FmhNyOgxHhVDy&1PyTOlGx54kPpfL<Ew7vd+_E9s$zH&qN&H<Dm<Mo<^XGJBLA%5~HY*&VxjEtLV;ZGns9^wcAXFn{O;P"
    b"e{6c^$V{7-44jn``^dV7&(tF+&k-w01M{Bl_AJ^~5UgaR2ZZ*^6~siUj|!#(v`{8Y7I(NKFKsA`?XE=Kka_cJ^P>%o1IUnq4kJiR"
    b"sFTh!qc)A@n&1g{hn|WGeR#Al6P&1{GL4TAw{!g@of^#Xv(<Ft0W-P4eC-1>IpKRBn9&KJ`CvPp+M!WYJOc*_oOUTpbthtbw3o=u"
    b"{F`(qvOeJq%QS}KasY`kH;HFM^yJ~oT-;#~!>?^ym+zvaNpUnXWAMlW3mU9`1Qc*JXa5M3Fo05X&|Cyi+{;jqr2{&gc@+Q(B3^D?"
    b"NS~ffH&&a;Z1b(%W-{D-W4ZZb(>F>0MQtbGEwUjp;xdv!0u2Rp41ocX>VJQ4`B2<IM3DcpT0XMBkO!$%N8n-4n&LX3TSYN+U19+C"
    b"#M-iiY|vf#QD;Mg2*A%|w!{%rg%{Od)zOfsGaQA?R6xmE?bVhxc3wFZV9&EEbueo=->#$^2bjqN=4%(2$p>G%z>Gfl%mrKMy%iaY"
    b";u|CfRS_~!P0UTfB<1g7CDjjAd3lvWsmp;tegI-n*;;_&ab=up6-rIp;6Ib3vNOU(*?FL6lKhhRbj-UDjR^9FJQIY4nVr#@XqLib"
    b"i#o@CB65lc)tCqVl}13fM^d|>zEn4jv5&Avw>~hF6Mn%5W^#i0-V0`QgZa=8dv(BXaziRyB(YPWgD2k~VH*He?5n%J>n4-1agrn2"
    b"6IZbVk*b6BEWidNK|!i+3Pll*BZ#9xz3)bPNa8X05xF6dju|=&4*4hr=g21DXhCXh_G?o;I5~GqA2==EGeQkgp+Kq?^MEncK!~W4"
    b"n*?TD`RR{p1-ITXlRL~W`NK>O`5k|l(IKDuW1GX>gkNGsrx0G&%D}svx{O6gh*$2}RCPiUjcA1upSW3UucssnX;74-T@xNVb#(&A"
    b"Wwh1H|L)}$V$hZ{I2$qU!L}Rk4oDMW{6LWp{qO0KDoM}Sedn1esUg@JL4J{Gmk|b(G9Y)yc>JeSm$wculLvmm0cP@m`PKzy^nv-z"
    b"3ERoVx#dAexkgk@5}SdcLtO$#h7E6AhZ2G^um`?Hj=)t04XzI=7Qo|>D3mx214=j%;3IRW7$2g&k{}}+7uo&>y}@BYRj?4A276Wk"
    b"%@C)Np~yI4sXBqSQ-c(UJe}N2+eA<aX*>wQRq$Y5oyp}xDAKJT%;X63E1ocuD}KQfW^~18p4eh{l|j}Ylhs+7;D$k?aVs*OSN>k_"
    b"qO68^1dCn{V!LWJs4hCiE;N-r0R1p=_;9H^nEe^pNPBE1$0khwK_}de{QFQ8B#WU80$dP^IEbR$<V}<%k}9M3v%i8CB&Sl6WH&N^"
    b"JH_WCx{T78k=y1Y)a1P*%;X94JFYO3FMh!lX7t5puGqkCz>(0^tgz;L<eQ>ZSd|>s)+$KA-}B`pus0U@nikRplb4lD7zV3|4ubXw"
    b"C(cliUBC{(SL|#rk&#2OT@q+OanAcRQG!B!CD%?+rjP(yZ*-~LIyTeX?DvO*JYD{;1Ujl=n)BG=;r(SM%k&z^DSSqobL$B+yTbgA"
    b"FU;hOU+{$)o$;A3HvMCzPSqb`o?Y%@QVK-1nQ?b8OTQJ%Q$vMEUmnO*t6hUokkfUDR!a`7$p`;Cby~9A%Dfsh*Y+;EB;k-3Q<sKi"
    b"FpeTa+}=zmLenB4Mw-;SR7RsB3Peg4x?3$=x2h+iwX^YFtS}~V{sdLBj-Qo8?_FVLU;L6Q%;XF6y)(?{4fCNpb{<s%FFC2AN&u2W"
    b"!v-xeCJg#iH*V&C^?qcM5D|&2k?QJR@IiH#B(RkGU>kx9?$jHEt=5a<YM)kR?in&W2|=J`hYf4cb@2dpDw9XBwKMBD-3lru3i*fY"
    b"n0oodTvRbmoSgFr)Md{~>RiEKb3%SJtMY~$%<P9>af6xsV7_*Q89iY>a|KK5umAY>fBrxJ`PaYv4_I}W)g)7NaXPWMK{GvXCcjR#"
    b"3He((#7NmXm^c@|94Tx7D@^m~%U>Hqi)#pd@V`U;pbv(bzZC$*?fhU8?Ia;gc5bM|=@<?|&H<LIGG6ieP~TE3aC^wrG?aulYb7$^"
    b"7Hc6a9?C2aG&S;K&enqXkard&lo`I!MqR`g%7`Mgws3NT4-)Z$@u@siC2$&GIv|s$-{r+*m<>tnpY8c;WBHEG`UK_J^Q@#Iwdp9^"
    b"2&QJ?UuZRfBNO@0UIMM&;P9yf73%&<J(L=jYTx`y#cvgD7rNZTv9+05qK>(2qz1ExtZoEZWNy8XP$-04FS*k~qE474ZbjqtY$!VF"
    b"fq{DOr^WL4OVLK?i<Q+wDOy8ggm&xVy>Rr~s<abf{!VOQcu)eACyRaKlyDTui^=)hrNGEhNd!`7gB+yosH`C7b2gXA-C39rPAe@a"
    b"<*m4){eAIBNeL|qzl&2qqU(U5V`B2{{KzV4T|guBydq>b=*-FUFZBmPy_=ztK7V9G*}BLpWkbxa^{NOb9<*hCpUCrO=J6M&0>!fE"
    b"v<7=x22BzMIfxoNWqzFO5f!>kixZ(h%qC&V`EgN0hlb|Fye}oRf$EJNy>O;H4iOY)X3wh?aDr@~vR<s>EeJ`@f6w-k$Qz1Xs^N>n"
    b"pi&qJ^4xZIDJLn%R!chp>AoW~fiM)M)A8(~k&dVr3?zWt`HHeSeF8UmMJG%v#NHRiF+2*odEv7S5kYq$x%nuA)Yw_DFmijJR;NUX"
    b"%p}Nhcd`BD4SKO*vFg!epgje@`styPekZ^@vb@h5n2{bx)k<1D)x%>8`3-x2zP*q$l8o8vi#nflnR~!9QFPiFF7vxk3&aassVvEz"
    b"u)2)F!@%y(MEK&lvO2{7#22fp&yhDt+!RMvt^QcAhdPn`*~O9hQ0Ohw=^{5wl@Os-I*X@Y4NT)Q<<$J@WcQ3D%kMXPz7u3gYswMj"
    b"Zg8uBNQdWTyR_A1&7i&feRj|1`d|P0umAV)fByQ%KmYmHzx-wYR;X7n?jyhOzy9%G|5N{?5;V#|TI4_e+duxf|5twGziAXF|8Dh="
    b"s?<H~-#B)dJgoXB?-Xd(HuL7c1#k_KQPMx@=rSSS{<A;7JN_+yqW$V&egBJ?^1tujgjrlLu-nft8q(zD=l<;D&-(1Z=y#TH%_scl"
    b"fBoY>#IV0v`mg`{zyA6c*<122|Nd|P*kaX<_FoQh4+xUEgUFx>Z5NbK(v6;k5+TVKV`6DZBYmnzQ#K&3uRqf&X6A62QYkc9fGxLt"
    b"ly;5FuYN;(E0Hb(<7Gu$^#83dywm8%?by}}#i9Ly$V3Rl39?X~FA~zyJd-!}9?uZ7&nh9Z>LFJhYy^=RH`XOT)uHhVl4B?Xbh>7e"
    b"D618xG>$cd5><}ZJp#;MXLpg7l-AX^fG>cPkzh|gYUCF4(0(Hng(kCW6S3yqn}21pdA9j$lg*FK=3AqmY&M@7-9;Go5SkXbQ{=q$"
    b"+~J`xJH|vuV{9P2><#>|bWr;(DX&>xGcxEQFuL+U#(hHm;zo!=v$)#z5+>sY%xXeAkOmC~F}P+Oa|RT*@S=QJD0T<T0El+M>ReMA"
    b"de??-9x|(px>M6nXD2pjeb3Uz@N&Ge*lZ@FKB_`m7dBI%1z>n*vjH<97Xjqd*z6WI+a!tI&VX=jvzm;gynkF+40zd{73+`Tiyl%W"
    b"Qhdk!Swa#7{D_zPO^%wT3b5{O2IF}anbp^3h|~V1piW~TrDg>}O%S-G5jSm-u0$f&xFmg&D#i9_W#mnSAxw_OP3Ur81o7F8SqYqX"
    b"*a@<w+3B8?S1{rd8Vow@n|g6_OWM)algKZOHM_NN-T~8D8>>qp-x$m35#&>f{LQtoMLd`9jNNUW#}5x%X^mfsy>#d)2rtRSkV0$J"
    b"en3hGa^7mUF#l~fgkaG_7B?<oIYBawN<Bt4i{uV7j2suz`=FC{NRyy6-U8zod2B)_rcVfWw4xX%a`4TGs8V>>ohUgmf_4hpn+l2!"
    b")uy&FnK0(I+I)nc!L5<;FRV7Z+42fu*SfSjGh5m@d#>#^YPf_IHa;%xwh*N49iJC=?`F&Em%IMLYR;S-uU1gqvZv-@NC#mgv2<%X"
    b"YZ55XatS15>8$T8pTyl(E*MH8a`xPQEvCoDZ8N)3iMIm{^iD(Op$i4$22<c*T;c|Av?lnKboL@0;1Kq(!ceP`r72mszQc*(g4~hP"
    b"gbqPW-+o^`mZsop^}ICN>{i1YUKJF7VYXFo-<fUHZds7X&|jGy<&0~$X75%r2l2QxI`BR&;ebbp-Ba_S`z3osVjiXil?u01?0!Q("
    b"c3(fTM_Y_F)K$cvtRj_K%f7+r=1#kiwpn&R><`v)PdlJ%Zfu#LKbhogQC;RRaRR6t>4CNmGB<!#5Uv52lE(N!Zf6Gxvx-c~wq1sc"
    b"fvUx7@w~LyY$lTtwV)i-OPh&+tiQF{sL@pMWiMXXY*mNu&gR|Z2(s_WVp@y!ifrYGbg~>T9A6aof)ae{JWhjfj0#10JJLZ|O#&74"
    b"^Hyu8f)?_P_w-Q3u5wB@z#F0Qux}~}<Z6Owk7HNju;-5j4=FJdN&^zD1Roa8M7tz+IyP}&q5dZ!$|H{LF3=~*dOaqXYe;blZuWDW"
    b"F{@Ru{MvA{SuPHaQ0-is4mC@y?bdXI?exoJMO>Q>SCDOYrf-&$WXH#);f?q+U0q<?P*+Y&zC!2NK=pBlAp^t_+8~Q^Z_-SAelruj"
    b"uX0v|Msopm9hDe0oa2C?Zz<IMO*IMz6c0U}{xpCf<wNND0NtIbQq_r!rTs*ZjJD7X15w$BrH-y|LHiAy??Xe(RTwGnHm(-WOM^|f"
    b"SS&(F?ZROA1@=MoYlF>Zv3x;*wwESD;Z*NT?iS1YmG^LAGAI_iUN-IL04faVTa=SCtGXcWgQlbNAP21rZy!L+RaX_JU5%X-wB6)f"
    b"mS8_W;4GUR=^3WArBB*cbSE3xfh?70`(lHbD&t|D(mi{TGp=>#({TZ_RPDA>#`^&LW`tgVw00RYJ7oqxFPzubn%!J02?-JKg}o9r"
    b"`yF(0X|GX(iE-QG(%$O2TEYu^cXN><dR$m5-^Tgtn&7@<GSeJ#nRr>oo-9!EE+-cy;z8tE`K{%`K^!OttQ;uOR749Dw9KZBo9*mE"
    b"2q=`VdcWlntO8MhkhJ6vegG!ZhIeSk%N^Inoexe&^scC%(Q4{mk8mo(v!w~pR2AeYw842Lz?mjrLZt1rrng!-FAX=F<+U=y_1FwA"
    b"XT!G%tv$<B!xeFIGTcyQYEe~L%nQ>=vs-#LT|7}vrf-(hGRP{1y)>OdU$X6SB?5JvJ(cpJ#Er6Fs|tCzjpLl4i}3XQGEanAM%-qX"
    b"+R9M;LotP95a}d4YIbRqOaKbNJ=!mFCqQ2z@ur)oX_R(YY=;oI(&p?%n`e*8u9U^L1IA3$JGqL#0CBr1oUkguEWsq-;}lG84rQ`w"
    b"H9PatZnGI4#mn+KF74h%;_HvyNe35ZyA6g*^c)nzh)`ZzTQ0d!m%HCB&&qZ@S-u%ws<?%hvb0=wkxTZnV0hGj=xxfGm#TzNjahq?"
    b"w#7HdAxP%_w)!D)Xrs6lR(rEijslznEgFsEQwfd6NZ>-<C*Y_QdmB{GIE;lXByAXM1(u(YV44ngwk3_1yq8oYdrgu&OLAKtd5A+y"
    b"fJ=>L+K$9_ZQ)6joXYAvdTq1Wj1CNG>4f8z)e<h3d~3B)v!il@Ut5iKN4~LoHyQxW<I-kIn(dOL{y2yvUXvqB0iUw1C03VMQm*0*"
    b"q9(F$-#&-{+v&L$mPlY(8IlW>8k66r?@xgNgzJc|cZv5LBKi;P0za}xf(VfuU1Cb2>C_gklz@UQu)9){W$;c+szx`$XA3M(a>nGW"
    b"%s+X#fFwFwAv0gwY<8pdLW_@Uo4Ew`!u7SyMvZpLA7(DC<~HeN>1(TZqY>lX$bObq7qG@xdHhxZO0XSNmGKR*8RZIhKJ?*We^veG"
    b"Ug@CED-iO_fxXs`auRl_kaE_rvP?LBZPSny*tVDI#JA%8rdm!Tp9bZL21tv4Uu;7d;V6mr8gK?*U3Gk9%xb(7+XFMdF)ue^^@~Y#"
    b"ok)0Pt2vBCLjG}OD@N?A^2%1T8%t$O|8QX~U-h-M-B^NTb7gIasa#!Hbpv{BV9-(^Ymhg9SS(s~5oHW`7yq8$62_2lPJS2qh9%Ph"
    b"RA_Qfi;uJHqj(~WrLaL6M^4*4>V-*&V-UOJh=NAU*eWU)k^>ssXD0%QEH(d3?K)as^6)xJiAD(!fL%HiY~|)CVd+T3Dpy0DFReD+"
    b"><r%%nf8_41qsV~XSdl6ca#CI?N;K;8@qS2gNJJT%4&&+(sf^5>BJyb6xT_#WBr!Y5dLTWU0$URf7c<wTP;jk#7u&&M^*qxaVP_P"
    b"el!NIXBS48e!(#0zBRbmqXvg#NmMc&N-Pq8AXqGBmXizR1m&&vVxcckiz<z~kK=KZ@S+ERD0jitk*#U;N)hvw&88b2s5>$IbYZoH"
    b"T=3RvvzeW=rG9O7p@4m3^=@<ul22aQ%-!iOl?dVv$jG+IK`nWymmG~jlne|5bf`QbB{@;=AsJma49ciRxV>CI^w20!VLiam^Xct_"
    b"R>|}JssaVz47TnuVh0>&Bl5M9!%)FEyAixU5R;=ENErYL95W^r@UX)%Ah|&kzfEJ*$N8P@s?GJ<VACy@J4iPDwZT-P{cD5GZgJH`"
    b"er<B>j6N?+?iM=+QZG&RIfSc9VQ+HDwJP~+QLHXK7s)ycR0lfyBDTG$H%H1}iOJlWo=0xt3~5%Ps$*nP+G!6aiecbF+wMnY7tR{G"
    b"=AjtJOR%x2eg_16Cog7-SxocyK7`lF5>#f~ID#*q1AQc|s)rokX}xfqTei4fTWm&?zp~gon{2+b`PpRina!R3GWPVmI2u|-GUJT0"
    b"tHj4_28(VUDlzZFGZ=o4h!HFiE({k^EQN%u!W%n%X^tbgcjbF@0b`P0Amqq=wjqV|Tn3=VwlVAZqtul(ShR=2!S~j{MzuzBe^@<w"
    b"ww9zyHzCE(md|UO&1kgw&T8{)_IFl48~vHh2Z#`Afy|t-MB^o(rCO_wCdo!9iXFaZ{N9LDVW5&#xaa|GGlAkk2^lO`jA6R3%^r-<"
    b"=hH;&x-o^8Ve*eUL>i3J71>h0xksD1WbmGBb?OcK$I#JE6mB#z8MQ(griK7U?0uXxPw&>uYlF>b@izvWXN%2uCO=zjJ~Me^&FQ6O"
    b"S#v<Z$R2}or&I~WEYM9QDs#1kck^+HjJ(8wP1fL&aTg*L+Jjj6kUVvY-4jwO4rw~OXB7rPX$IGW>Vgaw0&a}O>WS-0@aN43<rUrC"
    b"ee;2xko?5cJszw6^l=De2uzco8s6QNaI!7oU@vVp-Dn8_lENe|td`f@wIg3xZFaK}!+Bg=?cuL@ZFM&q;^#}7nKiiVO!&Th0ADEM"
    b"j;zH(j_%PmkY!|TW<2%n<)gHSDYwv;T$ZJ2*GaCzNUfCC&%6`qT}zl;+_8Zu^m3lZM;i%h6`l_dmfYrwWZ7$|M?#A;8|d)VB^wRJ"
    b"TL*UwA3O#Vi9wMBeN1?SNp`P0ROw4s{m~oC&2GBiR@t@XOk?k1%w~B*PkXl9sOel43Nm|PdjMM<e{A;%ot|vpOt++Gyq2}?j5wBy"
    b"ZmIvNE_-^Cuy7WJW1$;k)J{U7B0*u^rncWjGt18<Wbpj@BCDVUB3#qr23hE>%o~&9Hkc#VH<O3XObi7$T0<D;C{+E95KaD$2H_r}"
    b"|9G@A;SQX$=Uzz6z%Z<OAOn(uK>~<jUDn3?dVA&)m&w<S;bylSZU<#@zcQT=yKCz1rmLdmY`Rg~3t>=xT$_%FPsmTEBNs56zF98e"
    b"yXBo+7!F^Ozp5H4#wV~xR3jlngkc+;Qi;tVr$MHJ`>v1$p;W;5v>d3A)oGOwC8MI3e5hgeq=F_QW%b=#+B%hk1SI7EVv5MtCID`p"
    b"%W`+JIj(RVsRUKEPeL??BbD4Jj4&T+q74T~P@243RY71?J9k1^Kd)^zyV2mqC62kW8Mc`YN8N1(d_3E1)aVFZVbR<2(rRxzA!?(7"
    b"C=tqR^=>pXcf5<G)v}@63ygf$K`!6|nVt%zQxFJpp#b7z6jBnfyD6>>otnj3iVsT_8SVJddd)!&T{^dCCtAronySfmY>Uo}fbwEH"
    b"jtH@&n1+H@kx`|gcEle~egr~ae2-+1k17;M9<dCiT9dIJmVV{rLpE#CXjdHTlH2CB?PfDxvJ%Ke0C9j}I9rc^bNQL1fwP96tY_;{"
    b"v6etpvZzX0Q4bvVY(0alotagvSIw?6Td&3ki;lwM!gi*p=EKPjir!mn<TJ26RhVKpKC@ZmYh)!uwf>#RdgIpBmUD__$wkGTMAblt"
    b"<nT^&b5<*Ni7b3%VR~e30c+`<JjxOg?|{b&$ar-92bR>6BPAsv(A-;55d6ve)GErbwKIbf0kTFX(Pv#ZowJKetl?{u&2BS%pR&|1"
    b"O-4O_SO3~fhIJ-PCY#OXB7aAr{Mu+{f%ko?MrRl(N27O}GtA`X!e|OO?E-D+fAG#h)?Q?lKnBMAC~Woeis^Tw78pLjJG-RqCJD^r"
    b"dMs8B5AbO^Hv%u>ydMjMKLEk^i8O<5qAcgOPo@k%OrXZu;3$ji+r+u&tw>ItQy-UfBv7!%(&8G+y9`e0jGO%DFmqe?JVoBkDmS~a"
    b"+H|w!WyxJ}X*F`Edu`{1)n+r>A}OdvuuHpXDuf%mceCZz<8HsOyOeU3pLHD+#znYAVuglTmFpl{sS3)6K>uAC6wlxzVYy$DEy{6E"
    b"K55BM>7OEbHv3Y-N4R;)9vI5Gk354mvP>Hp^)o^tlDH}mLB4FSzz)YbNIvaWAC&%@duH^ahTE)Y(>iRjB0ko#EbQk=(&$)4uPry5"
    b">Ec&7B>DU++x?Gh(`Gvi{^4Z1!FX`!3@E>{T|)RnYyjIcK*P!Q&2&kmVt8Cxj%;DNXleKZ{j4o`uy68>EQ;KcW}}cOIRZnmk`=u>"
    b"xFbQ8UW;;?)FnS#1Qv$WhDuh5Yv=3)^tCLH+A&nLA0ZIqJTa=FF<j@Q3<!flGm6k^k3xR@3Hb#YvZ3dO6fU9#*f(OL41AgnAx_>L"
    b"O~_^84KB##_{D3}&2D>wy4r0?*V1@Tg=o)#HshVQ8y~=Eyiw~V<iS<1jMoOklkr|-_0jm<c1wTk(sXfRc`>xC@wJ5SnaLw4Rwy?{"
    b"O5{Ksz2ZpkX%ci9X<Zx0OIb$P%mM&sa3EFUp@;Y6NK%-_{8{ecD+%j7d1KSiv5eF1QJa>?f4HM0@a#qp&AFTw{X|454F-a_-YC9i"
    b"dI9-aMNnMS8>?Lb5O1tDyV)6XcgEGO>?RAY;ofeu8IEL0eq7s~T*pgZ+P#~t7sRF2r^?pP;`!m(kgviNT&fV)ptk_$ZBwRSDo7!`"
    b"%d;V2W1!Fk3C(f|iI<@{rOeEpIi|gzoJpNcV$`nk!Obrxw?xpgJ!%`02Z)*2K{X>V)AmsbbF`CjCa+E6uzjC;m>9@M=s4z~LuqJ+"
    b"%ca5;qqr~Ui&Dv1+IAb|d1<-XO-HA#>4&W?Pbz3xo-KznFwd47Oo!qvZcw~y+ZiaXPqs%gz1jBNbjOWsE^P<8ad8s)9UTO-4m=j}"
    b"pehFt2}9mSW<mJpHzvV0Qtlj~l>|J!Bu=0S!Hjg&W(7`~%eNf(m7(6+or#8w#3bTk**QaNQMN8~RC5332k~Q1ke}iMxy-Z`xc?nQ"
    b"T8y{tEZF1z)_NNAloHZ1ma>cxoLx?&-dJvS(;);UF1xf`F&ypLa`0?!w%lO4ZSqjc&@XJ4yS$$;YC8tjlkJ=7upwpz+%IjX?(VNJ"
    b"is1(=BwhmX!ok{Th{%@%&#E^$u-Wh~SO^{XOb>e|rs-YNsB-r-=8*TO>9jMU4W{;xI+z(&E1eI74%iR$&$3RSkCrQiFf!L8nK>L<"
    b"RNS!~+N5FAZt*(tlE*;1MHQuDUN4rGmP;x5y26{?m~D2u5kseBb73|OE!*<5*+s&7H=AuXyP2Bg&bu}o<&u3oXEQu1t?g*|X1A?6"
    b"eRyFwaI$m_I@?)*<jg{2H9_K16P2ulm`W&FHDXhHb2c?VoFH48PVQ<EF?r!F*^=`2gn77N8#MB0!npE7e2^oWd6f~d0jbZFYhr>Q"
    b"_0Nv&bk#rkGG^$RI^{1~>P@G<K&cN~T-*rlwVXI$FV^7t+}i3^yRq8rW~Ydj*5k_R0L^)Cdu>)j!xkp1&1QBi45Bg!c4;@nJo}ng"
    b"yOp(LvU@i>Ku=_@?3P&TieRDaaOs3d7_EDCHn<WwCggmE>Dw}o^d?*y9iW_|^200_P^*wSW}SI6THc&o85zW)i0b<Sk~<X`ES(Ua"
    b"1~dZ%vM_xkboC(S=qlLZ$&(c2UFc%yQDeNu#EdCp^P@r<>r`b+KBBGx(=CMMz~O7V&2G44KXg_v?T)C%`N8h0c(~DSvl*V)8p_#l"
    b"X*tuKd(yU9F5588mT!hD@i6aXZFvDUdj(+ZLt=DNfTKWDAN-#ASIF$DCp3C{NK6*A=gf3=DOaT`V{&CyVtUMJr%pgbJV=&rh(~8z"
    b"UIC+Jau9_PcI@O!Hsw{8G=fyDPh{AqV;z-jiAH1UIQ|6u2N4l7k_s3Q?6lpz(>bm739RVGaC2BLCqjOFYq;r_Gc!&d;Y-t>EjOQ;"
    b"zC}jm$krO7Cq(vuHu)2!ih@dA(>vphWK9=Rt)OZXqMECPq)NcxGZL3@3-;trz)Y;-m=9EioF<Gnq-oyAt8|K7P;!zV?M;77>EcMJ"
    b"lDH{0`?&_F9u>tb4ofHkh+wWl(!pgb>3Rjdw%8mdON!<mUs-Ir$q*9jn8_D5KbvemviVSg@3g{|Lrh;q-Ef#N^CyUgEU4<Yk!fg>"
    b"!5~gcdc{>{k*Q;AF?9^}+U!Y6@lER>{f<|FoQ{z*w>!Z3wWtrI2Z(8JK|XOaAtIV!stkE=4rC~^U`b$tdK>|juus>tDiW^~-Kzz3"
    b"W3~A)J1HRXJG;$cxLj9{FYSId`y;Enes^!8LH8;P1>y$^6L34r4bRjuAQP|b{O``qdlmF4NRuoVk(|F0zht0TG?(&JebA_uOwk{+"
    b"I}WKI<=m7^Y?yzNMW3m{N|X{Fx$dkb?P)s(uVNK(-+T06^VShEW5Oy~Goh8_AKUcrN9foaqs@=i@`%TmMw@Q6Z>rk#mD$f$o6pQX"
    b"7!&EB$r6!-%q!zdP)tPRTmojPOy2LLW8xs~xBHk^i3!s!DE^X=$SabFVQwIC6aqZU{U`@Rkv(iIIBFCDObHwa0xOKmr=97~<R3&$"
    b"k()st6+0MJ!c*}&5<-uW(-&G^&s00OFZcyMT05_;Ha})lqBq~#ZMxxAhdsWr``PTztlo6~+))=QnQ8x=AaAD$%lryWV%Wn1T7qv6"
    b"ktwSq$~i5sW*Y!;^NpL;Mwi_Dw#~IRC|{5cD6s<?DaRMiKO8n*V>v5RA&Md>y`P}QOaTKqa{CQ035s0JRfTPx9f?%{CXoXN$oNPk"
    b"K3Ybv4L76ZUmI=)%gvXjKU;1-G`$1$dpJ}RUp0Wt;zG*=)W8#HeaKE}?(J|0QEwEUOIa?ZK+1}6Ze%Jr!XGuGYZ%ORv};oDC^`~Z"
    b"uZ<9$Cm5jHMbQ;VfT-wgn`f<{NrL||?=2&T&M=&>R2idnV}1|OfD)}UM(>wgDA%j$we4m!{(IZaV7&R-`e)<Kht_Y0(+}F3x)gX8"
    b"6bu{-m8p_c6iANNfqOqVN{p(|3bSQ-!$Cd53_DYu+Ca_i<W>lrRFLd|qmyw&AM2)vHV~553h|PS<hQZKN#jg>3af<${L*naAiM&{"
    b"{Wcjrt|$a}<V=n<IqhfX(~aq7wEcV2&0xFv*7#@J&4<SKSrE4`DB3nwk#Uk#WV!gD0Zh!9@QuUY9Uzt4r4$mH;0>~+)l!l@={*z#"
    b"kdN}&bHvG<gi~gv1ES-&&okH<@!lkDYh~@zj#r+>beiHT{52s*JI4K)m9peDacHg^B<f@{BbTSsfgeRnH)fmBZu7O_X0ZG#!=LT`"
    b"%<R4FST{{M2SPP+4l4Q<v1JyK3a|m3eX~@Qknr;=C9+&VI-PA3G{%Y(nK_n|N3NIeeXtF9<k(=OEUMN!EFc#YzhaR{G@Rlyw$jQw"
    b"m2Hss42r#Iy{4lNKlbz`ib0|vDU+U`xqt2!&}*~JXt(*=a5Gr`mEq5Je`a<cAlhOiWV>j6!<7?&&_TRLN05SJflcepxesxri;+lc"
    b"eVrlQ+AISy;u6n5#N3VaFv&n*-r3z`@3Liss!Gdl8AiQ;9(d^RYg7gF;!b4Uo>@B7BfF+F-516-=_-sgd2-LdMy<^HjOhB$*3oO*"
    b"&1k&&1?$aV{+HH28~>s0TYU6`z|K%!K}Dd<nGTLkBxx0PO7#5}09%==YykdZ8UI}_rz$}gkUFT&sQQ%oXooZmKy23s;9#%N=~Vat"
    b"2aq5H7mh*V2%alLZrlrW3W4ZAiA^{d8kc<u%ATais^ph#;zslu;i6wbY~oKbLIi&(m;X{t`?dAv$^5EF=oWJQbNkKV0JM4}*sASI"
    b"`+v-L+gg0z`p$lzHqk;$;2v}YCor!<D?~mvQ<P}!@A)0Lk&cd_jF;L9yCrK@Y^pG-d7Xxj)68jt@ewL9&f}dN50)-i)QJ*C7(7}s"
    b"4cMBkTaEYtx<w`BJG>c~C(C6AU$}<)sUnUgk#^%^vWx~NWfJD}$Y*!L(4F#1x8=rq^JKn4bjALeUFIYE&EWt>g}^$8@9h6EKXY@O"
    b"$sVq)-_EC>;&!Ihi{2P$5oj4zYd$gb4xMKy?@x$igg=nJi+*`R0ek^2!{pMVom4_Vl{(IFc`<tq3kfmDEY&D^SHqeD*rMxRH=FF$"
    b"-d<30!2`;bA!C)pV+T~YT(#0s^JC;{Fo?OvLZgh^Go9JOHq3F(VNI>~%5?K%dr}gRbW$Jt$awQ(J!DssaoMko|FJ#Ei>dB?)4QyT"
    b"7AmW31_srbQeem>g4+u@a-I5eSESS>REmzeftXq?p$64!fNfSRuI^wkdm59l+n_}!mD0`)<buG2k}pGL4T87=9{|G(IJK+XJ56?6"
    b"*MXB`o)WU}GlrCZ<g)<BA@MuKO%i-EZXSr_qdoNuh$=($OUASt`%QNM;6@(iP7@^`dcYhmpb0A;$h%(FAA8_%fSgJy5&XXWx|q@r"
    b"VKr?N3k!{9Q8F3SVuJf4;3Zz$+h>#bL)HD_h0;{hVWz^ER$)%Y%|EBaa^S{e-kSmldsSt{%#R42_Rz?4$oqPI96V&l??7}{4yQt)"
    b"Aoq4xJ7b(4ydW``9eG#*nHJPUfwa0)xdyjF*-_$(9OA}$)6Iu0u{_lJytLlsj!b)Hz1hvzA>OUb(CoGSl-2L-@8)~B5wPDb?T_^e"
    b"XX}30t5wm>1xV9_<S8ic$XWtg?tl}zx9PD8Py&#`IjqLIP?ttOvH{$pnKbJ|B-P@j1K6bxqganJ7PR<A^5|i%HK4HDbo4^oku~kB"
    b"z`?j_>Jdjkei6&Tt*(O&@`?39KtJ|Wn%FFlVK^XXm(EeCtancD)qL%Z`DVADb(K|C^~wQ}uEZM-FuMm(GB2vduvY+<4yf><ymmmh"
    b"pK2-^=y7R&4p(_z>UD5%GM;}R?VbQ=a{gsx<*kAo<J%NA>@&wcbYT^oGR~=b;FYNy0~YHvwk)A7sGZ!w6;S9>%=J0|YlqS?T5~{;"
    b"<t0ESQ9B2$E9FVD0IW1H`@M)P{%VX)&|2{0EI{RqfD;eFFxyu9lzN<B&H~)nZg%5?3O7HlZ7)38-P&$;<BJVhn|80PM+EfF`rUZ4"
    b"JYLO}^@xsNj&AQL?vS_kA!$Q{0xrvLlBEyVj&jSte@ejuLF3adN0?c&K<Z`Bs7xhdIww9vtC>ib$)krzLSDCWe;8g?fWin!S0+L!"
    b"M=8$z5UJu)r8HpbYp2b`N_n}bVM*wc33d=rF*>AmcBwq7)b)aTZM*5l%aKx)ZU4%8a2oq=dTG7c%?Ao+A6TERtVce|zqWoi-dSM3"
    b"SGEI{OP6hxO>hyJ2!cY;TJn#?i5%dC1luBa>bruAIuRwYd<kv2mOL!b36&1{N<R2}W@Uw<H!HM!CtLw3%vrgq6%KikTn(@@C<sy3"
    b"Qt9mq_cQ5^HzC5&S(QCAl-J3QfAG%{2!{xYja$_K#ly2d#U(M6)e!fM?WP+KU8{cnrS*mA=-zs>oA0^JAEk8W-j($bk-WCP8_yAU"
    b"ZF{Qaaynq6MIu^?N|6d<hHY|Qqqm0ivYe(8%e`41ujpn&S6SEhocy&i-sPkWR<WhIUXUF+a}v6B-IwB&^p(K$!N~3)UqMwvB{?J("
    b"tHB-9gU|aiG%)?XlQ0%lol|B7H%*wJ-U+EZV?igy@y(ePxujLxbYr>crn?H&+Y8GhV`8_Ko89z%ApE86zIEuyrS0AH2xs@T?ImCF"
    b"N~E9SI6r1VQY4++)Vy9!Yi7(XeDm%71g~<Sq4w;`ivKRc`cLsAd4^5sEwouy#Uo-YXLHz(rqY-MvvfD9#SJMJ<2-Z|0;99ET)T|X"
    b"(-a{z6`8_GuN}+BF($|JXLzNC(u9fO;mZtw+<mHJK&$oi+H|wqUKsg@=jO`vL>B08O*gyk!7*lMUK*eKu+a<SyX`qE-OZKpEng9~"
    b"`GYhYRY_;TXo=q~kz!Q(PWb@2L_pBJOE3X+A~=QcrR8!0J8mm87s{4JD`4`e#B3H`)U;b$Ws6zK$*2IromZyQ4)yHhAnYgyLyou4"
    b")Gv%SQ9vw56%bDHpd`A%kL^1O(<$l;J<FHxr@fM`tQOR3<IQe8Lj%n{u8ofj?4>8;1ETUL<IQe8%{buxFU=3YgrCf>Rb`S!^SkxQ"
    b"YFY2Xd`Z;W)fv?b<Q&0F3Iqwk)dr@u9IRw=MAe`Tm$!!D=oD})9wo+UL5V+6WtTn03W%tT%`QcxjgG^i^(iR<)B#Bq4{Mtw4B&~B"
    b"6Fv}&RNpD@<xGEKq+-}nEILLN#U~6m%Inl&s$r(mYE!py8`pHAjoo5VNEg$R%>SkJW;b6VtHdDWwf#27o}+E{7ogl{`_1Nngqn~<"
    b"qA%>1V5J_KU)V3#uH2uK{k!>aVm`1wudMeu)^ypv+fFDsJTrXoD*w&)kYL>A4MQUz^7psUDQqBkR9#!js75e(dJw8?k;~BFP2Qxp"
    b"j$VAPA2Xd#%{~#`IzIw~kn2H!vU!P&Qasqrp815JZDM$1e-a|;su%=R&yVQXLM$qm8AGoKp)Pi3R+gJpN_S(s*^HNS8HSvP+8&p-"
    b"Czv$uZ8w|o6!bj>msi$HQkd_o-;K{r*#s`FPtIN}rTkMMhhG9oV`@~Ckr{l4R8c#FFmAjLzHEwy$S7ScGdu2b*gl$;aOI{wCCV9a"
    b"deI?=y@g<l#IU>$l0gU{o<C3pnHoJx0;t}@Z0%`x!qF(Xj@u`(O_uG)|947tHWK1+5rAt8?J9tZZR_<fmegz8O*b9}C_etucFc&+"
    b"wmVh&m~A(^@g#N{L0wxfmrQxKUKVLNS>KJPcVjNCFDRd1665Ru@rXW_lD>d}iU`kEr9~(JEPTvw1H>DYAhGID>1si7VlvmGe1Xh#"
    b"#*<381WSY<J+Wu}llzZikU~6$xoODrRaG^x>6#|tz4!X$RQ45e3Vq!~<mQwrc*Hmu+4ULJtPQGBFpG?-Q%R-rQY8Jxdb67^frTP$"
    b"uI-mYr>nWWw%=?H0N5{A{%iYvzg@5G-_3{q`*CeO7um%r)l1{dFH;hw%m$Z<M9mI;Zz6gCQSCjdE(iN>kYCKzu0Z$VYpXpjkPk|u"
    b"9P2DYrX)|1tagtD<Z5tmx4<XJx&B=CVIO1&t=z_9W_P%m&cqW`9xkQo1Cvncp|^YoeTD?K6S)aQ&fF6gO63+8`_$2lS}v(O517pb"
    b"3dMIysyr*X?jCS0cN*l~0}y$qlLyS^0<K9#wUpF{3)VgW*At$6;NTXYeb8Nys}d}?1q@8Sz0w6-U{`h^R7M#97z{CERGK65Cj_ok"
    b"b^ARal>R)uA@~`W%L=850_SVq1T=h@ok}e;H>}-}^038tx!ahpNByUcaclweikh2Tf;Jtb5VFzg;ZOOIqAonTDiSbm1P?xq<V$iO"
    b"RR8}n_by8gBu94kyYw2tj{Ajsy@0kfEhL-X(PqYMxRJ^9?()ww1BHl;LLvbyq~Xt>-BktT@r;XK&%tkH0Ie)S9bYAQac#--egfa@"
    b"_z_BjQ5-!zw}4OKJnk)&JN&{WcYtp;{7Jb=l#%&9PIWW@`jQU@Kryl&46x&m4e!jYm~$`y$@Aa2mNiLEC#WS+mNWOY+;&#Zeh=L$"
    b"L+>`a7nRnv5hiD<?MvPU>aC6D*vwoIvfio9M-`l=_>{e@fjKxDY8LQF-9P?z&1e&{Ki!RrcGsGM8uZ?(=!l3DDbU_R7a2dJp5A7@"
    b"ToUe%5oewHSad=`L{|M;ed{@Rv!f4$rmT;UYFdDYF|{W92wrYTIrt{<W<xIvE|rZXzI%%c_~a}e;Wsc$@H={OqIoy5<rRD~iSbuP"
    b"uicqSG<w2vDq$ZITw)s4Uq$7ikjQ!2nF2km7m)#tg;f!`XeCH^wrx5a=EkUuWG+VN6Oeoyd|BE#r&+v#JeQ^KvA8l-m42`zKX>b#"
    b"c$gJ+vD*B7RmsN%f|6S;BZ(*zY*f60GL5*h>e!Tz>e3doDA#lRW;1}V9M38`Yr`bpwOK&L{Ce28Ss>E&bg+QgOc0t1zlg79?Gp>Y"
    b"isT<G&=@8kEzk{MBT8R$BhHQ=PLp4HHuF7g4i^JrEs&sa@{+=cDq>Bu1)O8A>u00%op1<kTV`hHSj;+4gB(DBFmwDlVUfIj3b4I1"
    b"jFg!dw<`FJ>*&!4;?h#K=3`Ylac?IhWHEPdf@}yfhdq_hc(@d04NiMsqU4$i1vkiwqFtO+;<owb({fEchi-Q4cvRf|6j9s?JVEE~"
    b"6zt%sM!N%e6=l){BJDnaPrrc=D8xU2=btC=9Xl1{Fsrz9=%xI6>vei>`98VwWU<R~M>f`GRDDn{fF7UP(TjX>n@YGtuz5MFpSZ!9"
    b"7z(f?ieD&E$K*;C8j%S#^ZpasvZD59T0tpS{jiv1F+xREX{Oy&9XtCl)#AHBmF_mA@-zBdm0VTFDo4>ArHxQ&n;RWO$1{q7q#Wu}"
    b"^W+4-*$u!%Wg_L@>@3)^;m-)Fr$_w7GfXh!H=6+xA-dmmEvx<20wlv9Eg*4HI9Q+?ASf>+J@5+)2#C~v3;Wv7DTQV#3EC!SUa3*{"
    b"ntW@LI|_2bbm5fp9BpD;xENPU3)c<Z_efykVcD3EDcPpV@zHh4<f}<ITS5gbFAo_SY9Cc~U+Ii%WTyLIzl2CXhNU|sl)Ly9em1o1"
    b"{BYFE$~I{yHX#`U3yZ2LVlE68t(MjaezO?>zO}05O)TJ77O3!wmIn)vd4Qu}wt(48!03{=0FADRUoGHanSHQ8k~3tsKsNxzEAYo9"
    b"ejkect^GiWzvW^_dNZ;%(H@X%K9XEu;0w*CRL;3Dc8SX1XiKHLc)6k&#ny~Bfjk{w^NP~!2-;KbhwUQJ%t+;%KYa{RWUI@Al95k0"
    b"%3M1Ep*EuY*wUe;-MbA9J0)a<*Gw6b!Q%7k+y;EJw^oiM>Uc`A`eiBR47u5$2X5flZY|BXXGiYQK{-Wk6nfC{7?s@XSN;Nfy%%SG"
    b"$9{*tW%+)=-eUe`j;h>6E0qSH5RZ03@y=+NSGqk!Pw91h-8)C>h8~7cmuf|1<eVIO^cMRL`p2C7DOuaT0iAY@My&;6u`zoh|7jd{"
    b"w)+h9<H&aXu_PC{TpC@a2gV`NxVJV*jbzSZ&pgV}d627Lc3E2Hp-#}69WLpamVSe4ZSQ{D;Ra?ICb(w9TajLKzvE?Nb%%PxOXM}+"
    b"?QqGB{sOnTV1FAf*Vd<u2x6404>vxjzYc-6<JOl=8{40+>A{h238X>oQmQd&_i&}4u+vW2Lw%htCOHJ5tKS_3#?c^egn*6t{ekWQ"
    b"AAz}84_{VMF6Q2?C<nJ2b|GCdo%oRsBXXILj>J0hT}Zeg`%pP`Ze$V5(N%z8FVD05eGxr3g4wKq5)!T9YJ}-(*o}~Bvwbu|V(KIu"
    b"jbJt_$l9ZA+^FhZ{M`&pL)8Z}s8Yzm4BZM&Y2-0OUYUW0x!+`V?p!L2wUccnj15qGT3BKV9KjX>y;5FphobSMT4-h#Z8MtPmKWn0"
    b"?3MWU2Dx3F2#*kMB&<X2XLl;aErdW<#mnhpwqse7Fp)Xus(I4XU8V;*?96(AX{qySMWR+nO3`7T^t9w9q7FlzIMOD0v@0_XcI}Iw"
    b"z&9KIVuRC2?TG<Yyy*o4nB4+dT?Gsf?JouhcMhlD4bbr;Lks+{gdeR-zp|(9d<JqYGcZNTg#ZtVdHSuG$|L=6-K#p5fq_t1`0TQ8"
    b"Q3Whi=MXA3s6OWzNA1RLItkykFXha~A7LEP<T&O*p^4-yuU31%qwgg$32W03-XK0Cw|BYgmxyu5LB*1%s+-(O6rtz~D!wgpd)8CS"
    b"ZA(qU69bsd0u?zNVk=BAPmygV$Sm9RXaX8l^3eolvw^%ij{u&SVE^Wo320NucN1(R;j;;L3uK8^Zx|r03_!5_tNxDaTk^a*zZFsB"
    b"Eb>mNb}&>$Jyg!DKappBVM$eS1ms-ChhHwKx^dzM1~kg7{wr?-UFwWdXt!o&VlY-nt<8|Gsp>{F`nxwClKn4qOyMV+N6|K<VEf?}"
    b"D#ZwfxyBASxgf+5P}=qs7FQqbJk>92E+?SPj(Y2LqC`70Ic%`yB=P&<x5JkIa(04kcHCCGx&*fW6}I?T-Dw1NWR=IU>v2Pk=Ibw@"
    b"kr2(llJfQmJl+CKubEb=%49L~E|HmtM(<{Lb+$z=TxdKAe%E<%m6u_92J(ICjWfZPoCRJ7-HFY1Bo1~^>y;a>#$g<q;*d&lDBq)o"
    b")15)E-rP@4n9j)9X$hDJQ@vh(ZKQi5)x`FZdtFRg@<LpVCdX)(x7-POv%yzgIZH*j&CFaIdWo3D_VodML1)Jv(3=gu1Pu(J8pWS}"
    b"#Sdl94}N;X4){BKOH<MB_;U=uTyy1~6|d|m&R*z+)25>ZYa-pt5TN^)dw=D{$!Aeu&dZ{xTwiR_%r9hZJ&e=!%(SvRhj!IJ4yelW"
    b"z=D)0a1A5VK^yp?@+5C^?{K9)csHtt0T<bnT?V4TBFLZz9Uf!De?^CmCf#yl`hLZ{p0)|L)uMWi-t6#`c2eA)pqG%V<pI6bWjLWX"
    b"JN!)CjuV~wg!KwPqmMuM5ez@z@9-^mz_0jajpp<#_w!!Cli)(G7tUcw)X`CP6o<tzQ}ykz6=hyqR25w+h}Y6Gg-QE&D@*{?aAQ7x"
    b"-l+_NY!B08Uysa${72L2V^1|sicTLe5N=v$|1+e_+|Bh=Fe?-;Ytk*<$z>P`(qpmX=#n$oB>@QyBqWaGQk#eDUt2D#=lD%GfUFv{"
    b"lzz7W8rtR20w|Qbg9XfH0ve)xfX?79>GO*Tkk@%Ifp!v1CfF?if79((1C&sI3-x+(Jki;J0Cb}DDkEhFm#oByNrEy+4_>CFmpurd"
    b"A43mixvrSk;bL{lke>aau^L%dqTM^YHmyvV2nq%XLuB;0yW|}PoC$j2l^V)*jZ9SLv^VjGsvUuE*yMI!i`;ERG)P<Ck{gF{p+H5w"
    b"EpGgjZOKZSQ(CIgo!P-`hLEM>YjmoplINyqwFIi%<xZgj!LPhe6pRj*Fk%YS%NRe6x1736#&4E@9;n41OF;LM<IxhEAyobA_M06X"
    b"%2U5dLH()1bcJ98-fP+2^g|b3KD;1u!q#%G0=2C!w0A1>=yiD&GB4INf9mQj<W}Y+O-1afSyxNEZ`zia+;AiZ`R~UM=3tf+zG(Dp"
    b"l+7#ru)ooybQd<FxgyAdkT`yi@nvC&>G3Wh^&A~7S$Bc{u&RekbxTbN){l+L)%DyCW-|mOE@r!#+zdG!Ey3a5a*yG#1V=N3Vh2kY"
    b"Ou-lg;?gu#h2WlAf;3^5F~kz=Bt}LjOYlK*(j)>()a#erc7X)vuVm7_a0~&z7!Ae2BvBw7{xm2`jLQ5?bgveU5sO8{hOV21aT(ud"
    b"!qn3FuPS?Ubx-_T!co<s>4cg|%`HyQEsZ%Mn$tW2wS`_b*$ek+BPD*n$?o5csQuSWYjhz%whoP8$STurJ#v1dnc5&dDoW@%*%jqA"
    b"ix|UleVv%V>^5kqw~J5Y?GzAfCh*EH<sM8x;y@!GJM@*9%?NZ@1v2Z&r{^|Echhb*!25N|yD<>Hs|kXm7lg!hTiU>uRDUJm+}9St"
    b"Q*BW>8rvq*jl%^Gm1Ab$&sV0^X?N1}mtXY#>p_i_M?;Vb7RnOr+%?tk`^1TeeaTUX#k(yuzan(ohC&mX^-N;IwG*`rzq2tT=3H1b"
    b"y&;1UZ10=4!t{__#UW(X%AV9R&f}$^xk|4iA9BtfDJd~+qWx#NyiN>ZHcLos?^wMgUBki<P%pK?5JAI1^f=1Md}cOF;4E1VM5c**"
    b";csmU#=|-()Mg5}=>w*)Q!!m_Ar6X`m)M4@y+#iIH!?-{XC!0{TbmKWp|s*__I8t0ryO<O?y1792m;F8pas5#X$#b!s`X8N(x8bw"
    b"`7d%t)8PYgOz942K%~SHuPYbh;81G!VD;MQj3W*?Nhj0YY~80iRdE?782YA8c;=~avJZ(|)0m<n!{(6xl7AawP7AXlRk*w&&kSL@"
    b"B`ltpJV~3!GIvAZuyh7QH3USB;%graVKz&k)qylCHR%&W_|Q`_yCIkZT^Yh`mf%L$Sfu)uDdcf}Ygh2Sy^1;)H)RPZL!x3E<Sdc*"
    b"AqN~o3NMW$>q6tA!iPvctQ=f%nG&aDLaLFn{Z#$WjE^)(k?fw7CXA0(hjdlIvyIb>(D-NSrpO2oUiDlLB9qGHOi6nuouE^K#@+6c"
    b"NVw0OLE&EGn#e<J=5TR&0gZY%o9$>`NCR_S<>AjPVK!4(iPgz!nTm6=vIQM(`yIa7LP8!U_!w4iqt@$g49g^WxwYO6^Q$QmN#pWp"
    b"3PMSy3qu}LYMU(_y+QR>(}6NbP2p<$P1M}?v}%D>hIYnCBdq#ME^8tgrEX5@^ZN9zMXi&gPN{Pi_NBc)=x7wpykzw9<gYbo+~MHu"
    b"MuF;r#5x5Bj`P7G)rPkQ+cN9y&Od2jBe}^E*x7n<lli~c1?0t5@ljn&6`h~X9fn&AnS9vw3<Jf>HRe`@+1sfNOgBP}<kjKWn7U89"
    b"72>^xyjy{Hg1b2O8+S7l@^6rN_v-U6X2@L;sha`1L6u4yhj_XjSOm8i4n49@%+O~8cb_adt=)RBWTy05S2D{*nFR|}$S*5;deS)9"
    b"EH8(6mAV#}R$M6$>!+KTbRdNx16#;zY(N^PL1L;m&^9?{1PSY8=Se&eR2!EacTYj@mkRk8rfA!}6r8mERqi`29)x?UqciPz`Y)k;"
    b"OIpay{>lnFvw<0nU>KU1dgD*5P+bWVE8~L|pzXMKcD-x_(nuqL|DzS;1g-Jv`nvo4D0QLx?P(HZe!8G08EE~cnlEAH%j=8cV~ULO"
    b"FJ%j>Y%~U!#6MtaC?BY8CC;~nURNe~_oTAKMB*!Qm(z(m9AWZ?2)@HMHR9#Q4-co%?r@Mv7Hib9CmypnCG>Y_Hz2-D7<u`qV+7dg"
    b";Es&$(%L$~Z$<-94KAPHH=_ZJe`wZu+X7}Vfnf&w;?gP`=>iNM5^KmwPSq2oQ@e3-)0Hfz?F)T=x~OOtl;y9K{tKhZ#UyS49ZMKp"
    b"esiv_!(WOrlHBoon<F<hY$z1cQPLgU%&1jM91_xw2F=y<<EZbY+r~|RLU#|H3UV94q4LXsWedY?fUuMn4g6M&b1qz3S0^SgqYVsd"
    b"FH@v?(FkU=f>Q>94~<|3D_k@}Z?5TQ7CTIwdgR!lZ-OFO!cz%2EPj7YFP~X*#)->TDHDfP3P^4ra)k`L1tma$7jQH!vrINT3^-@F"
    b"U1{@?*n@;s7+F0M{Jk(`&=pAu{Gdi!l2*O)?mWqRgVU(e(?(8eY_q3!QIQ6xjX(^%iXVSpTW9#qXn-%^H=_Z}=N2%73Cu+s^xEUT"
    b"w2<8;XRQ-RXurv+#cY=Z*sw?D*BL+~DJ5U!tgm_HYQUq8JUs0I47*b(m`q#XK1>qc_g%}NTGH)JGu+tEkH9I)Q1FW3Ggv>hkZbA&"
    b"37C5^Q*Rgf8@I7)x=z8@GXum_2$yfVl&!T(OX~!`nG9e)wtyK;@VN!dV1kPl=z^l#!s5zhq&>j7M<)?yHbs=e=shX@7c&xCjg<#s"
    b"QZz4@6`Zw^d@bD}uz<HIkd&Pakz|g0hF(6)(tf~w0OwSh8h(SgEwU>J2eddeIydASZKM>{<<9k*X;F5sYdUc^Waa|2Ju&E_3MF0&"
    b"5YNDy3BCCkz8Ud<3f~O)ufgvkko}}0OJB8z%#+S&R9Eo(;I|S7E0$MJsualFX<WIS9)|*e6Ogin*i5$L_*-aBRwb?JT^|lvdU0c!"
    b"Iw$uqIJz0)`-*wIG7H!#J5FM{vB`-(_6N|IpMlBkgde`$hpk;Z5wJyn$!9-<ZYJ#JQ}AX)|0#GgpuYruAF|k-bxvT<7<fu{>(!N5"
    b"M4UB34*9R}nzOE)6>y1`(pEV_M}rVFN|`u`tV*2wQW^z_47E#tW`~kGg}Q=dDy({TcvbS8m98KvO7IFG7ctqC1`>&L5Jv6OEZXGk"
    b"m6}1*H)Bq@1<ECGf#{T8g{<z<vN|z@nJi(xV+u3c;wz>wgDtL_q6@QaXBIpfwh}nN0;x^;St3F>?lPK@rM;Leg?rUOIEO;Ua-kI)"
    b"7(&N0<({c%EsfUYw3Oo#%BcO15?Umc{zU>9vGL#xFvcn_jX0X}V)Ru^Byv!ZL7zuXzLT<8lEdN!k?If=4U@ghyP=$jU~jt7a%r!u"
    b"u`?T($q3)Dff<cpzF-A2n!#MOLs!<icSn%ehhIZZve?vzm(#J*AI}kPU%nKx4h$6jZ#m53XsAN^(o-=ftjWI44nB>-I+<{9a)VI="
    b"dd#96k!7$hJlQA}z%Ib6DARCEplMA`19uln5Vz6E^#!YcF3e94WpU+6liMpWjS!2ylqo&KZzcnL0lygyU_Q2h8BJiW*`Ny}^`+Gk"
    b"+ySNOa)P8!+yVyeC5mC>#J|3@Xm6v3Pt^xjOAGD#5XjU8r3>(3Hf=*Y3Z0a@@R;~9;-(ZqsvJ69k-B%L!c^qxHcZ5t^H4{$^8As~"
    b")tyTbl^F^m;wP6|92WsZK};VjksE!pmy!-=_|0U1FW@($0nEo1Frx{~H5+stn|)~^k_vIEL?jGHBM#_Q_KD7QRJmW59U<!i*|^Ph"
    b"c`=gH5a$6yFyAE>nHUhEyTYC20N+!oR8P^gBb?Wuco-Of`;j_lfimRg%3K0RVGk#`(M7cP>txlUks!!vc5%2ulvzx66&gN?@r+Ar"
    b">&yUVvcMM%U`7j=&rM)P8<=ZG=prP(*Qa&jFv;BrD`2KK!s3}yQOqx<;pHHPUWhJFx9Vj=I)MF1r;2XBJZoJzRl2kZ^@KgL@i`Zz"
    b"kWdy(n1S+`$jDWjOW6&Ku$M`zf+joJ)HRl$)(S>WAOS4OPBpa2F&V)yI>S!r5MRn>of*JP7Wjez%wz%cu?fs*19Qy?T}PrHS`8L>"
    b"lv2_*-zSbFTDx*8lH`xC--iXo9dQytxlCz60+j+`g44c_A|{-s_{98{IyuAUt(Rq?tYAPd6WKs@631Y)BB+7~EO$XhhBeQ61BG%f"
    b"Gqs()g-H>(dQltJl-{spGXl_XfQT)aT&}rXT4X1NFq0*|V+b=@!hFLNX0(O5YK$%jurIb2n9)a=Cn=w5MoR}0OcL~LwU=*5ZQ6$O"
    b"Ki6fC3FAfC>(~H8UpTkZ&&9>yr?K>Q25rVc2hr-z_d}O3|Cq%5IU=-3{$}!Jq7LWN=HB})9Ne!cCC7~?Bn>Ga_-E+UgzJeO<8<kM"
    b"JcDm0{N`f=n8^Yk8^DYfxMYCNlDsb~3t^!w{*WcEP?3p-R0vePv0A9yUQ9@c8|slq^>y7HCr3LvKZyMl9ps`5d75_@m$Z1w@+up)"
    b"2h%7&v88oxL-k_D#U)?aEKPk`{d&|oCcm~qXX+4fba$pU*aF15m7Zs%fErr3qRuAU3I#ljq3%+S{>&6+vc;E7VJ2IcuNcFO)-YGi"
    b"(YbEb7n1`NfdG<z7>DEwI%D)d=L$9XYra_9<ihbK*Vknvh~V?Lsjj5mBg1bbOS60{Etb8#G>{^3j7v4mN2Z~TLd>p>zVtkyWM<<e"
    b")+UF$#K2AGSoSP<ZQ}8w%9yow=7!K4&M<l_Ha|stmP?1&nFY*bf-hLWOeQd&+rW%QFxRZm=}Gs7XDi2*C&rKul}lX02VzN-zT{~s"
    b"U%cEVs0t<t9xCVRa(yM07)JUR1`&A8CKn`8fGf<Eb|tFN8Z)f4uX01Qp-{nojC8Q0(xFW^bLSO}PU5j<$d>lBHLQCzXNW;Imt}Z@"
    b"#)eJw4p!}msh86CrzS9y4b108Fq0KNH-Z_haLovvS8`uoOv{oBv=q+;M}vEu<S=vDWbt2}I)gu+1Rk`^%UUA=40JC6DhS-jJk67k"
    b"<4N$C`P#X|sHMe}WdovgW#-idZ}djM@05`^%*5aX;<Rty%?kC8>?4GVZV>kkOG|tMnqj<_cZ-eJR@MoAGa2A>{AMzM`P2etG=aHh"
    b"gU$!IFD$l+XX+|4{Gly2p0qHzHLnT)FP~eEV^;NTeO%_g*a^(o%khlpZk^6=M`s9=@;UZ*L#YkIJ&2~ut&FYi5|U7tZB*a$Ev0$4"
    b"7NyWFzSlDtM`+|<N}J{gX<CGV7-Eq*xp20i&QO~Pw)qsdnSh&5kej!mcN(|8j%eA=QAP5YxGNld%)eQP0x4j=zK-g~(Iy9SUiI<P"
    b"hgo&zhtIw-P*V=S;NaRvaCmRG6l+pVQTZ7JK*orQSQgTRP3@}A<EnD9LjU6#W$zobCOD(KO3<1(Y9o1st20UiMRjzNb=TI^i3QAL"
    b"0`s{I%w&X*ZD2+tT(iN>x)qgl3*m6NU^(*StLQ+2PC@QKJ*8fnSEQj@PIE`!ep>oeNE4K*y4SHCeh4!L1p(V9=*3Zxz*XYb=BFll"
    b"$flH_Tg>mnfmoh)0%jh|-byZ3VmHgb$OqbK?Z;!Z{@`SvEub^F=6iU}*8rQh5qDA~xATnTgql|&Ge*BdM1QoRFGu#yx|g~CBuHky"
    b"Ul-UiS5=r;jSQ$GrfB2>ovKiBH(Nv?ndsc7Q8)BR1vl92f~}*sq{lu@8cd3MQfre%GvRYVS$3cEq=AD0bS3PdX=NB_MED$HN_Gw1"
    b"!q<+XGZUD}2466NnQUM_H-Z_hV6K^=)7b3Gt3V`DQ0OC|5G)}<$!S%Nkj{(OsU@2-3^4Vxyy#GOkt^G8;;^WmPo6`ekDnDzfY7N9"
    b";Z4;s(R$0nw4I~uAR94N<WH3id7AuZ1is46Qu+q;H1snB>r_TNjOvs$wqzuOl7@LMmrE@Urv@;S1<c1LFp~{FHh~#!aLoi;c1jge"
    b"t>)Im3zxgpF&zgHvNBrdbm}_k{Hj&PzlI!iT2=LN>){oygc(h<AK^eGo_(&Wr_%PV3fUu`T!JV3HgaP#a!_cpV=pq87iKnDo+v@("
    b"5?mL#qS4M(<U^R83qvxG1d8lx1P0+6k^gmRQ0LSHX0pNOCNPr?%;!chqZQ0WGj!oyYR}rBhB8Nhyv;?g%)&wWc*|+SyLP+7P%ft`"
    b"O^HjB28#JiD#G;~Za8OcCdp*FG0_l$6xTkA*r>!3!BX%_XgCh(Nrpa}@(w8tE^;kx;@VECZA8((&lKZlXe_OKGRPshE(_MzS7rKM"
    b"E-R%&MS7xMx(-jxVJ3T+FB!y47WtAv%xICT2H8gOH&PKtJ%NHz#ZQOk0@_T~`#kF^)fzOypGu$~lU<6>!$1l_7KJLETZ(>~1mF|k"
    b"x0a{v`p!-sf<lJMq;R2*&Q`<Kq?=c^NI~B!%#`z1y+&~$_b>BGaz!l-`f7@>L*R$zv_!tv!gvX}-lg*MnGMWjgm2iuOhz!DTfvNG"
    b"FxTv`9bh_Pks`!>+V=qyW{R1n2MEBEKl8FSj;*4+s1V!Qv?N24eHGb?67>cqfNh(KW{Au*l|@3kw4Y8J$$|JDK}XEf$e8GHY%0V)"
    b"a;YmRRCZI6h9qMknXI$O8(oWo)CX-~?G2H8VMr%?Cc?!40R~0Jw_Uwdv^h71nXF;HWDYag<16McqdhK~V{2R96jiC(c->R_0GVNb"
    b"3S8oJzUFx`Ys7;<&QijXJETBz3WcoL3gz`yrb#<wnk+nOzVsgv3b*96#^E-F%8|Sl+9C9^#Y8r1Q9I1jQ7S*w7+y)e=Lwa%21UxI"
    b"%H(7(xnY@QrtO#w#HVjO&@~Q`Gi#X19Ohg0Fq1*PVh=MK<f1*cG7g6sS&dpb!{G4R+Rh?fJJum%`pQCM9w_9feX`ar(^&Epkh_Uj"
    b"tK!D+;7sLm392n2l@=-Y%4;ACB<H^b>dG}J9!4Bqo$4#&G$uNvv?(REnTt<;N4W(`yIVHN1%PCd`mwe8A(8FTXM^N{dJOCg_F^0J"
    b"sX5GS5A!X9n8_kvF^Cy0a?v2V)arI`7CLZA?y2kua%J>eLkN-2Smw7ByttBtpEOijzfQt?$lfhsH^qIVohP?}ioNVNhg?Y)Fx^B7"
    b"$S|X93u`}-$iUUmI35@Q*V!*RHuHg&j}bkj_Bwq#Edh>!9KUG`mr;=hstvk|QMzi{vXw6uc~0$NW`me-S;R~x`HDr%Xp)N-+42_Z"
    b"_(xcs3!WiU8ALT<Q_y4G$MDkqNj^=S#jL|aVda^i0pj79fMCScZSTzey>c?cQ<}69Bko+6iNb+|J<y)rBsgj@O>T#5#)1YV>hZ0("
    b"c@tOdCvMg6L-al>)hmf89qJl8H8E>Y4N`)7GK7~hVlSA&%(nQFDa>RG^SLq1Xbp4G94xax{_{Wn`M>|`kH7zeE-p}42CZj)5!I2("
    b"Xje8=Zo=WGhVm+GU8tEIf2^rt9X_G&ar&{Y^{gT{4o#||(?VHWX(Oi%d*qtqYrSj+i2Z#^?$7-5ciQ`yJ@m;QEzYv|P6XLYZV(rY"
    b"0kon;wia4kmyfnUtx{a=<Vb}be=K&O**Ljc!uY`(V}it5O^3_=3_nmeT>#Vy>1i1&DEgHWcS2!}OSAaOibA_wwA1y|fx@u{t>t7t"
    b"1h7MZd*8R&v~mH<TEK(M2lJ_7CP}#(ln`)X-Jl%DG#3t7cvd-R$@y~J4k<E)2^~KpE)^-^@ek4dEU4YqRz~}5O^9%yQrU{_xB}%>"
    b"Q;tJnA-MT%8zv~p?1V6^KK>3`e+MgS4eK=&p|zIBK71-Yzd<}73EtchXH1EjviKrle%A!!8|%Sxs|5UI`2SKo;v_@FZ$QD|jtduk"
    b"dBz^$p&hpinr8Iz$$u7$7I|g*M6Im(<6;O^_DX_LIkW>()kt*834L6*1&u08a(}gkG;okbBx|C~pDUXSPE7hsrzMYdNl+`jbT}Hp"
    b"(RZU|`qd(m(?Z@Eqw5Qtg_aN0>+|A`qEf|VL3M|P3kx^Nf$<0Wg|cGhP-lkofqYuyW~k5MTsRzhQ9Dm^VjCR5QS~DOb$o{;spQqm"
    b"^TjZ)RR|WyD>8u)j@yImRr7Mxy2W26)Yrsh>;2&&hh)%pLcw4UdMcLg&Ba3HnvqpOk$JJ1JtPhhA@TL5%r!6>-VTrJp;BsDKDPPA"
    b"HKwHOQ0R(rk3Ux7JUoLKj!Or(RL(6<wZkUhd~NDImbki3WOYE^3$fQ?z0!#U=?@9-8Sel1zqkMM$6x>a=O2In!~RV`2h}x`zxrQ)"
    b"{p)|~zjWvyCD~{4FaPbYfA0U5komvqwQv6x^?H`GNdBGt6AHOa4r%=-v=FRZJy|i%KNWx7i$`3yzm(gHgmiQJ@BaMl_*4F=FjAbw"
    b"Gyel8<iBqY$lt7`Z$j>)?MY<oD*<T#?)yLUQ`#^145y#)U;p~+KLyy|EI<7BfBo@yIgjLj{KvojwK+H25y$q6t!7Ipy-=v4UxBju"
    b"(^?Hq^r{$f6qZxsK{`m6WYq_+yQsJWQjMv-@cTi>I5K^*D+##&?;o+Vr0*^k-ZPR0nue5TinP;Yog_u>89x4(g-PZ1Mpb;34il%8"
    b"6En9I7se>ah_rgwTBna;68}U<F3DA1+|oEfbyV}7>uB>77|B_jr8xjReVxxRnU6u4&rrPwYF_|d2FoWU9p<bTBy>2*3JAnUf&QrY"
    b"vJ6(iZ_e|e^S${#ax6okxG<GOBrv4;F1Y8svcXIr!4NgGd39wgx!ut2ta}eU9%G)$N)W|M+!^z=CGZTF`2sNWDYEx~_3p#{db14F"
    b"lKe^HCpz08_<^R_@?`A-*(EBGw9u91Iw0JxwDlj%iMayWLA9p@Opz^fU>TJy6^TMqUG5ot3USLfgF{B+rrtm!-wvfiKJW#e9R<&T"
    b"nJ*wSpF(>N*?u0l`$CYLK<kj=YZi)VD262{<)Fo@FAI3mL{K1jSzTG2F;p;;FKuBitC`5&9l%%=;pj}}nmMAN#EUC)v6fxwbZH1_"
    b")`{T2G@c>Ha2U2fSqe{~nQve-AA@@j+rAj;p7TM+Mj{|m>#Z^9D8VJuK9J{Falq><3jtMXdMlT{4jN+>PV#0K`vwNDpv;JUC|ABY"
    b"r->Xa_+8oX&<2dHvUaPu*!4nef$Cspv1(*?#UCrzR>D(k<{RM5$LQV!*L$q?%mf2IkwQ>lt{Wa4vZT<*coO2xy{f^AP93rWb+vi8"
    b"-=c&wZh4F{*c9Y(W0y;#Ym#_>`ix2=eyj(^GBp@`f_}!m=12Z<(oIx;Ity#w!Ld8@6`o-;-vDPmM)xMTop${vZa`!eSt_*2QiVe%"
    b"(Uz079jm;cv2-6bP6*)@S68EI5fLxBf#4}T+Kho}@t#B9LSkW+JdKls<j@z(Aude@vkpm_K3^;TSPF+x6bB7>I~e9<K|IA~z5&jB"
    b"jP6ZvU64|fatV1&l4vOV(7)gqiV7SM8pHhg+Tf-q3YFVst)uJd>XC58*Q2j3_f&y4r0$(HCXq}-Re1cxh*Cx_$G{t7F&_V;$jxw|"
    b"xNY-QA--^8Xg9Qr{^L_{<{RkD$MD`nx6{1FUMqt9M^1)J4F=v0Pj@>yb<soUZ{4})&{ayIQh*$NwSlPkZ*zF%7=e?RV(XP%s}LDZ"
    b"x{;^oNe(I5hH%KN94-1)ZE5?@ASji9yUzXAPOfd50WZ3d&%v2*pfexCdlTI~%|sD~0jY-I2NG6A)eLK<wasSD5dRtcOZg>vwxB$o"
    b"%M25O-lzy4M1&I~r(C+O6O9_w4oQ4XYay$=xVPzOEY%!~&`|C97(F$oX?KW|iSP-Y4%P~-z{ZySTF3DjIP(p3=3{toqU&67+wo8+"
    b"I->uW3b}ZuqcXa+5GT?`lwTGz3-p+4U&(Ey&X}woh1I*G#R7Cevaa{6jbW^bO4alkk$Gi#rWh6mgPK6696B2?U0QyQ;}Urk2o&PA"
    b"1@Ro6`35}mIledH?XiXH3!*Vz*&NE)=xL&(77AkIA%;3t%APEUQZ`!GwmMHswW=FzmEl~@%~=sv&PZ`p=t|#*098sCS$c`Q>cG4q"
    b"dyNW}T&0lwm5J&=jYrf6)kdF}<#5*dF+Yk|i{F&dhI8d6n;~9WB2V#}0q|#d%_Cs*5#mR{<{IM8b99eE0z@IQ5j-6Zk?v;tgrL--"
    b"S0%RBYZpP~$QwjmtJY>*vk0NAXHpYZ*>W(ZmAKEUCw@=tAcw3%uPCTKexBG5{%Co56gJvSE+*Ct46De2Tsx~o#;1x*pvUom5mS0D"
    b"Qgl*198Xu4&~w~o0RA~{^9bC0i2M<_xr+QQBDN<zD+)z^BOBR85G}*i2%DvtU*>fPst3ye%PJuR1sPquau8>2f}Dy5DRK?g9Pi3%"
    b"(9&Ucpwr;;_+hCy?FW#5>*XnrJ2D0oNkgAts96=Ml_zl?=VGJ=Zyo-qDSdplf}SEa1LO}8n@7mzBg~JG%|*=n<yH5*7&LUws}PGg"
    b"<Pwz?3;j5=BhYpGmr|s(qrvXHY`blA(gf=6?s(V3Zy;vEZ|XyI6+xpqk!w;LXc-b%ySnUI{bJUxyCxQd<Ze!2K`Mn#V9M8=ndkV-"
    b"R{)wXAbb;GFR9XkQHkl8x1mq4F)u_NP!5s6sn%S1?D=}8z~oiLu*B8D>~NVF;H3_5v=~BGK^39z#VH+(oya&<w7_X9uq+HFSEqh|"
    b"pN4~6)lZ=w+DBRIoWWgO5>Ek|?;tc^fcPfDZB3M)oJiRwlEsgL$XNUq^kL=S$aPnfJZ5_}CjxUXJzZ(p4B{Xok^{)n!F)6v@?Z$B"
    b"c9+i+@}b8w^OILcw_x;(G_%-EK8Luo7vhk`K4i+!dPmhSA8v+|rSTk~`3^$!1&D7Vyo(}j9T=fyI9tfWRB|!U6A|47BnkL`uXbQ$"
    b"?i$kX%ZW6H)}{{r9r>0ZMnj(p_N3ASS3E1(pi}iglf2?=*Sy+LB{5poCGlugkbgBzS854^pSW@{CVmdkd<UWV0>n2FZf8c%qe^J*"
    b"0_@ka9Y~w0V2)$n#jAJ@Eu^omj7Fp<w~t%vH3TdN9bi~&C{Oc?n6>qYLtqtHX66PRq%0C50ITb_q5vBE9|d`fw2;?%^c%Ww7;Y}6"
    b"&z=J`-$7`;0P#(P_ol6FT?BD2=+|>W%S%P4@RY8d`Ii^f7BcGV2!^lM1X)_Vr0Vj~V(_?lrucFXA*cn0<|YpVJzjduY+RkOjqdzZ"
    b"_Y!B2bJUV5p4J4C)X1r~i)-RJK=U1h<_i$tM7R-CxO)qiL(ztbG+!-q3mJth$OPz05(nvZ_WF&s<t`35_wrF9l5;Z@e<)+KvPl};"
    b"*S8^-jtRl7nH$+^MeCT~6tgu;){2yL=d^`Oe(vOAVA*-^Y`f@tJ_l&NgV1~d;+qJ6#98{vC`e@lhGaYgy$yNOP%X-|uyMS)GSF2M"
    b"H>j@b*=&W3{A^9(7{_fASw!%Ag9E8+xy<H91}aUN1)EnJs);Q&@tu9^WTy4vp(Y+w)YqkUZDl+MXugBcd;#K{2)8riA%%*LEUjJi"
    b"d{SK!Ka?Rs9m^}*xXi2V-xe7+&KtMX8<UGljzWp&@}X@m(b%4Km~A(R!M~SKY|almGB&}+W>+zOQ-yZd2@?dA4<rbu#X*LTj`w=e"
    b"{X9Wvz5~&G0pptx_srJb(h<ZTk~2aclFuRkLIsJ|pB7<idX)jtHtIVnX163vj;+wJ5bDBd7gvW0aqYyKM!T({gq_v}F%!+P(Ylq*"
    b"lrTT++2*8KfoSJ?J3UMgrdxk?T|7l-z5~&G0pptxdy8<^Vm@khJ|H3lwVTfVG7^*+*mLEymcP><7uBANYv)sbkO+V8S>eH8bPmuS"
    b")f0jdRTrdgr@khxdB#;+SlNrDzbxuKyObz}LU=ZJ<;Vu0TQ^*-=RZeiz5~&G0pptxe?&*Nm?R}~FOFf-7@(PvXgd^Yb4<?F_Clz-"
    b"wSZOGO*XmY%P$nh$}}h^;Npn22$NB4*pFDHf~HV3xfo(|?K+5ykqcNg88Ynz_Hds-MxN(ZD+#$AT{u^7k>?1_cOaTCV0;te=41S1"
    b"K52ALEiy@~ObBvyNE8I00%Yp6hrQelCeKV$Yzc8qB}*lf%Q4ggM>8(FmGF)5YqwlsmQ-HDOxJ(_Hf7|xx_%)bq;|AzH}r<Ra+-{b"
    b"BQaMg$6~se`aD5sz5~&G0pptx_rh!M{3r=xMxRK{FuV<gOS0N2h7i-MQr!-&$--Rx+Q*O+&S^=}*5j5EAc&b$@9jNvRnQ(-#l;4h"
    b"ekEDUeqpps0N=V=294W391>jekUC3Y{l&oK1fls3MDqoVZ$jKoji1~n><O8nBS@&Kc%G`Zpo(z;b-9=45?$H^4<R^Mu8mA72Ik|u"
    b"*io8N)Qhw?;xRs++RS4Q>2B89bi1${L^ZOj_sp~0!1#-k&Za?^L|HD%RbS&dLh~Jn<_j3#gm|A-+&FOLu4=WQ!GS=GRnHS<#l)AU"
    b"S0dJpH?uK#YoQKXjw+HybDqArql1P#rUZJ{rF%b~)8hZUF2o!5C?l<JVe$;94Y<ACuyKUXg{q8LvqdfEs;BWBq4^F(^977=LfqDc"
    b"`#CdIG6Mp!qz<k49^}LEgQx+w_VSrg(E({_EH6`_O4={K6QOi6vLN$BW2LHI4tANgyVa)9#g9room6(HTzc7=O0X}U^R3b)lMiMj"
    b"GZkW2`6^WjHemZpZP?T%lU)i0c|^X*r%UZTC&<kR{bS^2fNnm-{s`S%#lBrYy@?}JOx*b9ki8;r!}yKYVvBgJFEw!xX%m^bxF&o<"
    b"eGS2QD_$^#j%4TVC^?&hY60%$MpGIH82`GdFw)S93uQ`VGL$)viJ@JBQF*FJQhHBZBl|A?pRY;?IxHcmt*Ir69hqOh*vS42vl&5u"
    b"h}jIF%}1yoL7Qu+w{z$xtD2kKw@KNhs2F83{c;ypGVkI%DNWCdSykxIy!JF4QZ~C!swXw#B}x8iDrh8169pdY(&vq9V)Kd(#9nQj"
    b"$VT}XVl)Kn7iL7=E%fQ7T673>s!JFoxGLf0)soB!PBQ{EpCB~@RP!#@H=*{vpq@7=kYG7g)s&E5Zmq^e3iY|C0qS)>*Hc3zZY#^s"
    b"QFbK<nndD09ZMHcrGuL8v8^SK<Y5RiSp|MLG<UJp<1{kN`wYOg-J(dMfo=9@$cEA~dUZzT1fls3MDqoVZ$jLI<8At09D11LRnJat"
    b"8%jNu(gK2a`0VF3J6#oC%pr~uG!Cm(p*w*(c{>i7#Te*jO%U<-23)xY(QcViCXil1bCO(ISPa%wbdmPSBC)HBbEl^`Q4t|4ADg|n"
    b"DxM=W-+^epfbmU;d%M`4GI3S{HHdC2VlB+h$dy%HU~s$=8NWI#6Cp{J+in)~xsQ551j=ZCEk~=lM!B&1+9yY>-0Ou2wW*<>L?gaa"
    b"C}m}}tjQ+ZDUJg3$#EWAD;^~^Buy`_jOP%|moS<yfP53<=6L)}<ri*8aiFXc%OhCEP>g(|3lJ)&{CYXp>*qjH)0PA-0d+=p!_l}Y"
    b"5<vJ6OIP@S(+?VR#?(i261@{0Ht$!vDlj_Q`p7$ESK?IFNu$kVqzn>#_!pCECm79_K$>r$d=q4EDeUeBBU<ty<WSt^))eN8Q$yNY"
    b"F3#88jVwoy7jNILFBS-##hH_6EFN=C_<Ho{_Bk>GIj&|arZQH5SD?vWEZ(myS7^R%od?GvaiNnY<N9cb3Dbvh)hT_B(R>M{`3A~2"
    b"LEhP)HWgCKk>Qo)oi?Y^nP=c@JXe(5ghIGfsroIY6g~PjDm_-BgG@WlHK%|hFBo0x=PoKGP{JlA28T%<`IoRwND!Hr<MDO!!>}Gh"
    b"2I3s-87GFMX~>dabi+u1p|w|bE)Z32IA2;R&rzEZw)qsd8GwI;`w{jv)SJA_J^NPZSjQ!4jFd`n<&rEM*+7|kWu=wq#iJ!4K9B5u"
    b"t!2p_W{c9TMa1TfQWng?AOeOZp;q`qvZs?;@*tZQ_2X*_)D&nRmIECT-#GVaU{46IN=|osR@^z+(OeT_hnIoWLGIw3O1ov9#Q)8z"
    b"c{Ne@9KIRxe*wN3@SD#K@QB}BH9&7`^?g}|)>0^pf=4tmZBV&6#}H74qx9uv#Y9P@cv_bMvK+C|5n~c3n2;x_rKHSCk%o=^{DyA2"
    b"(HiBEr_Q6C*+%6g=X6uW%s34`szJr+i;SG@9oG(4WC=xXVaUB2##|j|amqK^IIj)(J_T(?)SrSj18VaT>_^n*8tm<4`pL&twiF}9"
    b"a>_NQOa>~}3%h~}I+xc6#UbjK<sSTU=pIrPhNYeNa_f__DsxLkBY(_w-{)N;jX+wrz@BcHFA}c|MJ76k*`;=2%u0CE=Uu(ZD>||5"
    b"sDwgKIJI`-3!~B(SJu#T%w_~_K1FQ?*dL&N1bq#2Z=mj^n2`B;QaxN|HE0o35zC>8%FXMfnCKp5&iAF3lYCE==WR@(%QK^fFdMRN"
    b"@(JyJvL{*Jg&0@sA;Y!S=rv04sxTsdQ0-Mi3aYzgwe#AAK^<=tf-20iSQQ7_)QT=GpXZp(2-<v#+6=HiK>Y~%8s<G?v*qzfASCg`"
    b"9D~6XwbG>2_K^!*^%#78g;+oZq^r$KZb8rIBkCJ79$qL1vJa2!fF%#niASLovxtzRl0CSW+_MZQ(8q_b>5k4oM%k_PL@eH3*0kg;"
    b"*O6hyWpQZX``6C4OHTC(W;22|pQ1Jc><>^sg1&~ix99i44RP({vMp%7L#pTL$flCiswyP7*Uud~@R(t>d3o+IbC7giQA{E+Oq=bP"
    b"JW7VPv~*`gq!>ysB5ZWSgd4rU0j|5GbKK!*#>C`9CoM%)r)A>ko0}F-K(+*xVffSQrM2@Muo)4X&mfxt^9PV05nlqlc|1RfK&0Y{"
    b"zf{O7$Lbm#`;hxZ8X^SR%N~z-VFlW9x$nYq>EwnC42>k|mgfR2dP(@8FxB;0eKD(+cO|?rLy?%qVR>c-po6kg9nC1OMSRNkLox*C"
    b"Xkxr%Tsb<}4WA2rRhJ6bCwR>W*nEcA43OVP{0R6G-p=w%*MpW&<r!$9pgvEpY1S+<Q_tBBT3JsPj6=XXLuI!LIV2pE6$xdKoV7Qx"
    b"<J><&C$i&|+hb4z(Y5>$+&nmkj|)Z~87dbJV)A^)EC@{IIrm5!rk{iiA)N%%f}zx=d0vy!H71Mac+Cjde1_Nzkl#oA2>24-?WAe<"
    b"lcsq(x8y97drE>jPwPX$*JFl70=o+nWHB&eONZw&-O7}VhpQ*^b3aeMF(ps88ZwgIj2!P0t5&$i2KZ4q>man2=pu!qiwF@FvrhYY"
    b"jkBf_eiOwS9UjC5rCue(c?#8xSj}f(&4AXt4fjp7ol{<xi`+t0JeYzcU@0^dHgSm&n4tV12TYDHER*D6ql4yYdA=Ym$z&3f@pSVa"
    b"b{iER+AVsQJYJQhNt#1sNLV1>9H9V1q&C^bwO+`zb-@OLS~-a49Iz}Cm}TUQ_vPX;c@EW#Sj}f(&4AXt4fjp7x=hlKGErkT5}j>%"
    b";8<Cqkoz^cn5cx={E`Qw>xH71%5l530)dsoGRX=&mTwap3eF<B>F)Mx<UuKmj3bwv@u*+twkiT=xTz49+$~2rr`c(Cf=<a40yHHT"
    b"OWh|J&6hx$Z=ie=WFI)|eGo|K(Ts_6Bu=f0uZTx4cc`3Ya^bz$2LUBI2NFt!%hf@GR4zFf0p&D_>0mqYxp1)e(w#x~JV<P|<-)=+"
    b"ed!Vcpq}BLWEUBBwA^xUEs|it!G&teyhtb~Gl71wQ|1J!8L^trz?uQAc^mGVXt&eku5aXY%m`*6M(-dAA}58AiZ=G;oL(M6gTBKS"
    b"^l<WW!B7P(o`o66%lP@?cD2Z<TqK&0y=^U%qNHlZE&lk+DsCIOapTh0OX#<wmAQ{ni;Ia&?=+285NC%8#a}#CPN13*tN9G98PJ-y"
    b";l7EsPc81Lm(nU;d178cEWjWnLgMmxFxji(@Jo^giKZObnvUcy+ap!+h)7e3zkhSK=J^75dE*1~o%-LCM1-e~x=0#Q4dUJfuhsh$"
    b"$g8e0STsLN824jBv8Q;3x2YJ83>XZ3!71(0rFy{$W;22|pQ1Jc><>^sg1&~i*9-QHZ$$5aG8obtas$#OtjbT7(<i-<^4-=BbG{r|"
    b"&ae0;0woj%{$VM)VXJ(wqIgj@<}MV5R(YsdC$%{i+BjNFf)R2mWiGLcw7D#Pbj<Q@MdeAWE#2yL+%)JI83@wZvrC-TCz#C$+I))I"
    b"46r{y{RsLR=Dq1RZA%Ac4{>vYjZqvjM=4*N_e6dXM(guaXJd%0H8T1YmP94YTtJG+N^dvM{MONgf&6t%Kb>%yiMvpf^5s4{26B(O"
    b"?U0l}z{s0Pi(V9Q-{rnfyAA1zk|;96Du0^@=>se}t!f|krBe3^YBRz%ALBLy@K10*!oG%jb93%_UqK%k&hnK;#A@l4hgvkz3M)_Y"
    b"V$`%PqM}NmB#zy35izu9Q=n~xN_9N$L#@5kTKgF;dkit{$o=j{#)<?LY%bKu#L{wH=A$uf^9-@}jTn{x)#*6iSgfR;*RsSY60qcO"
    b"saSb}+KjNx$GFV^{1e=du&<%+qu0Iagi0CJCd=$wY5~TX#B>xz5y-<{tvV&;pd(+DmYEvmz?Jo$^yH8at;f<YIWDG0bLf1ovW*3Y"
    b"oWcPCprNgWv2~QeEs7St_*qGF>!y^y7FVF&_avr=B0P-(8HPQC2p39eD7P+~<Dz9eeYKLFgEu4kFMu}#dh;p#NA%_@{Ow%oS>h)C"
    b"ek%~F(&bE&SZ=sdVbmqfATi)+;&10M6-(6M<ka;`^+4H2g4!_=n3aGy94s0U#*DR3CmOV>Dk27A5u})gspN*=W+@`8Jmc|z51g#Q"
    b"?U@X&>xL#$QhNGvEeYU^l0tx(=+eb@g4&F*KSgZ@*dL*O1Z}RNzN=4a4`79IQLb(XP8q_bD=;8VD^6E@MWR|4k9dt}4uxM%qq61X"
    b"^$=B->G}8Ak3lCj+D`ba?Q>v<*j~0@8s<qQoR$4SzkpaRrK4-<QJKh{W|*OAS9KtEs#zM@BC>n1RlMnN?4{-N9Jd*Pe~jA<z|CjK"
    b"AAy^T$aM+jdqSDsWTy(1D3s8O?bRcK>K7uUbV0I`qHpnRfw(+}O4A<(+KM(M&v-Ox3u1uUCkN!W(C3N_V-TSZX2@b6Ul~&=o<xv4"
    b"p6jkQI&^n-7>87k4}r!n7xQ=&$xajxhQSrOT&Bi{v&Hlrxf!8<j@%5;&4<_@p__}?x8)S>S6Y$dxOgq2!lRR^foiuq^%}H?UcAzp"
    b"gt8WI(l3ji%_7T|ICLHDxcL~fP~H`Lx^$mZgt|WIp!CQimAQ1O(pnn5(=1!8qtA@C(w}=z$`*OR(r$HJL}GC66^C~aXLW_mkQqLP"
    b"uv$dVF`E&z`4qJoV1I!65%e|8Th)APvuF}OL{yUs-GxO}Qd_HS<2nlMlv_gCyTvDf14Eu>S=5q~x>n>RP~ReENdAzTC6^C-To)X!"
    b")<YSZE5q}nN-T^91x>(4X;8u=SB@+lvg2X>*n?eU<l(~&w=qOAynU1>gZ3gfn--f;{)=YY#o9RmZbszhbLeKk{t@&?<QIYW>X&91"
    b"#jm$XmKl+QEE*4UIAu{f4iQXw(IF~w^IJ-JHm?RvA{_H{-6B~{_eDOm<&s*k4auc`k~_%TNOmgIM;M1fWObv)L>JT{Z>Lm25;u#h"
    b"x6=qQcZS9rx56lzmuphZNc>?{uR7W>daVJh7SMClW`u1%#%%`RpWuFkeGPRdDCrS?g80D6T?>1#ibx{lNGO(Q1Su~Qf|pcb%cktS"
    b"RPVOrpyW8U5-;53#y=2D2HZ^v5b}Lc4%&@|Uehg4u>{kWfmt9FPWRmIJ;GIbI<ySMZuhYO%M_-qw}CTHt^>MhQSs2Gv4tJQJ|tjQ"
    b"tLHgj(-G6R8#qfofNXZm5puQLCy?)mWo2Fhyg5BRzo->39m|ja9&enkeJ)lg!v(K<@!S!&yUG6+8>|ww5lK<;(V6^kHyGm%`w!L>"
    b"_HpcGXs-&Q@<bdhqv{Iu2#nUtcPepA-EDl&v?(2GfdDn;KHDa)g&eNp1;#j@JTyuq?T#Q}B_DgVB~9XW>GzxfH+SSvLd%Q(6uQ~5"
    b"%LgUcfj)tLNABowz688e-t=jj1aWAfM=&W@DLNIN!ka{svKiXTrw^2ImOkfJ)(fd6amfnuJbG)Ce6VML=-x4n;qR?4P<&*R3Ilq{"
    b"k4uTilqkhjX8LqyySoVW!J?jAukZA!4bIGhPk~!HW?IDRP$u&D%3*c1X_ciC4`S>pV(}cj>F6W$X}8b8n;pGeRT^1+41Y&YIF8cj"
    b"CHUL9bY}}yZWdTxSeOL$i20zV-H=ZL$*V)6N@yy}yv%I{`;sD#2;}2vur+k;&dy~Js|WEgyJiPdkeM{FY!Ha~hxA6HaLw<_N$2jg"
    b"nBqb_p7GF!kgwa!Py^I^jX~ZzQg4YN^{eHsm?@jpm=faT>Q)ES32L*$mcSp4q+e0Xm&Ci4u%fOK1RqeF9X7p$v==<X4X0Q5!JT!$"
    b"q7F1%3LEZ7`QTr0SM)7@tGsTsq9M>`NprmptCa?;x;R-ZKZ(p<Dx7WNIT;oPLA*@XvgZ<Alv$?-yd1viKs-aFsttXe2q4oPn+ZE{"
    b"&>nufs<;bHzv4XR?m?Od;wcrTlIz;v#Ww|JQ@McKSZ$KkESnp;_^e8p$0-7uHeAVewSu0*HXS$o2l@6pY!tfAVVjOSW%c2n0w<&S"
    b"6!?xCeGb()T>__%<F_Sr*I;s)@i8b4aoW7cwJ&nZ;g-`5FH7pxHZw-`p$u%PuGdjUpoLLvq7>f*nmaJ!ImVu8(%r2VqxRd0JzN=8"
    b"uPU_t@^dI6@U?B1y^?Klb9aLlX8Gk?cRzx;Uxpt@v`yWAvW4W$DVqf{;76acGOw5H%E>;#Zg%ka;!Fbkj$N*zy@&l7cC&-`IkK8S"
    b"pMFPw=a~E*{T)0dk>AnF-4}kF9o2RaIm~5Y$?KC{QCRR4f#l|)i<c3Q7kXTEDK(eTx^jz3oet4RkivyYYs3w$vcuj?P%khA)DtG$"
    b"s;HibpI}rh@o_1of`$R@{W|C^*To*4{Pa(#ATOou5cc{~&=WU6XHxvcnO;=F)#^}~iz{n-Sd7E+V0sST?C1$CH81fy{QMx%V(CW}"
    b"FS#D!n;k#ngW>iRKFk*Tg$w*B>#)r5H}pxI{CfKxylbxhayZ>-5F})1;tazk<QZP~uzA#qII;Z4kx_WL00R96Yf*bOS4&C`XbT}X"
    b"8D2wBad18pT!u6W?~WoC4f3xf<jX^C0nvDdav8W|(AnQ>nEKIog9cA{ly(P1XR5OJ$hXP)pcY0Tn;GktcODl8RbAe+SWPFm%?@0a"
    b"lPm!ZrVfJViaUxoxVN$XirZ|!Jsxe-Y3JmgAunC4_7~(GIE1A}`5czWi~B7P5bms{6)G}uQ5Y;KoOa^4!IkE512SDsuln09sIU~I"
    b"!K+e0q(8w06|qP<Ox@;uO3qB1XoJdrEEDNiB;aW+9l$iJZKU!sB$48Mc*;{44?hOQMreI*f7|qywe%N^D=B0Zc@Ojz61}>GLB*$b"
    b"b``&!AU7Sl4t8$C^R29~LngJ?BA#J49lXbTkFNVnOYE^H5`Mvchc3qs$n6q2CEedD`zj_SmdmgNWlx0$$|_{t9jyZLKRi82DZj9Y"
    b"kXdrLdTE&lNU9BsYM(}~h|bKXk+Qh8bZ57B98BVS=HhPiE=JYeK?+VEGQ}X*xtJwtPTi2QZ38?dop}J&UMq1H2mILfPRJpzT6Q;i"
    b"m&GCqa`T2|I`Ra$>ChcBs?ZRHU_U@^I&_H<qAJ+!G0J<`@6e;hem>;av3Fv_eH=*RHm6$d5&~2PCTl`vDI*%4UZzED<lG$nlS?AE"
    b"2vHGDmKka-i8t+mFiBNP<Zx`Ex5sE!j|R+JEQ53g)DB9`2?v3L`@T~wMX2)c))XVenmdE2*?{7Va7YZVyKxLdy;W~?G^}=Ii!m?H"
    b"qvy!Y4jm+Nfq=ZdkKF9g@j$dGvRBpK#(swmeR~VZzK(tKlYW|L$vdOlimp5DlrXk%vSuaZtL*}Lf+OKe7hpb0MsEYAR-3ovT9b__"
    b"@y>k0%eQG>qU*$JQ)WYhJgc<*<7z5;>&x}4!&u(mvy8Iy+ufi{@XCAXDL)Sp1@$M@uN+@Eto!12kXf#6Wl#i;V_7VwGu);FuSkc$"
    b"x_n$suOl}dI<y5UQU4M0N8q)#*Ku!G+nsE+R?P-fdL4>Y3M8b3;fH08vZmMdNGR9oR7r5lIvXuaRgNUNPowye$<5ZJHNiT%!2Hg`"
    b"8A!W{-5K>AYeEv0r0vbnx5v@lN6d4+g}XWB?Z8~oH*QeXFpo2l>J(uy>nE?XC`WEw<X60xOUl>fN_r06?ARq1<y{%T*AKv(j-Hc?"
    b"nn{<;dJBBV&Zq&<!|TwuQ>p!&O4Ub8!(GOIEd;7~!}v0)M;yb2Qz_AnE6#d}ONXg4X4g2)18L@1X6-j-G9%fSz1$O6-r~q1^JB`u"
    b"Si$^3tyz2KE2sAU8mXoAR4x`p^b%>&+;co~{#Fgr%2e0L;t``yRg~O)v6__UG_F_EbL8d@ot83fTAju^E@3x!@Hn*e4B1bx-=Q~U"
    b"?su;v-#Hj)KMI+1$ty);5${$02h$43fTB3rUSj!`;DT|dM)11q9jR<DVvXiDwbL^1N-?5R=)^v*!wRpuk(h*REe(r^5gAk}k@JX3"
    b"z0>o`V)34?^jaH@CFsK4$B<DKk&uEuvLR0sFoUDBy)a5)7kg8Vd3hwaTu9FiU^WXddgjIFRRffj0mvTJM*~1go(~2vn+0T@;q7Y%"
    b"svk^i6Ue{Y-Dx!ed@pS_!ES-pn%|Y3Rwl@)CI2f;YcJ~3&gsbjWJu5(^Dc=>AZ(Cum6TVDy7D|Ufx^?a%>Kf9EP)JezJ$5F>dCB4"
    b"l>!;|u6qV8S32$j13PKhP-GS4CZL%dhRrU;ZDcpxd?)m*4HLon*b8ltoJyQb4knIFhGMWxnG;gW!w3#pHejVy3GNKG*>R&}6gNu7"
    b"wgfI-*Z!m%aK=H>4BTwUDLqOkBi?-e75F_-v;n7^X$IbL)6tegT*8(I`<?HuFQP`}EowgkJqxmFJZ%AvEh6{3eVOl0WgP^Sqq@CX"
    b"M5MWN@&t)&T>klW$)Qmh-P7T$evuW=k*S@?PFDHAXGt*Q;G87Iw@H)j*FAJ>+Sz`mh*fvRcXe)pno3Z83w9{1%FEXI8oV&{G~L0n"
    b"5iW<?R`J}K3CwN-8j`A#IAescGy)mu^k@Vq;mg7Zrdt6qzf2*db3gxL1pC8|ui^&cYEDKlyA|ZzS0nhP5o}EDw_7iA>mddQk!a8x"
    b"2f7dm<tlVp(AEC=ifFm~s_Z^bU&P82rGAdDA1vnxHkejap;cVY$k4Z&6JL(Q5^`?2BErzo>gXg+5-|kSDPkYWfDe-tZ{K(ls}g0k"
    b"(4!>CoM5cg(nA<c1-~;lk$Uw9JIar3$ZqL3onSW`cnVdN$5eF3zlOd>>LN3G)8UgKCDjz#%lO4!3=z!uO*a69G~Soj@po>B{g@)v"
    b"TsDO;*$9mKd;Ly1ec=xkU;O1`N@Bnw3lR;U)u9jTgq-Vz#0E+G7Uwt|$!8{z5$WEKsRmJQ&B_^w6^9G2qLAk3p{CXcM}Ob9RykjK"
    b"9+(D~#<uI#nF5&)VoA3=qy!6oLy@CSULxEuhwTYXGlhkv7j=T)bOVGeyY{B|-3q_TSr7P2)7WLgZ*~KC_9>^d+;HWo1;{u&Sb#pl"
    b"$pU6KL54ofC_m292F3nX?)5#5siT|4>nIe|N%FBp+cxD2j~L3G9aMKQIL5EwMzVFaUo%bawZYDk$(PX?G5&&fUX(}^POp({iD9|U"
    b"t-7a=8_4Sw2B}yhYK}c(B)N$%<hxTL#_@8D!*Ou;zzWWyeB4Cx&W{kPr!qh$`cPyL??%V(-6}JFW&xunXn0dmOJ$+dr3JV-(xU|+"
    b"k!L5lA!0DQ3CJo`9VsZyKCyxPYIF9{28n7qqNTH+h7kzLNb1e3#80iz^>O#b)$ob|A@`r0ClY5doC*D2gz&Wd`4XcIv*;0el-%5^"
    b"qAq?pDKDrcNyP@lKF5m?mxSt(b7Ai%5U;6flC02In`nuATwIjE678pf`9~Vf(th?(<z(ozvtToNPa?Wk>Z!o0!lJz98=@G4E98)!"
    b"CG^daEfEg19V%K&O>A{|of*RHmMG0j%nmPMoeqG_5VG}RiRr-*a?C32<7^1CSps#HqQI@|^1Hv8LjJjr>29VVhhL7SFuN@{aH?*O"
    b"P*=tvQC)tWFW4_gj(gJkvL$>;DuswdfLzi69bhOyUt4Nf|1LD930F%Ec1$8-xKnQ=KPLNno#hDC_j0|wk%%-c;wp5ZjU70i9RXJr"
    b"^VZ73+BIk!)6FnXwVv`x(AaS!-X##JiDq;TNbiW_GK%v`EJg#5Riav(^Wl!DmNItrt0tB+LzvwXUIIj@QyPStOH)95Rvt_tmjE3T"
    b"q}In~z}*(mU5SkZYVSVy%@lNiKAIxI6w0tgs&Udn!WOX0iG!R-lPpc)W>%<&mQ5WC51KiF(#0~*TR5GohsF@v^jzEdUAYNXc@%MI"
    b"09<k>(&QljUyw^!`*{u$Pnk-$Lr}KQ#ELbo;8wa9j&OPHWgu?S6JKnIX$^_--ft$$#;HQ;?%>Kgl}|+qx$G@#Vi{s%dEm@7oZ1jp"
    b"Gnt<)Jq2WY+{zb$8yNokm79NN3)78(DvzcCa+pSCcWZd4y6U4f;Pcw3Z2c(Luvvqio2tyUwd;oeW{n(t&x`KX&~dn%uHlKTMa_|5"
    b"F1(>pZ&%iklk(SMPIvmFC4&}q%t4ky)X)`|3<(N(aCe?J?J7j_cMc_2yJTUk1QR;6;n~UbK};hRS*xstDfay*UaY_%GW3bEy2czd"
    b"Bx?;~y~zCr1!CvL$_3&P!mNE+LTBXV>w61sw(=-}^kQIcsMI<pCm2~Poa*%Hw6X}yIgZ-uL_0Hs+3f&busBZq*VMt?%^;U>_pBbx"
    b"zzBMthKkh=x-DhbW#{a3JHU^zutO{p`TuSRv;e7^#sh)VW(m1c{jVj%ZI#iCM}Gy<zn=MK6a+)W6_rp)eD2p8J_*zCBdDORu8WFG"
    b"BFmUY4eb=l(=m~C`FX9q)jd_5X+dPxEF)hK#v+&8>74k4hq5Euy*GbPH<J_)e}Fcz)JLf;%%D}LvU00qqni9W(sA+-x477|x~}Xp"
    b"qCA6cM(oi|ERiS3>08KCaq|H?iT8`xW0)GJAHkCaxd6W_^6hSzU;%4Uw@($VGZGf$R1%%z`E~ga*;BE=U=^0Tl@<xvi(7?~1(hh)"
    b"kG>k543->s=u>DU77LyH;-R)_+K5E6BbCL#EA%O@KFk>HZw8m0(rW1=_tiRt3Sd%`KSGLim|&A|+9taFWxEGEYn`2~tP>lU(Fl;g"
    b"xhbSPvq7?L%zO?;FdpHFc-0EY4^1UzFoRsTgr`@R*xl1djW3aflVgjdSU|WiJDM9T9VqE#uCQnuQ}eR?!;)-PjKfXMK&>{N`}tle"
    b"5kD%^FSI)z8Be~owAEw$)O#k+omKsX`dkb5#n7u@p=$U>sIXV!X!ozo8!^H{{5ni>DQ^yMqRFXJ!j+|UhTV+dkDB!tv6~URsXr~K"
    b"@1ZvXd~*%|KJlPFeQq8}V(XY!PO6A4(F9o-IUwYl!)p`9Xfr$67Rm^@T1@h+=yAY8?z#G>eo*mo8(iYreY(G2aS~*&>Uf=L)BI2-"
    b"tqmPyt(s=eGZ}|`4}1{4FUR3f=smA3C}p@))C9DjsWOp^>Cy#w2HlL<5hb2duh+nv5xp;S*WoqrW<Y-pd>29LXH()+lvt0ZBl(|!"
    b"M3DE)bKq9JT#}AjK89DV#8t7M+>3mR#O^5_hH)#cJ5{SfJ%T17m33x*^6a4@DWQ`7afe}McqIsDeCTOITD%ckDU+g%3M5vt7v(@D"
    b"a<+U<pqg)CHQxej-bUM{Z2Eesnc{j?b}A1&Bl;_d?NBWgKkaqiOZxoesFqtct=9|jcY^TBY8wH^?ChdjRZT`sXRo|cgVWes9`Oc+"
    b"*>C}%6hkwKZ<!Eq@@-JCL}`_iVHfZ4<Rdv@i-v_GZHUv<Vh}HZm|4uwF0G<71DMGIpBuo87BHWiz>GF97md*6Ox!MKQaE!R6u(Ge"
    b"%eH{y9Ez~koWvWirbJ~|Aon8Ia9EZ#*d-GBTIJ=R%l?#7Ir}6Y*z=m&B?Q@RPE#I-78>%P6guN!yi2|#T8bE*Hi8a+B|&mifsU?~"
    b"02{YY)n7Y{&aj%Vfi>SkYu<+21uOQ$s793gK;U%DmvB(rYi8gXv5Mv8%L~R{UzFKlNvY0QVy1$dU|hpL2vdVnE7}Q<rcdp?2^QKi"
    b"xhLp_q4Vo;<x~>UvbO0cB=bF`5;+%~C-Ii{f{R1o6~Y7rIB%1-j7!=;oB5Wkb-;3I5uLy{6aJ6kn-RbH*Z^j<fVpUbu1(;#byaw1"
    b"S`T44q~IpEv%n#AP$FLU(wb^0F3S;2FZ^;%(c7W4)i&$w;>3CdvtN^ayK$K8tqBR4L74HxQ5@wz$XAeN^I9=9^B`P=P9|}X_9`fZ"
    b"rIG3TK%K&j)J6_#c_<O`!Sgs<O(($3g#1(BW<>rWaPv0u&NIK?W(asVzfA;5%x}E}lH#?)J>L*5d`+f6)}MHpmW*kt%T+|7C=mRS"
    b"4D$^4&em+O*E9s{{CyHFX;YU39+Vs81{fQO1EZoPK>4WJ(P64T#Rg4mp^thGbVxDN+EaN_Jurqe4Fls6Xv43ilpZy@c4bYSnZZnU"
    b"Fkdl*nJn=ILzvML7Y)%V!?z{IM2|!b`hO`?J|g?Ya1)KVvWMD>1ATNaBkuv*>nb6v#VJBUT2Lxt7E@onxSa_?M+pktzG>(@_Tm<x"
    b"g{KUJ<6W=8HH~|m?@1NSC;tU@eJ=;E=P1})5nzD}G)`FUb{Tpm7$Sh7v<1YEjKs6`(h57Vftie8zF`G3nc;IQn9&T^tkBt@_vOVU"
    b"9q1Eua;9c#&9G5r6$Z03GrzjL&<i5kMbLS<ylARrKszb_oWvX?)#l&fnU$z!Hz7UTjJ@x)>J<vo>10Hh9!_`(uma`YsV@-U8QvMF"
    b"kM?5<T^tFjJui?hnjuNY1TiDDdY~h76VtUdc47!KS>ii}Fq0+BH%wthTbQfH=uFYOE6@0GWWbtwWkcad!U?_~POrlF^NVXuIsUbD"
    b"@7mInmwN#<hk^oc*4D@=6tg7%#m_CB)6^qnO|zDGth6Y#;o~60rA8~ah|`JE!x&gaL%p!W_j9Uv%j<O;_scLlMd^da+-#K?KIcoG"
    b"*BN*-p*NqxHxvF(;hPcvCHS5FSABRL{G;oERs;!FoN5?)8qJv4Ij6eYiCf7;;KPOWxz!|iMzLC1fs7bFPqF~wku(^sNZ9TnQ}7M$"
    b"6M4Flbx0`;Jdut`gQ#<h{J<gOHBE(OCc)ts=p&Jo;X`(bIfZ<y)ZiZ16e$!s?d7h?H{2q3X;Gb6!AxfOiWSUc2J;0wn9&gCq9r=b"
    b">+arDf>9?kS;~x5^iVytaJw+T>|f4=mKG^D2O1GqLntmlOQ(H>6iaa&=lqex<*>?0WRZJCoqh}|<EW(FX!3HyN8+zC!7Hb$+f*s1"
    b"L5vC;W`O9Vw_QSws`g=y!1!#3Ru}#m?^+H7ukY_-I`qs6W-^2Mh8@ggh%eZ|jE1;qht8F^FER!LEu5lsgo+<2TamE2W?HD_Y<p#m"
    b"DZ5#Livr@0MQ5t62lyLhIl~T6RDi2a2^p1wWkwXLo47Mq;{!tv<zQ3rkd+N@LqZa|^ogM0O3hP?Fgpfa+{)nje*IAcvy45t44uv}"
    b"XyOa^78>pa)pD1Py~xj2*qIT`WQDI7!Aw>#pPRvqb}$zW(HYOW=hbw0M4pbjT=@bmEisY%KFZl!US);B4Mpts&`{ZzL(rUxcp$Xb"
    b";@h;T@BtwWLriGS><t-F;~C@#EB+P8$2A5KbJSc*(oyi4<}kyC5}C2{y%P{NcX^M>)yLiBhsw6HELSAwWZO}#EB?wVJ2Qis?C=#c"
    b"n8^<28-_5WCCo)r>>O56g~)XpOpi)5ZIOLTR&ID%Uh=1Z27kV~V5n~N7rNyXltj*!=@7CiSx0$isxj(RrNO++nY<H(%AF(IkI}4z"
    b"Lon1vA>L#hAn2Q7srlKWO!`Wg68osVXU4Z`G1NkBH_oSfBq^9qC-ZkJF6B!L>%;<PGQk%tU?vlo&uw5vBbaMe=qyBgzcEK@6u$s&"
    b"DDfJQ7eY%Ns#96$xcUA?t`7}$A&+ZIwH-&mA}1nxI*ANLsZ-icE1x7unEh>?;E|?R&jgEd2Mj&ROhSo6Y@5W~VyBp=UO)skYpN)*"
    b"@2xWQ&N2zZAZ4J9a$H;73aM>9?=WRtSzD(DFp~woU;r~&z<g=~GupshGeW15*{?<L%6j6yhfb4WQO}@Kc1SeJqrRG3b+*D#%TQ7)"
    b"VY#+sQ{iN0n7rm67J{1=nVH+$-uP}>X}y~}lA#Zvg|=-C1M_f8+3I6R0Pn^W?-EvWHxoE{4QEiSFY#hM`V_AD9$xb`z~*hlTh;+z"
    b"9qK9uxa3em4w+IZqt8^=^EtDJE*0twFojC|7?;NoP0wNv301;jHpRmuOCg*F$UdGaTaaFDe939IR_KwL?K<{=Gbs)cH}jACzGF(R"
    b"sST!)H~F{nt?<qsDe=yh${AeqJ-p^?fX&;8yIiNTcyP8A3&99Ee>n3H!S<wK^I3LEyUi;zv}EaA@~euNcwAX2LVQU1_`@WBCJ>Zy"
    b"eJdXa7?i7A<7Eng9RuAEPJ|c_9VAo+s`wC$lisH)#m}JnaOlgID+CT)Vt9LPt(?L&-@|LZ2H3ofcpG_F4Mm2JX>^fe%wmG*x0{w+"
    b"=AZtB;tMK#4jDba<YNxprgR4(X?s}EHBeh51=!+`ev-11XPc&N>$gcViH?&yP((oZEoi{uduADebb5x$M3@n{BnoA(VAHjga*Ee{"
    b"5wQ6hV)HiS?O35N9MyH2pqdI?5h}on(CD(s`L!D;asNUUgG%J;`cBY!H3oC)@fV;Ckv}H7h<nwW3@$8|ks<E!b@-B~C(3tuf9QbJ"
    b"o3k<a+NtJ)IF`__=DW(v-8|mvjA66Zhl_X6DPZ$O#O7;|&D)r_hF+*QLypLiC=Zy9qEvDcq_=!@&jmJhCYZW43X2t<&gJMiWgmI="
    b"7;Qcrf68$qA5f41>Hb-Rm<zrkKk<Fbz37znu9SL^-=XP4?oFg+_ne2|%JM#wlCV!7gh+w>5TTrFYvmlU`66QTHOS^|%v;F=f5l56"
    b"q@*i8dDSBmf2wVw*zzCu%Gn~3qc+78&RM_A5IUV>kqv1%qnXh<bnwV^O+uo!&J!Bo;%C*$RTvq<AO0qaH{cOJ@v2vB+SG8$)=h}u"
    b"FhSbw2pv87ei{kekZTDPx!IMOL)w&Z?P@x;fSFBTzF-408R0`4n9&HAY@iFO>RlxOY3YMQILbNMqL$<2AMBa`yAdG5hA$DMN22tX"
    b"oDBkCfnSsBz8vy}WVkIXNTJ7$a)L_;hZfvnGBd%WAp1wYH6Drwa;OKI9ofXC8xa375pab0AVXoYx~bLdmAmR3v-v7$^EK4wZP;6U"
    b"jVDa&l^|1XJ%&UZ;zhD%GGZ;Uz2x7(8|uh9Me)j9Tiy2?Kd0V>KGZ|diE621<<i)Y_j4V(SjSLLa<d1h^ntW8*F(}49_pYC&Ry>o"
    b"1uSSIa;xF6Y-IbQp6d^8=GnD%j@f(_wD}rp^EPbO%^&~yAOHN{|Mkb;{~-$~(&fp)dvJs`kBq1^{IA{(3>ES-Wlx6iE}-Ii_)~t;"
    b"lpi%tN>hJmJ`rYy1}#$@8<=*9bBS5y9vxDNe5br6ByA$vHmk>t^p}Fh%}=DUK*FmP$FvP-w6mQc2Fa~y=6C~|Jne$nw?D&AZ?e`1"
    b"OVh3#Ultg3hA^__!#JR`eIY)kob>|?zK&@DW(1hPK0tI4sy^il9G_FaFf!|%0|OsN>o^u<g9N!PUbR7Njz-xi*XR63=sTxXNlwIp"
    b"?6O-GacW3)%e+Y7fa6~|ro4~e2}cX_DYT&<zEc}_8Kas7rS)4q(if%H8nv@&{#G%&X06iEgs@je@hl^+b^caZnW8uaIk?3OWu~mb"
    b"f)J*c=9SRRL(~`MS1kc-#SNj#eY88;Y;1cNhmI(<pA>O;o7}uEWwFW$2049Qp=4D;*U+3j?66QHBH_sWtiKc=1oDTt*kp7HSTeWq"
    b"cqWK#VuXG$w!=%Iw<y!E80Yna=7g-wCT5-254SdFSy<W5aPZ2*W=2ou7wIT^g{j%7<C9>M@Iel~<2Ff3`7J-1x0vFimMjrwaECwC"
    b"0YOwO7bY!k<GDi4_OQ^ADwIcsee1Ax<emsB_7E3GY%O#oOh(&I*N8qc6c&dS?nt{Z7!S3`(WIPZ7PkGxUn2O6!qfC__pMQ=?0a-n"
    b"jyC03fymjX)l!9<JwT9D?c&6Pkt;#d+uU-oS~-2l54h+SUo0zt+$aV9#TQr96QDIqtG|V(U;ZwY_S+XbFg17lW5f<E<j7%a2Ip%T"
    b"nv%#C8Pmmqz{n2jP~~uM{*V8A`#*pD_0NC)@%KL<geL(~AJ1d?>;LuFzy2pbu9nUFaP7#?{_U@SZa>_|x&G^4fBmQY<KHY*nt%V-"
    b"AAd&~?vMYr`2|*X9nH{T{QN{CVX?!JtfyEL@B8tHR~!BE+j3aa2<GMwm&;T(`@qw^o%P30U;i?@S9vgsA3hqN=f5j11f{wE+w^A<"
    b"ML+j*zxRV;`nPiY(dCvxc-Y4J@&EoG|Mu7BQtdM3mK#AA*ZhkA@sCvt@*$sCh-Dr8O~t?P`<~GTPt!_lul&Bs1lv@t^((Ey|L-5M"
    b"({tOqz2&~6;W`}c?cuAHEwRkS!6ac(sIDt`a@U9ZJb|GF-_5xqhvOKud1MKg`dZryy0|1|jxi8M-c(*Ly`pER%;&Johq&H@wZB&X"
    b"^I8*m!&VpDs39ULe&TZcFH&c=66+u8-xvU`XbDWZniKa{jZ=Jwo?e0<uErJqpd)VW-c5UG!!~lS$glW#oaKK0VxQqMUjSx4MfM)B"
    b"-uHHYwM?Gkgtx_xrO3z#^r}$BvLrfct*#cgm`?n~yEFg|p*hWIa{-0AfIG<Ds0AdVP4IW`j983LPn#pFTVjt*L1&xx88Gt&Wad+7"
    b"?;+dw?JlSY-@o4Rb@qP#@sEJm8me{6SG&n(AnUnU-Awp-asZuoUVNp(?83A<$(yKP`pN*RtkyRV+ze?}V>6Y3FqE1up2$z3nQve-"
    b"AA@@j+x~j%zI7cb*O2|{R7R9l?svZ=BMWkDQ2oVeU)X?#7rC@b7ircumYL%-sdjL6wzQQA5FLtLFNS@PXRbb`mrG(;;y`kB@`9gY"
    b"Gv5GbK1TN@xZZ@bXYb_IDwlPdWAcCegW>%^#(b#<FXst4D2DrwHqf5>$OQOqu`2eeGbxi?K74nL;dp`t22~^;>`VvrO4H#wPhKe_"
    b"aP{Hh@%$8<`35-iF}gRw?d;dPB4C3ogm#eXrc4brBun1=7cV_Q`Ohp;U9EB(wffeHoed+|giHsgJ0>L&%_|#h+6sHO2W^Qh$GL57"
    b"BV>znmF@HmKL=;NfzEsk?@e@FsIQ;WNe2{cS%gHaaf{Pl(=xKl5Tdo54_*M|ua#Da)+a4YMs+}LFF(<_L5>sMkvT_=04GBZdz%sR"
    b"ra+!s6J@)3@8?SI`8$3J&U^!%`54}t=yt-(*fS{*cB>-QlsiNp$d?2M+EOB(A>b<B21;!UBOt@z?}7oQ(y2#J;KY)prRsV-F4YDt"
    b"`7G|pUKg`bK6RSeCrjPPu~mC@8$ShSzJbns4DU^J_teI|jR^-}jGxlc<TVhG{NaY4Ypl^$gt_y9j$c-%r_B$3pu0~5)pH&v2Q;~n"
    b"V7Oqm^I!yVRS*=V{cqdynW{sYFXM(nkG+eKJ$i!;rehfN+A_iM44(N4KJz)iH}Q39t$RF7K8I9vIKJls>uE;FYuQakZxfjyS<jBy"
    b"$2=QD;tEpW_HGQ%1SN{UY?YCI1~Ck|GZF#<F}mr9RGZLqES^ml^@9S8?2k*MprwwniNSqU^|5m8<v+!22GHhH)MkMF3F=4C7cuW1"
    b"xVx_hT4LoUIu_v&g5U?9I^Bw*U))1fh(i#RrnFgwxTy94j2NZsmmyJKNean(n;2*;tP~N3gnZl|a8GL?w*R`_VoNj9VTj9>l$RO#"
    b"pjmtP`9gRO)eKlafocY<=6$e_Sj{D{ovGvJNT_6sLRl3NV8&&TX1zfuZ#t&Bg9@iZjZ+UB#5yQsa@V>*vnVob=2ZJGi~^-m8#oi$"
    b"rvU$PJ(`COgL_s`f*eY-2{VuTz<8!R5=xh7H^va-r3LX6xEYXt4%`gL&4<t*k(;Z~@A^f%>qpClrJ?`e`auRK=N{Gb)!LA!jj5tt"
    b"7LWz6ZoWO`<g`rsbn!JKcWESV862#4e&UwMO4P-O5F;XSA~*Cj^pJ3ttG4W}Z=wl6T%R(uC>go5X-J|0Mms#`ImPD-<2h<Gz&0P_"
    b"HUsdFa6iJnh<d*?>K@cXeqXgb=?}Ehmj2}I);*z?(HTT>ASyzzH_oQ1@Gu~26Z?_gAnxb$%*bx!AZ}LWwg{trnFeC@F%gkaxyOAn"
    b"0CGNfNJb9=)t!JA1w7aDVC~6jcn;W%h|PzP&4BrR$d8Dx0q%vfv@ZmC7@AoZ3xUokC&<&9&^J(gh$;ed@T%d*lK&UdJ&7r?Cjm~L"
    b"W7~p$Ce2F=ryAA+TT>6+)KB+z4h@<6(-ObG7&bfyXugBcd;#K{2)8#~e!K*dJm@i$g_j^_iYzFC<uy^4Y=ej!Emz4c_;4@>1VN1N"
    b"#(1wTQJ0W|jV&|`D9fjK$CMe=v4?3`$kh;c>$!6j!)-*VGEP18@S^FAv<Y*w@ADV`9IF|@nvc+$0q(nKAHiP2dRIN!s%<4eHfP6T"
    b"n=)w8dF53;Z29&f#7BI&#A8JYHzoR?adShnF}i~@d#t!W7UA;j>tZ8#pCOp*YW7(jBR3V?!Y1O3DC4!g{v4qB4np$<h;Jg?_Imr-"
    b">&ZoqsM;1mq4+)8Dd*yn2nKR_cn;CmkmoK3a|F#MlFH}>3}=<~$WE&t|2aUL-{35kzc`wtw$Oa%?@_7Xf`;+9*J&z_&MC$4JluKq"
    b";-6wQBUtkhS~I|X7wse1OIYt6G22$JO0^#6{$%QMn%tmYf4SMCr?0-+;>$7Xtqs}?47mGfloIT^X~BEqTBwn1S>1XFzcgle_v#f*"
    b"et!B0Lq{M|?6st8oBcUJ^Bsid3lQH#xXrddWCUSTX!L(C3OI0Y7iOm8`fZbpmS2_YDI9Gfz@dfryRxid#>@w3w5G9jv{f5xKdwyC"
    b"RDg5e5J<5?*)Y3tH6tfQrTW_2eh$!l2ch`_#5WQCNGtTW4MAr>v2{_dvvm8D@+`}<on$1JQ1X7^(=ymra!dEJrITMKwK#3=P;F9z"
    b"#^4vW5U<IR0ZSbl*0A&IZm5q-80s%>?h}OOI}ptmFun<K+uaYzy+Sva94Bevw#!<I7N@S*<@U~j=OX=cI16=R6%z7zcViP-O4ZaJ"
    b"0n0(g?y;+8B8`n1McTiB!PnGg4G9xvA2J%34mp>z_x&89`3^+$1&nV(+%q%17!Ltgr9*k)xQU|@QT8O+w0zsG;ZeZibzJ(EHvJ<1"
    b"|9ipORz`}#MDig{X<>X!o_XcO(&R}#yN`#<nI^kxvL=lY0cxUp^=&^#Xubo{d;#N|5PSb)-rhD}qeQo>z0FK#*jg`FZyT~Xj;N>#"
    b"hfJu>(g#QqLRy*o6sgJ7io_35{e@5_HW4e4Y9N-yb5B##uR1!>BWe&kv6!BO$Wi8j$;m|ceFE*Ja7v|cDLs3F+l;_J#%%`R<}>7v"
    b"z|BSEKm6<4kZNj{VWsBAX;OM}N@L!HF{;(Vr~#E=aap7Iu$n!b&6DW*)gHCIN@|&*B!@|GI~=sgWHPKrU7Y0V%rU6Of&KEX+#VT5"
    b"Mlk*6ht@(v>AFF?;ItGQruxX)vUrZ#jIhn8xXl3k6WoumFQVRjfu6z(O2|(;JbC*xGY`pPp;xK3B?mg;r#xFMI5f_?nV&%=IT0T3"
    b"u8=92@@IjI-i$T0U>z5w99|^c5obP_2Ew^SE^GUA$6%kz3XjAZv{Q%!pY;SQQ-<_xK|DunM#$zv%w_=nKITWr*AVYzy<YdHha6rl"
    b"=T>n5<N>N>v}|7#A6Pbn(s<dZ8cTMreOd;F;osWjOiXn;Ml81}6e<I$i;F6lS(q`vlWNBTS4D|MOcZ))wR$2Lw(TG>z{}!mX_A41"
    b"_)@ax1hpAqe~8))us=fm2>Kf4?SN?a1A;D7=9Y^)9uPH<+o0sJoTwl`w!|3?8Tb&=B>$bL83wM~`|&CNbK^Zh-g@Y(37*6T=}`Gu"
    b"tEDYW1BFfA-vAt7>gAJD8<KyK7K};*Pm~ijUb`}$LpCGk4<VZYv-t${BW80A^nG}0J0l$ZrLsnsX9Rr2mPzzw`>RK)78#+I7HKm1"
    b"JEluyr|lK+CQA_6j;VzaA$K{X8U+3ePrHhbR2XaDKDI?_k+W`UY+f0g;?>m92}1K7h~^6z--NimZTGYNQ_+cjf1Jkf5(+`4Vq;v-"
    b"%5Cx(mV&5igT#4oFlCb9+I>)Zt3+)+G!k1kO^6J6?1WMvWCx8&jX8YBG7W;*>h?St!X(WmdI6Fjz?x*0zQ2f1heD$dm#&2q=w`(J"
    b"Idn5%Hy?t3#BQ#F-|mNA?dNifWVDXeesP=O<P$rDB^j<PCuRtnRdE3M!Z{x<CW4{`W|^HJRyET#ymjSP#ta(|4JC1;TQAJqL~0&d"
    b"w#7tc??O+RSEQX%!>LO;hlfM%3ikACjl)ktn-TTLpv{2Vd;<FswYdg+J2QHIu|W2pf}E21ID(0)3i1R8A%va>b|{86WTEhvv*0~S"
    b"Ol2;z9~x*C^pww+!%8O)>yRZUt*vi`CVR&WTRz0%l>||OBy?+QhBO5(P95hOwL%k}R8YO4R2N`xy0ko=!#5-TZ@@PLe)F*b9`T#2"
    b"2I&1GexC%B|Fa~t{c#dZPAp4xTNRsD3#Bp<S+sy64-&-<&$FTM#3Irz`Of5+wP#=aBb8_$QtK7bod`)UF||*JYZu<9l!M*PR~-s^"
    b"kgw%|IM~omFCV1CxMC)IDFi*iZARdq<2D0u^AYk#;N~LoJrv!$2?LS^;{Bw>wUPxuMZ|Dfi`A}2y?J2<rVY){=Fu3MMyz!2zLtF{"
    b"_TtEKVJz6w*ptQMg6EI}wuR&7L8(37sT!dy6Ssiz969dYuzw8&y`oCod)fHf;&_hTjNr}Z=*<BCQ}mDEFJj-@j`mDN4IYYQ^xh5)"
    b"$i7r`r&S_xwLTIqx}cR`@hSxt5Bmp|Cy0DqxcBm~%_=*CD|^V<SMkxKm*cbPXCKTXTN&Zh-Ea;Y%I0i(7LPYekgZrL{HkL0rH<1R"
    b"&}KyaDQGjGHXp%$L~X9Y-rSD+Trry8niKt#^y|ZdkVVVHJCsn%1yLdFZkj_=xutfnO$ZwIcWo3^!VIeBT(Qlt83l7H5{-!`6{w#b"
    b"Ju-2c5z_1(U9RH2i9z}G9Huovju-m2e5<uwnqE1<ZARc9<2D0u^C9v_;N}|g-niDg8#4M@N=CEDSSS^dMKNoc-}4!|Z@KKKoZL2+"
    b"#o0){iQ@#NO};mPrCcg>cFJ!wOyQ$44c#wvp_Gn&Ii&b_S`=1xRaP&NADn6uKjzW*CljF~!i-wMuX5=wIYDkl=;jO9%>e!*?2phd"
    b"BHvDpb`MtMvXW>_g02N$jEC;k!xXekXVHEsM_^>wf_a~MxNKo>jVfHy?SmE?#puT79<un11zA;!+bRWVG7c=`&_w5bs7SVrL;|_u"
    b"|HdIxEGq*66cshlLFY>;t`pQ|gl#^>Z3f^U;eLdD4fUNvXge`lg<nyY-fI4l{NMj;?p>A~X_70=cgb~Vm)$Si&kM}9g^L;K+EJPm"
    b"AvY~8{qCcmx*Gy!?iqlGV=-02;{Rtx05}SBHNBq0l2<#WVzKRhW9POgM-6#=X!N%on*!lsoLZtL=nYZ#FxT*)xXZ*-ERL>f9Z0h$"
    b"CI;geEU3i>J=B%cG@j1{H3Aw=$r{v`${H^~%ZyrX!j=j5E!fYfuYuk~IsC&<WT<QD$DQ~Ih+FB+xo~<U+D5vmp44yLS?l%}rt5*Z"
    b"VfS#PjoDwMlUXgDLS@?%)o@*{jl4V3*=t|GquH!qTHkZM!b}s|Gu^bo=Y9yYV9+|z(tv>`|Lw9pZnbbUeg-cy`rF`TLNE8>Kcknc"
    b"@W<S27>9&ds%2=J4~L|pi|1Tkm-QYLOU(Du-ECIJStpFJQ$voZ4Pprdy%{5dE7qnHrT|KF#b*52jG*Y#)DC_%t5ZcNd1w2B-3?y6"
    b"$dfWRs?|oCu5n}I@E;s*Z*R^1h+Jmqav!@);O}97hJF$G=0U#8qU!8e1_^!LmEo-uBZcvtbdbh?hQoTFn*G%g9UdWAlTA=2Jp!?!"
    b"nR`YQM`D~0yq@^RGgLeirH6;7Y96T9_i)tuDiKD5ZF8y2hGsY^qzIjjTB%+-7C)nw8TMV&GQpO6xSwImHQZzNdRLRzS5FLkw-^tV"
    b"uH;}BKv|%jCH1f^x)P}Us>`BNc&HR7#I0Zk|6VAEYr;gM=>ktb4YgN9!U%bp*j5?}eIF{5$?Y+{*9?zcbHcJTbIECh2hp*9BEQXF"
    b"T-&Ao8Me&0<t}iUklzFTjQbkwy}q@x9IC@4nyIdx1fU6ZL_OTOoGu$`z8(-O3e^)1oz;g?TrI_dtG(3I5gM^6MUCBN|JP_xYwXAP"
    b"tR}2+&DjDh1sWHPEkb=zHD_cXzSF>I^F=~Qf@zv&1&C|BEH8k|j9hL*mkIk#=+DTn0Uy)*qn?3wK#y?6ov_y?ljeo|IOo&D(HdLl"
    b"3?R3ynRUqBGMnOw0fb?q>Z|pwqFxtsBN@qxrolTGHfzbpn1;>Pl*6b4>Xoa;%oGOLj+`%TlZmx(zpi!6S4ZP#*fQh33tJ}KaufJ7"
    b"Zn*}0i!i?TvEdhMEGC{28>fO20(*(4c|9_>9A@fn1xcWTg{pHTWi^l6R&PLkIMBkg#!;DwG+C3-G%Z@X=?{}^dZ8*RjrsP{o;RgK"
    b"7)pW-MlM|w7ZH@-1n*tGROotvTV~*L7r9K(Zz6vNehv2^Rm~Q9>Rri#iJsI$UXq$d($w;gyu91?ut%~5pV@-?4|j;nO;uCVJNLZo"
    b"PE9}QlQ#8#U@(fFUZSnor!@l8XfIe>VW%iz?iyZUtMbJ(`)04<eF&P^2P<b>IuSoZmKn3$11%HkTcDpYUxK{(iT+?<%|<Vx-sz02"
    b"B|>56k=Hss4#tX)zKgTUM)rrNrH7PFv}$x1SsZ85t$AbCoN_g_VneUBL31e@pXa#p9qKQuk@R`li^3WiqS<H-%UqYKt`hlh)`5oi"
    b"^3pBx0=vxM<pbztf`1eJGx&?x2gx?hLUS9KVHrO@IEzdb7yYUuzw9=e3F{4&<K%Ey3yTcHuP!&AdmAbNlzpp-{Wi$;pAUxGWLw1L"
    b"v>#^UHTBcbyoAB7pkE0O7!pzX#>>Djqml(?d3TY|<!87u<CS}WWkM{sApa7v9fRy2eu7o>)HF*!@e{aD^&u42&Q3!1)L$~3)?u6O"
    b"I}FC_&DN1C9IJJnNZZD%<5!v_C<=S82-o#y<&ZT+qwmYy$q>+F1<vR>vT^Rt6AcX=g90V~mrv~y|Jw`DGNZl;S|-$T5B4)^xdwYI"
    b"k&P`8ww*|QTI^>O{1B&_z|^U*J!8umT{V^*1-X!X7?Nh=zyj>Y{G-=*RL84F9C?RlBPn?7UD>n!f;+jaP3L56xf!p#-(Yr>%a-xY"
    b"8{LA6X=3z9Z&%cUF0w!Uh+Ssz_p!?aUT&j*1}_)UZ=T~(>txM6Vux^Yhp^3<V3$m%o&(9fT3R=WZOzI3IssW7f~CboyZ6ayJ{o$c"
    b"j3rFxo}bZ-KhcrWSR<^_7rpChGwy!8I|EEmHGRc-0X4J772w_DLA&NReugYF=9`dZ!Yp?{KVz0_pvRu!s9Hd8!<KD5r3zz>(l``O"
    b"_jA#$MZW?KKaG;w!8qM@gds=nEDgnFo|(u@+;kp_-l9yrC@3DF^^PS~)W^?{1;EI(E#D2Bmh&(J>}hl$ZE&eyDsjHRD>GoZg;*xY"
    b"HxNGqzJzy_yxZm)kek#%sfS}OT9^;gl(*$@TJf%Wv`b}XgMHuB<8dKZ?TSKgACvHcJh#_CO+T0>*VE^&EqBVed=U)Aty`ZYh#E)3"
    b"<Gh=Vv>yT|9#D0kWuYkOEaPcF*ie~nmvWC6&}GJc8@f!`<u>?d>~azOKKh&Y<57EucHyK{QBp-ZHr9AL8_kSrXMNX%rP9(AGz+PZ"
    b")6-W6>xLkmQfLg7FM5m59~wF5M6I~6%B?wJSW`2kTw}6P)O`;Zf|#lwk`)~d5$iHZ%is!gn7HU`!&)zp%M4xaVwVa0ZS2p`uOZ*U"
    b"ithradP4X$8Av|4MW}u<!0O$p_vntP5r)c(|6+$R9vC<)#nTkiSmxIc-cdW(Ty0vK&~%;XzS+L7l+xDvZ)VY7^S-<<Y3NZV2!n>@"
    b"Yo36R*po@QcB2f4@lwqB0<+AZ<sNF8VBbRh4Eh@8v7fwiTA)XyHybkX3#SG3`~okJi|5CIAeiOaNa39kmb98CICYP7;lfDCLb5G+"
    b"^?-=*KL31UVMbl;Mq^xBJWMSWxLAA4Z6APU!6uu?w9OsYd2Oc}E3;E0e6iSfHWv;1d~Ii^;%DeGW4{euChT$>{4;jB2!8Vz-?WuB"
    b"s2EK*?u51yVh=q?k4Sj_ul}M7mg~A=OPzZ4uDmcB5EYg&-57PunnLNz*=%IYlO5piSI-r<ej=RBtC7%YD;C%7FCV=DRqxD9)3Op;"
    b"VRojrPc7hD1o{HG%+PNmmkGMu#r_OkE@FSE%~^%3v5FbgWz|E4tI{NB&9{0whoG6YdP8+$p&29wrB@486kAx~8=9z1&vbTlnBrX8"
    b"?@sSh&<6H})y1w8OQkoejSuGN!u&m?bL@S#y40y*60VRHeN}g@i17lo%&>2wmI=1p#Qh9guHm*rQ69sd3CTpgE7jW_f>5e0MyA{A"
    b">9K$<kU)rZ9qz#F-CE_*%UZLa;D^*I(wYeG8IO*-$>*cq1MJGEb$N~Adv@!cTj8~GuI0TdT<C7m;qKh`d5JYx@3Ym>&TMkN<}-dq"
    b"E;IDo$Yp{qcd<W1my6g3DZ&<WP>9#)D3%!iQNFj&>~Lrx9ikC_ogNOx$qG~O)mqIc?yhb%!tn~dcYT_7Lf_Nr_n+uFKc9{qVG`7A"
    b"TH&a(4s{LGD{@85&+m_erhK$5Q86(kft+U<jLx`p?>0N+Qa_zx>YknRvlH?&e3|jzhc6R;`G5hQ@yk^MY+mHM2nx9yZJU0=m<(Z%"
    b"UBdA+@(5<hx+Q#pF2HK1j=%?L{b(dG2-&ia+lcP-_1d|4;fHF>GKQ5xE+D}UV?5$?dsUqlcjb(8fy`?`8nGGkm@NgJQIBQ)WJkJk"
    b"qf!1Dwal>PE^e8C-@^S2`x@%4_r48csOxOh{7gFW7>+{Xk`dpG<*Y2I85;Pr-pq+{+qlw#W~wKo^{_;ZhPc|W+awD6-_L|y&Lv1="
    b";EGN*>*m%+$A(foO{-mLP#;~5xg!MQVw|<}^07ld7Cs_+<F23N`8>(3ovjhPz%Da*xr<(A__xtNgTIJ<^w;*;Pb3#<vbi(mEp9re"
    b"Clu1LvlEgWT(NqHnL}ak->qdJlaW>2qi2Xd8Ix?@2tnF3BBhV1qRfa58SAEB?_X}yfPB!tSOY_RvUWJ(#k?10?B-R2#;BKb$Y;|D"
    b"`Yp7690uof{ES;>;CFG$3|wv^e+DkskPl{+T^qZSW=A7{J8EOsX6*lYZ32#?K}-ve8yXXOtFA-S6;e9aLJFf1ps813@`QoOI2{Wv"
    b"&+fcY7g0VMslm5-$m{jl^LzE6rG!>hhl3<79GiN*>w}fla4V;gnWjXv%TI5UpApLgvMq1iK`al*fzGVl!~B3;EKj+Bc?&Qe<xstH"
    b"7<y$o^&s4-2b7&Sb|+4cLnc-C>`QuL0$&b2CL{m?UH*OUfLlwiUd6-UN}Udb-fFZcBRk)1tl2%@I6!5u2VBFUJ&SAl3k*^qQRnBC"
    b"68*X~1En;rW;^AGsNA)ub*~qo<r_8O!adOPjoRaE@4<ecMzQo7>_Mut&1Y1NFE)X>dThOSzHb*b{65{pVn16U=@D<XK$AmsYj&?k"
    b"Jfke%_Rgg(^@qeHY;ZHPy*J8<0=0~O?AF`f6nL8ajC$=F@dPpTp6?b-`pEC?IhzL_n7f71fVz+V(^-a30N{@M0UVB>!OK8T=TqIq"
    b"P4MzS-w^PU55Rw*Zx#<-g1>o={_Qym>(-TF!V`fHeUK|;bLX2`3C#&jYxMft6mYwD2int`kd~({J?>i)`K0y@>LJop@n=L52CJrV"
    b"JziK7C;y1jzD-pd{OI<k+kTcl<&E()8ftTQ)3_s;+D>{uv6g(a6a%&)odp{&;LE_TL42!UKfv!W7lbGH+#uxuUk3i_jA#0V0sPQ>"
    b"83u5ntOhXrtU-|!{nY?^nvUELqaAB}pZabn$;DPqD7rf1OaZE?ewwb-;Jss+soOEB<v^CKVOL|hGPmIc;g0CVn9R!5yYQaKzOuN9"
    b"%;8YmmG6c0Xt%T8xPC03d%Ulv0MSJw+n6SWsVKr+qxZln)4G{Q<FV@N+4=Yxw+!Ho(a*2H<JPZl9~Aomw>*G5t84y<+zmbQACT|B"
    b"y=7^CL#{XA-wwv3NSYzb*X$^t407oEXEu~rxH%0!DlH-y0=pUq(y;X+?vNffii7(D#5KZjqls#T=|F45g|bS37Bg5lpT{P7d0dzg"
    b"9_NgP`e45$XYbxx3EXyb!5i`_Z+m`5^zHn~6VzkvCzURfl=&II3<E$DYYRnxu>fN|<Kg(h0y0d%ltBM_VF5;nUt3@p03Z4{{LP)j"
    b"-eZ|@(;tEDzGjm9vt>pqL22U|s;41IOQ@+rg-#(XF-EZ3soB0iDa1|<s9$mP4v|H{k54Bh>O&c7*W|8ZcDFx)Ie%M;c96zlWyn7P"
    b"luxJ^Ia>vFdYm<ir+X2Y?pJSoww0kzZ1qQ}89OFFqn80+0|{r7U4O-2X}mq*S69HZu;7<rfEFT~DnH?;JTl?0XZU3|0M(ek<7eUN"
    b"FaG2qON7Iv_{LVsO6o@b)p(X_JY_3_Z?06mli?j@PN6NkUV6jObL>Gw><4>~r_GED%stG~^Jul97-A~9%-udX(Y~Y%GnJr`f<B0T"
    b"+)#R-A`2Kg#DisC@gtmM+7ELa<2JI6;DS3nBR@lzfgP1sCR5r%1U;a8n89B`mw{c+f42hpScf|Y-*-Fz0A6<VF&NG7SvTL{C)fT;"
    b"@wV4L937z&nIR3UA3>I<(+Y0q2c*DSsV2rhGA^?emMw751Dpr<6g-8HvU35oDHHI}mhyJhmU(yoYRt@j*axzaY@ara@P(EWw5}#h"
    b"Jq2s}ZD?Ksi@^ymyN7Dv<g2%%@iS-{s6AvkM&I@q*y^En+MK_`mIv<CISPY5_!Kzh&X>StAm6s~PoWdr{H=#?l1KW{HE&Rd=1$ry"
    b"nuIAjnn&mDY$_-kr<Fj1*+@mgY9J_08BS>Xa}qNW85+9i1x#Dv>0Cgh$=y<z#}DxlWjqFH)jW{w>Jc7n?HbJMgXAnx!ou^*L9)sw"
    b"p#Jlj&j_(*cN%`YfGq>Jt0)%%JN_EBJaDVapfvwr0{ta$c_2^Q9`^gt2lwBoh46_SQ?(}{DjO^X2^OEvj|Q9n4iV;@&HJr#?l#r0"
    b"$J3Qw$LutW0j2}})zdUR4KtoPM~#;V@?#k(j}*4Ic9-K4u3CMD3**@;%vsXoVmW*YdTU}t(;-^uYx8FZgw(X2dX5+1WuVW++hR>S"
    b"@RVNxFAww@J;2#fM!fNB`0~JSn=IE1utgpZ5hTYhKa%L~NW$Vh6NZ5a%6PWB!N!+fgc?X`tgd-YUoT%hJq*M2oJJu&@E|31x+Hh="
    b"6K@npng23Y>K_~GEcgu@p)r)%*w`Pl=+T;F-LEY+Lb*kg*y0#@NGYG)yDa>ih8-_(%K(mUIWK<;xjdi)?`upi{~EbGLtix-endX#"
    b"A@{wNOoPC|L{!f7PK@Y|&7M_uX~ca{l28mv*ofj>TJ&IACRvF|UG+X?57A*QOvQX@3_m@dkS3G9YLLfNUW{XGTO;1DFj#>!@7E|R"
    b"racOS6v^oYndyM~xfr2gT){W9GUAQR<RpA=G%Wn-8TlE$Jn(zIQG?%Zz?TPpYT<C96Q<rWfIKW<Q~v((OK+KA^CJ(fBt4zXOHv9x"
    b"`Vmd1T`+kVcj`wpC}(;)phNq$j89^yQXm^jkJi(+9YnPnmWio9r&&;A*^EMykui<2K#esY)KO5LsZI94(bE@6Ohb12-X@-@MqvSw"
    b"T-$j+F^}f>p`4zO7pUa{yO9>jE!^@AoQ7W>Y#qPEE#JUt>ZJE^@7wfDd?4+vUQ|D@KMLruWA9MxroeG_CL-&adNeB#^ti*vy_ly~"
    b"b}%5~O^>=!q@1J|Fq;xnojo;c54Em8@TE6zet1iy0UntTE6EO7fRT21c0mHdaMfCe(<p9E)F|L&I{JalOlstiPs5NG29V7Hh@z1O"
    b"{M`T*eLeSN0L}D!Iv7B93or@*HSTwP{x2p-j|%x_0(Da<ttJq&LDB<E#;is-W033`%e3Rx_=7=mi&(qnVX%Sd-MWqz`p5zp32Zp6"
    b"18AfM!x?NMdK6k+Gre9n&ayblT6*6WBhQTXj7%SzrQ^ahcQpz(n~~WkwA6*}iK2#{>io&O>i$cKprE5+|Fw*|m<R6cJw}_WTUF~d"
    b"j*KRxed<MCK$ji6hO8-AEB0^TTklWcp_^vMcmXdv`dF*2@wZ2_{{WtGMmK?PmQb~Y_H0K_%Z{+*9DFF@ujF5QLWA;LfbTFKo4W{n"
    b"c&Nqn2hN6M^h7fsM}spnBV)rP%TF{UilcQPM`axkMDcZ7^O%A>&w6>n7R=kgP%tWGp2vkh*{zkK-inlf_qc<7V`ipc&MNbCgywcI"
    b"?CE#Cxpcq!lxli+(f8Bt-77Q5Zil8XowxpqDczhIBIujD$q+O>kA{%l5?mFG=0OkCel&#JX9<QO5FK3%A>Wo@sOay8K$G-ucTnOE"
    b"QcqS`E>H2~4r(@V!cNzzbcAMV`T-r$lL-`trI5Y(L^`2iFY$V&V30P(Q?@o;oYa+YKpGUPfx;k!CG+D%?nGoRK!Kzle0TP29wlZv"
    b"5V9<Dr&HZFgh+a&Asp+Mmc5yXMoK&#D|-cA2Kq>{V@b=hF7tQzOi`@x<$+&cHb3#Ay=j0-7`+%k9v0Aahx7Kn0mhF0?p%ykNF5?V"
    b"@dw>5Z>c>)Oa81=p&nOnVzO;`hm1yfA-5=uKbBCN8<x`d>Wp8N)NBMv<B}ye!Ou}DV5_WWBRkl?7Q2-m#C4@JHd-GYAO;1w=;F@G"
    b"6Q+rXKu0@US(RZM9-za6Wy?{i92w&f)_7qH*^Qy$fQ|E*HI}V{-5QOAcCtp!HUn_5hV163c%t-$HTIh8xitu?W^2HJcVZ10=IF*+"
    b"`hzuGD1Y6?+>TJ=r&>h)<#<2onT{G|5u25>V6Vb75fDyA@S3(pU#_PdZOjs>vz;rg(P;HhoHWx}pVAh6u%lkQo=Zoa*Ph$z(_ox#"
    b"e$d+~_(qVwX9OB>cIY(&1Z*WtLhyF=maYMh<`=~mcQ90CkKUaUrN6>2y8$#r%X+R*b?#^QHNY4(@g0AIc@DAJC4IpFnH@e9CA=P<"
    b"{C5km4Z1&<!vc<Joa!fbW7$o>A~uVg>Kos;!C0f&4hw#e$Uy_vW4auwvzmTmSpMv=z_Ezu?M9dG*a@GF#iD!SFb}zjs6WZ0(M*oC"
    b"#5!lWM*W#9leiUe_BLihx2J1V;G@Pn%_R7SbB0rtZhk~|7af~fSB?d3q65zbVhTvBy%;5T-JPD97iN%Q2XBpD=2X){A-5TVU8%4a"
    b"Q#M2B>yk_z3?aKEGEE>;G#>4|znP*i>h@#`h`Z6gSWO|DEh587>5J;%xhdk`(xmtxp(+GX5jL56CefiMpXWXI^SV?cl<PEj(a@t5"
    b"zSKqwXTO^e&4}Dk(6of075XLf*aJC~H#Mca&E5Aw<&_wuG3U9Pa2rDp`n>Hc^2l+bz2_@SZfr34dDf0@lE$Nc<D5BWPM!u@KA)R^"
    b"WeFLk(C}tcq^oJku!k*@5BtTi+aklAOgb|!d&_2w1{DdbySc{}ezb+gFZJ0LZR1si=sC1y@D5{uCo%uo&TU~y;9sWN!ghQLJE@xR"
    b"yLhr>p&qeY7ZVYfv*Uxdx@PL?%Js>qT<)`P(nmd^rP;$^PVwlg*|ZR<nXOE}kzm1Rp~MO@LJ~jNzp^c!!&zU)W_*S3i_z~9c%ftf"
    b"PjQO~>`gPuY|K!Ct2EK1hIF{FTt(g9_0z-i!VWSFQCy|+K{Gj=TY_<eXG=hNZ!t@q2_}Xq9A$kN@J5XDH%q9`9ewCwiD*<`Hk3Qf"
    b"`<W@=&91a2&rPABg8%yz!hUZ>W9p(Yc$|rhti(gqrFJ=c;5w~%3fRFUePXPu_BSb}2K&jjWcL;mQ~DXH1pZ}_FL9{dY3ykJ)N>5{"
    b"D0}KD%OhEcmIP$3+x_=x|Em32$xp^u{rnxPC76a*Hx-ylSi6K<>Zz}m(y1oQ3oFPlLqqKpUCA|X8CFm?vVY-|6*xvSdH7}q>rmU6"
    b"iF(ZTlO6OYcJkEO4rLi{8it5|8&W9sED0y3`=Ob%-&z}Y5;=Q6nYvcj<sr?3)axuh?3ra(=(9NSOmZ!@uPo2;5RyCW`_Md}NIvUP"
    b"g1q+m;ACr!_lC>oC(~n5dbDDkMy%apx!qrN25>Caq9pF7(swg9p{fzACQUxnbbesmX-f49yUgI}O<#e|Qpqe(F@cxx_)^~mU#DD1"
    b"Ch&qt;```_(A0KFc=8i1g9^t@UZo$9X?B_jCfCo7h=#YC^KKJ~q)>isXHn@;Adt1>5lO4j)Gc;Y;1LyWb9uug_-qoDZ#6uIF8m1Y"
    b"l84uW&F(%LZVtKfZUkcO%Y5$hhg1ixH?K!1<4g0iT&|pyS0<3z26`M;9m-cGsBYo!o@~Gl%6DnweItZ<EKepYNO@%I7mmy$8m{O;"
    b"H`_IeXT1N^QW=&A`K$-$U9`<*c2_fNPI-+L^;R`z>C6Vr_8me6<QnZ*1{LDWgN^np?C3s0g)Xec=5I#HeU~}1Sp`k@V|>yvr=$MW"
    b"Q^!KGe)^ELK!WC@4R|6?c*()MGJ-5tuzt|ev$|>qne9-@H(kkZ%^<TKE}CJV%idyO#_~EBv|gPjheiX*mTc~{q|-xFG^5Ogcu7B@"
    b"asSQ6g1lI>-tr)v^WOGf2>P>0wx{Vnf*}T~k4&M7J=wfyO{dh5X>%qNHj46IQ$h99&<=*u+dS)y6m5YR&r~|XUxS#x9GMp;ki`bl"
    b"Se?6P1evW64g{fBjUclXE*fFzi|k@mp)zb9C_Nq~v@`uHO>iK`J}aertFyDa*1Jt5gtp4Is_(Q$gSDE+gb(X_WQ56_t(#gt%`?A_"
    b"@L)F0Y#)|&7Idyd!B)ACSJda62%cGB6HK4G3DMXo3K~0wCgDk%@WYXLWdvEQ@ChTxYz6s*8DzGDTr|Xxo7j&H%@h4uL}QP~hIOr~"
    b"pM^W@^w_`&Rng6JCLSL0l5OKJd8#xqbh~VWCKsj;jH(ON7Gb7}pjiY_5Ysy8D=*)aCOc>>Af>bame*VaS!1s^L`HsgzM0q=%}{Tv"
    b"fxp7BzW3vSc>!M*{GWg?Gk&>i0GTZymrO7e2lhy&sSmCCa+=lGGn!}*&7kJ#*@x4^!bE<6DZ3p835;l8y*V2IZ68=L;T@|fsE1!T"
    b"bI=Tp=t#Ch+auB4tC|$2Ax(=~Fg7x^4&zFkhAA5JDUoS{Bc<_==i?P(`6OidAZGbB=)okvpNP&%NoGRg`8?QZh%C5vD&MEIanBZ}"
    b"erT%ERuh1ptSkoxu@ueRav!+>ZM_t?t`RJ;W#YHfC=nS_nkCNY?AAmSPv_XkQSkfyTp0P*i!(5L0*`Z;xgcP*jeNvJu{2!DhF;k~"
    b"79)JZ2C^7I?pr}-Gss0d41)13u!V<%^-759PJ9SE)66Wnayt3WzGJNxl1G!5Y#QvZ7Hc#)=%<#ltMUZ9vWrI3`X><DraAVZrj3-n"
    b"qa==o%d(yZF9kCJY0x8k1k*KV>{Sz3nsie#qTf(O5<Lf~6`+pjmyXQ~BgkTfPZ&WKE64}TAhR9hq9F#m^j_EPnOZi!?<jXuDdy8J"
    b"g2w0c*l28A5sAwgZh8ctmW!IWSz|XSj7G~plVdvlgaq?JAAmkvn0ZP@H*6$WQ^bWV4|$^An7A05sx2}*NQZ<{#oU|?lqhVH&Q^Mh"
    b"yXI<MSwI#Oe82*-m_TmZKxQMzMJo();W6!imT1v4X`3X|aY?Yeq|UU(X{3TujK=<5&$&9h(AG;5CPP<w{XF8S&@@-<jF&R#pgyv8"
    b"zgQQB2-|XHA0qaHx=d}@KGZR@Xbap422Hg>ndy{S5O!>nYie&ZuJKaA<&_0wF@b!-2C^98t_@^1!ZjNVPT9S#yH$v3)Sgfcx0ou!"
    b"AqOq{VF_sZlY;GWD;FO9any{mz-iag*r)O-S~op1$U*mXDt%$zZhL^#Q@`Ns?Ca7rVs@})j``o<U_~Q`4H|9gJI+T&f3S0j_Zah+"
    b"Uj5<Ht@O$YvY6o`R*=OE@&P-@YzVn%i9sW}r_T&jab8n9i)UETLc6ENRaE#<(a^sOEJZNf&WdYU#UZ@@de#@wsLqXnM0T|*3>+F>"
    b"+RVpn6#gA_`fc$8$>qMRi7C89cVFLqe`<_HoUz@Y&jD*Cb?V_k`L6LnWsX~qquMWCs@J`;ge<1`kR@a>g?z#mG8;p#T4QiZZY<{>"
    b"QDEu=&Y!W4GX4d3W=p5M&J=<?3U%2TtE5KodbsCnn6Wm-keG_!H-t1ZVRlnZ?%1D&wqz<@!1xywqfs%V>VyrJ*;?AYd>e7kUKwS<"
    b"V%+TrQ21F-EAVO>D;5nbt4Y$7OCioHOUPo14_QJMQ^+T5A+s^$sx=1H;O2yK)L+ht!PjF~vg<`3SjIezjy}F=N>QYMEQ#`f#JrR!"
    b"J$k%^{yd;#pO}lB@XD6`SoND1py|X0W)sxAHtOIxEfYZ{vb>Gp<|v=AGN{j<Y3jwVuF3C|HwT+3gujVJH2oqk_6%N`LKa(m$P}{J"
    b"LOx;)nXMsL%`rIV_Iu1T(CZ6A0RD_~j&Vbtl<3Y65i981P7WpMgH$fB+zOKcWTj)+C>I_*2nu*2=I0dZXP#0UtqWmc`ldkx(;&ob"
    b"c{dlFK&3SG@77S7p3y+%o*`Sf7mWn$(!qHFUl#m#;md;mHhh`!UxGh~#r8-UN_IpvV?46FFxR6`2E^T`H9zD+GWj5Tn^tr1OZy*c"
    b"`D7w=41VriSm@jegipa(KysZc{H0R3(1(R`R#1Pw4yGsc`WiICeP7rhN-!R^UcRWorFk^n!Ouy<&_i<2FBOGfT0s^we8dW}m_hE_"
    b"L1sh9MN16+sNKJi_al{^DIOpBqnM+nm|RXbO+9PZAvfmdC{Cdju@p6ZjT)0_zS`Yr*6Y2EN7IWw2UB4SGk-Sg?HScqqRKC9P!@wV"
    b"=1Oc#a(Bsyup*p6-ph*a^c&FL>uZJ57}rWJm5T@Gg%xBm!$+(jiy7p;9b`6yT(rbaAC#;)sR3OI8t|P;%2Bg~Xe8Q3=;^tk!IEs#"
    b"$HqpM30&jHW}DC|7jg7sBP(K#y?|o0ar5r2-qB25+fPxlSUhuKL5zjGv7E?ZM>8uUjPpe&a5^)Qr3TL!K++KTT1We(0c5ej2Mi#K"
    b"1>~*?WVV4^Gr}N?8QtvIlF3+9cY0t744pmH2Or^bU<%xH_IojQn^aw{O5dEOu!z~U!NSSu^y=JtV3dxM#dJRvhRAFMmGy(L)?Eu}"
    b"C(V^USPURYXbqM~mu<m$=6lE~vY%#x8Bj@GJ1{Q{Ad3Y)U;tSxAa_k5vkl~$5e6&B9?qaolejW#KV=2+nnS`78_$mm%to3sK%QfP"
    b"eOPJ>UR|KxpZZ}QYwU<x1Yh(&$>dn)rEN`ed2(RS@9<pr!@iI;1brFXjW&v<*{d&1RE8Gj)1pBu<uN1f@wHs462HVRivjNAm&E{b"
    b"*8(z|K(5(ftJKi9MEaMZc>QGYxZJOiJ;J`(3IQjEVh>plECS*#c=R=wF^r(Mva<=^hZwvXA_h~^3*D9?rtvw{Zd!-fN-buSD9bm5"
    b"_Me98?1$|1aWrcx`<TU)`Ffll8z@w}1|Rz<PcHe|S$SmwS!^KpjUbB^?i)d7D_k?e&@Qx5nL?UGBi$X>wUecTHK3+k&)P3AL3Yo&"
    b"ZAR#u5v`>Zie4InNes=pK{&2w9PLF0(kNujqdviyZk;J5F>%T5e%R_@sm{TzvL^@-C~Is0Hw1%bd7gKTtTStlP%@Q=Z9VAH4CgC5"
    b"$YKcjh$Un(#Rn`QvneiGVq4R;+lciO(@69u-2{|npt~woXguRl)pQLh9sR+6km5lq9F-#@FBo0PhLu=dKgb2spk;F=g?QLMs}#W)"
    b"Ky%}&*X*vr^U}+z;}t2uGuPt6VF~h8%jp$f`5<8V7-IP~<jsTFb)yHZLp!1Y{4p+pd??uVRr05`a0`tZ3MV}to-A0qIA<<DI%8fR"
    b"GAay>L%fOuGZf9PPI8Ch7bC~8W5cVn7eh5-KsOpPjs>~3k}0g_)~_9e*MQ}Nh~;CD<=2?EAzj88N=7BEXzYBJ(F8goh10BwPdnX*"
    b"rG%`mj*`=1%a~nB4BPZ|+!*@MfKC6fW|K>szrl#Q>lSSto)ClySTL`TB~X;LN@tFBtv6CXV0sBT&}&EGHDLK5V)+<k`8DRPP*0nO"
    b"K4qXvl=?c-!a^N<XpM=(Q_*OMpwWj9%usPhxrL$EL+o2}uqNB?Zds<KNo5N3g(;RcuSPQ#5*ZdDu}gh^W4+Zq?G`8n+GzI|Z}afR"
    b"=$xiloPAP#AOq`C$!KUVP0hWufUG8v57<B!Biyus%tp9m13M^f+n^5#3g^&MJ!p@S?<Nh6k_|1Ka^w(kA?%J64!mbjP%r%+^+?SZ"
    b"JaXRwB(_f~Mo27NrD-HOCq#Snml7LNUvY`6A@@a!&G=%6mC)2mD1<Iut<)isWVP$6^LPWgtk~r~cv;ZP9r*HV{97_hoEZ`_0#!Yc"
    b"CP*hk2f;=)^(Yrp)jUi610N0MRa?#O+w%3A&3Vo_^w4GOa;ni`5upN=H+hOUZJELJ>fy|X@M2ZdAOJ_AiXo5@{0Bm2df(O&F7r7-"
    b"eh@aVQoattjxVm6*A|e~1fQ^gEGCe9Hjvo}a>)uDm_PsV@Bj9{{`1ej{C7P$iDa!2{2awk;l|WlDbk@>$))~S#m^QYG+jR&w?BDP"
    b"O0>Gq8sgZIP4Jy-%#Mu8;kRMIXd0?1{(1<I{s@}1P-J;cGS|;V8jyp&yngQGFCXs<^NL0X@#K9WYX}HZ`o+io5$=Sfs5Ep~N&Wty"
    b"WCtsWD@afO1updIdRZOcmQ)#fAceF}D*jPFgUqTXD*s?s-`;oI+i?)`utLz!-%#!281c*}_H7VHRyN}NiG9^w(wF4hFa7vwk<qkn"
    b"K>Yh#2Yn(?xj1`kZrkKpk~(>72-yhKA;dcVGV{MCKfxXN+;M!oF<NBwSx?@$LA1%t`N_u;bVIQx^C9bZKr@5NR@21wFMz!@@57PY"
    b"=8uLQ0X?{^-$VTV%)BSxLWf$+^^=E>+FORba!D4)TWYde;qqP&s`{=P;C<D*%%1?&KZO{F7SMW(qe(e;3cTm$)#SUuPIY`;V+zu!"
    b"D7SEUI`CK>zpB1-4s!n_RHzX#D*i8S0<|OkZJ&-`8il@CfqN*(sgp<>jj^wXM;Q^eMgUj)^p%Wvte!pX+|M4Igq#-v!HLsT$L@@%"
    b")cI8&_D_YK2&(cLPrOp27M<wmuAOwwEwy@BXv)c38r4*b#`wLSTb2r0p-+o^&(oWh7)X?kZ;Hx*V~)3-IS9SrGRxWu>iF0Cwm3pP"
    b"5Pxxo=0}TdvaD|mbrtJRrAB}FO7$aU*myld2geg=YrD`f`xD2H6h>nsH^qaUAVG7PhH0!vw@+WnLB<tV3FtovF0dhkw>lb_w={}s"
    b"^++dg>1n0vX*z)-&>TltynFA5yM|_}UXCuUOX2&QvQF6PejVPF3O1UnE}p$<HR|}tPU-P)ZAqsS&Yl=oqv^^RiZ2J5Y(*M6gWM$K"
    b"C+;XhWv4#fnEa2=o5n$U3>k#to;!Wxz%X!12WQ5q&(Wq`4j)Q73z`j5`fvzs;NXUU*`JV=jW>;`w3K#u;lTPOEeuwgma`4LuwGvp"
    b"Zn1%Uz>2B^4O)d#|MITnfGk=Zp++R4dWpv~N?m*7FTfM7(NfX8h^eIBYyZoeQae>^`6E<)Fd$xz@!+&1R;sSf<k{CZ)j+4<UGl6c"
    b"W}7~Zpc0zwzFriC2fH9tae%LP8cYcq_3FcT_?Q~Ypqk<GX&|cam>B^?uqZ7blYt36K_&J>R0h3-J}BIm{p6O=uR~8(Jw_VVs16wk"
    b"V#w+GF?{uur1e5OtnU9|@FPRAO_l5z_`(A3;a9{62fx6ZGVAQ{fB6vSSMIf>-^)pyZx6QS39%lbW~fJrZ9;SYFIb^^W$NwliS^Fw"
    b"NN~G!#M(?38Vba4{Kc+uaKiM*D{;JO+qAO|cs!$VdhxMceR8wujfcik_a{#hGcJ|2e=e9a183L<^|+iM%@N<KvEb1wG;hr7unNoy"
    b"1b;|mLbGLvc)VUJ%Y99={hAJkAr&Mbah~DiY0)PaT?wdJPYy4Q)yQmLkNw=Z`atlS2Nl{sP@Jm2Ag(w$Na~^(b>tdZpQnU!Hx-N$"
    b"4-pw}SncMT-fz3l@Lqa+dpyl0pr_O`pt=58F2ORBp6=A@UvN^4)=M!TzE2GUE5Zus&YgwWn(6rhxm7w?pXL(8hy3ne-W8e%e{$>z"
    b"KHWCXeUclAIz~_GZ<oOOx7<qV=qg#r;TG)(9d9xn%L(k+=8N?xq<9R+0>k$j$JLW97p5yHuP3T#XO6e??WkiYhhy*c0^k6%KyzYU"
    b"{zm<IXFC6woWj-F?V4Sln1B60U;q2hKmYCD{`|`y_upD0tkWP%f93!E=YRb__J_>eN94Zs5C6wM|84(MG-duTE0*X#a|aQ9>YwSq"
    b"1tMJy@a*3#>eW;(8M^gvH8o<nz;C|^duL{MVE@_g-<|)Kf2*4`Q;vTq-TdGCC!uy7+1a+Afws|N!u|EW|DC@jU(+kMXM2VJ{I7rh"
    b"hXVU=2J?UZ*PnlZocz!K{P+Ly&#ff1-zDf<>m9}jGP>)@GdB$3$RbOA{13&(vr*ThI);Zw$D2UV8$TaSTbufK4C#%Zr{7;G3G_po"
    b"j%wil??2+ulh|(%IDS3E9O^~Y?Kk~ai$%vMYao}P?xeVv|Jh5yY<K&1O7opyz=r<l#26&%i7MGx#3Nr@m(Ed(b&cZ0sd*wHZXQga"
    b"apkR4@2Njgx;t3>#TWV$D!C6!ZsPhKto;yd+IVP#s;BOR5&Cp$fP}VshpjrBW}chMD?c3p$oKS8ZS8dVIaj)@6mav2wV(hm>~9Z2"
    b"vEC14>Kf7%8Y=lf8Mzq?M*OiV9)nd@mySrLLK}|_ofoIzM_}>+WO5hU?~siN`Vs4MwXhigKLpz*_yD~R)a|3g7~%^j{p|}hx2puj"
    b"XWdneTM^(<4-@){xr*k0@MN_Ig$d+0D}Nq4CY=^tIx`nVxH2{@p&p3~Ly5r7r~cHptN!38Wbz4Uau?h0pzS_kr)%=a0Yp?ptUv$>"
    b"kNO5mWu38z`VW@Q@{3b|mQsLuyq(`_`dm;}@@E$$LNIKnq#?Ky;L=^%W*T?uHHFSaJ+%~SK5qXepfaX(whRL`Yq`~fs^N=c@FO(&"
    b"1U9)1?swSsbI?Y706T(9p~7J2Ig}bAFdElWMjhsLbg&Pdu-BT-PlDzFrcszvJF%8$Hi4?y7@14@?m4blDL*#XTsSip3u<)`2y5z_"
    b"HMCitx<-WqeaDLq;YVol32bs3-0!fBDdjzV(whNY=+I5%MDrz=)JJsIkgcQqkDndFV?mf+H_`!Tp)8qAVCk_P1OhjPUcH>)iP{|{"
    b"wJC)@e{@YcAvV*G?N6=Mjf`&y53$d`XgbjmKno@Jt7qXyZ1M?kavR+*!R@*mTcp5*3Iq7?q392%hAIvnzzz>-qwqWD&_9HXaO3KS"
    b"Y3FLXoBoD6TJKLxmK4OM5V}7n3}W|X5~?GN!IKtF{V456%}Vz_fhO23E7Ya~ld0>wi`n4M;N%nN<Tkutq8sA4!#SXx>NKxU!Rq&("
    b"wgE$OTpqo@=^Q-s4h<#PGlLcD>1uX*lou^#8syUQZXnT1D%c|X%3mBbzM=wg8eLVSOhO-`9JKY9`_~dVc!65K7&QEhPCfxo?&JF<"
    b"yq%Oh?X4rm1W+9@RVh?jLoitdLJ}jk{YMP%r4st42>9u*oD~){KJ6Ncm3o+;$7b17%ZF%$(Fj1fzT{Zms9c!M%%{m$W9+Ey5qH@F"
    b"@VusgC<oN$4)m_C@`)ee$w%<XeSp8j_oz1Qmj-tq^i2>~^7-il;vXO(^{=mtt;`gW$>do&I}cUk5k{@bLANe5IYtqUw!nCj3oERL"
    b"qDq8-MgOPNqfd3FU_zD5KlVL(S#vn3;$yXq^pjl^Mm0~S#J76WPw?a;_~bsoU*a1KuX`Aw_gf9t(>1C;e53jXn9o_z^i(7@5qZl^"
    b"pq|Un{JE4T`!@w$)Wm9ggzR{=orC1qn|k=zMGnNc#k4}&%vfY{zJ-n;i9=Y0!m%NNJo9e5R!U`<pnS!d#*(IlF}K(PE1G&&&dSf2"
    b"Wdbd?QOgAT2I^<f7cuWCi68YUO?sJcPIOpmVAESO6!n>&Vfxnp@!k~^;VwnO^0XXJRm~+6rcI`{bTpzvrA%}B{c2WVRU@q!A<3AQ"
    b"&3w_oE*q~g8m?%M9c>768RLw5xK1ZG#r)OsyqQSPy)mrHn=G@xuMW<SfMr4~HzCV}`3B@?#Mb~17QM9ByEWq0v?Vg(M)qCw1VNQz"
    b"%RWut;f-?lrs6~>$8_iEW`tgEMPX1l%LiATnHcwsGUrhQYK@KdrEcgMjBJegp45faaCVyxWmF`M&?#DC6NF>oYVJ8)yNiAXD4#(n"
    b"AAtBvgbyvrJv`B4hc3EDpSL@2d%q|!<UsIL-_B{1X2hsKrqd$vHiWJZ0_=icox$X|+K&CC!c6ig5f*sW>CA9>yD;(0m<j}Zbf!A#"
    b"4-&dqQ4<0-6w8CjPb03V8Ka*mS@cWNkKLJfhMuD`OL*zT{D@p;=yD&sOyKWfe};Y)`F=08ZMva5_)8gma!jkm(5RZ`#E1(c2>&SQ"
    b"onvGZc13?aoGYpnruLXLQHKZ-OFvlB1r%Jv4ilQLhB7Ss@o6dx1!v5bapTpg>khS95#bsp!^hs20;7|W>ayvQJ>eXDKXFyhd2xDv"
    b"1}rmTxd~Y&%)f{HjQASh(S^<1*dvu&RMR!3gPVx!lyX`v`uQ0|%H`)0%2sFB^e;2j^cPJ8IBnIN27ltPD+vKL$o9RG%$VmwF&5yb"
    b")EDtFrW1b+%X<i;x`;|Zu4~~MRj`b_?@^`o#S!@#pnL|Qd;sDv5pHLqKFTQFmdN2`)DV~29qOOzVl_)l3>wFG%P4x2)5L>V>72*j"
    b"GQzBPHln-v@L<7R5Q~21eVRc(2fJ+1p~y1167~~&)D$8S3ogA$GaroFbqKTTv8Suh+SlwzXg2_}A@aWP%)K}yKVy{{tlUB?6WrgT"
    b"eFl38>q809rty*$^8y2gp?2zndeIajTUQ|dohK{*epb|DGNe^gKi53alr077OyT4i%MJS>`@8os@N8^PEM6qTgN}Z1JB#{go;oty"
    b"-Q_SRoYq1tg;bY(3;AM^<!6BM8HDlyh`&U*d67|!RiEe}D=ut}fSHK_XG4d2&Lip9`%_*lkipjI+o=XAJ+5p`jo!Z4SvnYx1y8tE"
    b">TW#RS!ju*)sLWn$io%6>}x+>&l)DsciL~`pkG2zb82$9(AiQHNF^Bc$E9QPGgg_w$}O}q!Tl}TXRw#BJ_f?r7;%neJ*W>TuQ1t;"
    b"D@D9O9ZTEt=yztp9K6(UWS<kYvh79bxW<!bjD_ipCg)zsgjPfE*p)mVQWla*HBdWy#8TGh3k8wwM0rwyu+nWf(+q~_>6#aLflxjJ"
    b"Q9gk2mk>9$DgW(8*d#($!$uY}qy`%LYJ{9@S}<K07WGE15o`tSFSHU=f!OnCN7F^Paw@yXyXm-|)u%6gHP*Cphtsd+Gs_j)t0|77"
    b"6k(KGTPOPE8i}M&7mFt^5XxsD$_Ft165_X7+qUG(Y*;7z$}R+`_L!MR2+T8twCoN3G!Woe%V6!`oN%OTyseii+x$nfA^gl7^M23?"
    b"?gCScVKq&~nUN-(Ud@_^M%D=SV+1QeF6(GdNMwDQg!+po<7b5O8Hn-$jK74q`HlGPH&{xGYy@l6q;E-&o7H64;dx)y7T@(7w(-P{"
    b"de3L4gZ4vG+^!rlH|mBhBK157ZKW`=>#|!$@6gWF+n6!TGmnd|Di2W`HVU>(y)wI1_Hp$8uAYvc5z1#E$_Ft165?Jfv%wKG)!9Gl"
    b"h-9!{V!LqqbdV)6KkzzZu~R_^o)A|$R}gJ*n|S@4<)G$)$$}cFvB<dhST}V$pYqBk6uoVt#WPQfxFOB_{dv+WxaW58*649|m>c57"
    b"Q}HuG`3yw)0LEWJ9OK8V9<fIW{}$JXer}7Bm|U^7Fh$7vTY2MDK*pxO#QNIVsX$ey@?=0+Y?KEJeN*1vy&~}B$M_wZhirLL&7S$k"
    b"BPHKZGt!t}NR^diE!y-}Yif_lSDv(Lnh8^(NMbg@OjnI8*}D=i9haY>%Z&X#beXWrP4Lgy<tq4Z$*e7z(c^*~C97uiCRm8o!_?t_"
    b"*Q}<5_m^8rRUZh=md~fe&5ltTh!VOTE)BgFlctV<J0wDF%p3;@mC$T~<>UEfqcJ;a5>`ycqK0s6n>OalNz=w}=%X8`PcO_)u&V2="
    b";Ehr})O@L!_5!xdxaBr*nULQB{*3z~>@9+MjJpO7j2;!eSed&|fg^-0rv9@{uk`xvoQgglCbbJ?$muE4D^Yzsa1c@rAs%c=m&+<n"
    b"d$*nrg^M;(P$!;CXz~j)<=vQwy~`($q$7>n1JTIPrbegimCPrI#pKMbVRwYTbbx+FEHh-eiCHGlzsLLx`5NNAtGvyqXsm`TDM9;o"
    b"VDyck2F4Al16tX{emFNBeYixu@RVfFlY<v^_|<n?De<dA*N4Let7?v!4SZvER=5m)3Ih=}ta{q15i*M2`|%;{w)2+uRRiF#BWKQP"
    b"=Bcc(B{585vWxjz4ekYQnStNMEfertxSwHPM7?>R@A56OPlcWqoRBsfqj47`c=}gRwlO;S?vk!PiJI)YelF?(uRa_!F~N2(rTV4t"
    b"tk^5XWBoAYVNTQEXow<G4|_(b{~9&5%usH72K<iJq=<&D(Dn<qL)rV*o}F(69$dX_^e6i&SoLbA@@LR8qrMATCe(5Z_A_d^2K%wv"
    b"xm{rBb9bBl_L0jh0YKxvs!0HBGwrR@gQ%~5*6#CZ2*ePvZK1T2BqY_8)XQt+`Q6WN(RNlB@0y{>hS=o5$-J2^AlJDEtSlX9RJX41"
    b"L`J*dw7S}0egRQFgi$^K@|PI5gYlTb)fd*+L6$H=i<fB?GBVsq`qigq|L)jRi0CLA3)AW8U|twDM5KDQ>bURgU?CYEDMs4oco53T"
    b"8IrY<z6#QC&oHe;!Ru+F5OIiWVbc{?A(kB4<@&FBSA<|+KwQF3b)+#siAVGv{H4*A7uaP6{{ieWftQ=;pTWyj^xJi{&9M-P>rD-p"
    b"r(S%SQwvWmThAt``f6`@oA764gjQv&r+mVRDhMq7CXuRl|IuHoe+!yE_Ws@TPsU`H>ZV8k46bRc2Lp>U^l%;?pGWlN)k3>4kxh2A"
    b"wDq9p=+n1sbVUA31HVg2`wQGM1HX@3Cg8VlKf{)5xHot7T`VS4g7Y(U%h>hOg=CIZ=l}~!L&5FcV2ANdh)YX4YtRMwlaXuHM=5F^"
    b"5fdAB2a851anpGEAnYLE#6O$N@RT(mLdGsEoX{FuRtUlm4<(Wjh}>;2NVwt9*W?S%Q>U5j;ouOnPK=Efeb-B=`wRRs8{iZ8Wio)="
    b"w!pIi<gx|EFxB3nsz~`{o8r@O%Vd`{1Y+!5?>(c73vX4M(GAm&*>mfs3SNW(kQ%|O$fxdkz5Vqk7-WoA7#YI^wCy{bD__|vU(bXN"
    b"h%!2MCJ3_1x~XX<Eig9t-PqMb+)+@v3S~~^?bGmb>5KUme`#^x1$3FQe*n5n*ySGhXY6tn{GQgg-AfT4v3`Qg45C7*x6m?NJo*`X"
    b"eUleKA0kFXJcO-hM~UoFJ)Y)&h#Qu&PNML9vXq}7eI8Q>kOA<}pvVbt-n35*wGVkt)~l}McC6Aup2kYVK4^lNIGW@xFhCn~Sq>B8"
    b"^e7N<BczLm>1XgVqn8iBmkIw}_|NDsg5T%%cCwXBfe}Jly<HKWfDnx*f*gbKvGR5Zj_Mh+sp?@*)B6gChtVZwCa8PphiXY72<&Y4"
    b"4TCbq24{Qv3iH|xOp(QSY1PVk-7AN^fIfkKp8YBGlrPA|P1-XrCkd@$Mj*dp=$B&e7ocTEeHXM$sO1*yXVh{H_7*mMSE!A}nx+O#"
    b"f5d|j6>mnjU2R7&zP(Aw=xd<LR8HBOnlTDQ+dsDev!2*f4=~lL$6|6uYsbTP&#u9g$>gRknSf6Xiw0agJd=&2B2lv2PcaJikStlJ"
    b"evO#Gtv3Qo95r2Ai~AY5%+T*6mkGMu#QqFjE@B@8qhUBC{W<kLjlzSsfiGs25Wa!~s<gLPq2TDxooNPldcn0;jj223n!k`fYvoW<"
    b"DY4toeS5I2(M!mX?rDVCrnXdp)|P5<F;Qmr#|{--{gO2B%VQ~(W~F1@IWpQ@=hNg^e1~m~`ObE&@$mw?%;4n%=w*U`6a6#zi`X~k"
    b"^j*NVpJe>U1&FUGJBEyxgyDq8>HPs9)EEP^0OuPZ2&rgzmzkQ@l%^a;ay3*y!UlG`hpT6nv06}Arf{J!oEOM`eYL6ZvKUjpJya50"
    b"-#b=tena<yVi;phbA2hRqwn6n>(;KFq@O{{j9PBOmI?Pg*w3ghfqu}@ZMqSuLTaT4(g*^OFe!{uE1bBfiv0E9w8Ewj)QM*my67Ux"
    b"k(vK@GLFecJTg2jJ;F@QSbMi>UYHibAOu4dEcS4u>w<X!KAyJEb*jhL`=JI?I`i{^f%_-2Lwj*9`2|w>98~!b)?Y&1q%TJ$J2iw("
    b"^!jUr@Dw1_qvATNN1+3rgLjvu^wzTlc}+a(DRto{Bdzy*Okeuh4zn|`M5^B(`l6cRCbR@9O$9-I;`zK32sdB`vi?tPhsRBwzs7NO"
    b"2vFPeS2SL2wnY$^ZmUM8?0M9!`ge&?;stJ*fy-UwGC{wI{2BN)++)mrOboI6i+BTZAXFsq!Pl0<wzESv_U6P;vK>8iRq8pfGn<~A"
    b"&fF|7NylaAlr#%eW2X9GbYawrac@f1wag@ldb1N$z&;8=R9jOM-<u_wd4JF#Q_zUO^Ex?%c>=94X&m81(BK5WdyPBbN9;0#mk*$q"
    b"3I0v=&)_d&-@MW&Xcx3QNfZz$&|FWS10Jsy0s~Btvh=r)6WglruEbL|YKFBlrL<;zFDd$14ttI8$8|r*rqqU}>ZO;q&7D6JDQQ$l"
    b";K~#~^9y0^Ve3a{rpk}yS;l<Wg{c%h)%h;G%gk~jo89$egln7vKf{(8_f6O`;g-9=pK;4I;A6dF%n?Df$O;cd%!Zn%CIT#lXebm5"
    b"f?4m)5v9V^0wB(Pk_LT+H8LCI%*-tvcs-Db)aSwvUULsWdPnX7r}6A~Yt-}tI=Wyv>0_Ja$(R*kl;+0be6USQ&(NOHozKI`blu^+"
    b"^TfFIQjzEdZkd70UF0%Bzlr=A_%+;now0545t$|<+bo`Or3HxjG_FH-nC|l%;gKC7gc4x|E+L#AA%rGu^Qc6cU~V-e6?lyy^kdWq"
    b";VO(~3|{dyPnUN^@u@qQd7!2!<-lJT983LWgrK1qMGU2Qs4SLCjTU8R7n*`gD%U*G&%k9yF1Mk}g#9M;XXMv_k9D3AAL++&u^Mv%"
    b"D@^KzBI36lopflo>bn<Ob|!DiP{LW^mQShoxii^x3m((ap3qBjo_E(Oo#h$*!BoC#p9W@V_MyAsGQ4BVx~$eLmE<Ik;4zx_hwZ$w"
    b"l|P>&x=q<c%#744UE(?U8Mn;9@8XsTxZFhk3|uZE-y);>C=2Ni=Hxsi_)T+!&>(i=X$WeZ4$aHkWg)$i8<P)9hVgw5M|zUz@3}&3"
    b"m{)rmReJ2TKZq7JI8dis8A%S)u#CnAp^)4%C&=c*`dB6y?yPL*#~?aBSDzFj1h>%8^sFDp6py(g<E6sT3)nK_mYcw3LVgqYGwy4!"
    b"2QRtt=Jcv=h|T!wJ6S(f2hA!|WUPU~SZK6=C=c1;fomHzqm)idL+bJ%VlXv~L%l@Lu-{lc%A<Ow{x@<@qw4g0aPa&Np5%DU1yki}"
    b"Mp<H?3DxV~$f($BSiFxuEH<T@uCAWGKq?=DDxbpoOQ@Tx`K~}G4|Q15+p=pW58D#5kLKYzL0Wx(ggR@|YI?H0pGMHky)l@L5cyZu"
    b"B(JRbNF|EQ8A7lz%ctPk`OcQkOe}Vd0br=EAiZNZI2@R&a<I)R=XM6)gsiDP454f(%zSoew@2Dk)Ck}UxO9Mi1}`&uxes3^{I}sh"
    b"qrV7#2xCC;Ryn{L4x;UgVkx4XNlgM7GMZVh2;S@*v6B{H%a5n&d}U>`vfhx6>=BxSc#ZGiD;!1L5TW9CObb6hx{bj+wJnX7!-J@A"
    b"&{&x1`&d;DTVBk(m4<r@(-F%~DdekcJ1>CBr;y60p#Bo69gzG@mywVs?iImI1mcm;X)z)d4^|xH+dik*!AB_BpLM1!In-dh*cO~X"
    b"CA8Mkn&!WVx%ho*eVYumy7*V0Dkl0a<cOBL^0cm1v_esikH3EuzB={XohwBs(9Y{QT=DwAv7FPF^8PEXx1T}FjQSpEnNZ73*w3it"
    b"8tk#Yx{n4C*i@T|MP4H@q~bI&&}WH-DD)`b6IQ?>b*hi+8ss=Y$RLx-*<esBaB42b>}ot{R@+_-h1dw$X}#q9e93pU6ZrIsFY0j_"
    b"m0Jtnd=ZEU?Pe}84Z(&|Yy)sULl_|?#vq_DM5+23W8ja-WrltexlGXIHuh)eauxgLkG?0Xp}T{bHR6f&x<W?=*=Kz|^sm%;zMpOt"
    b"l+4%|Xs07r5x#haiS^0rEY<n8<{c(s7GO2VyU(@4sy>7~J<smDGX=;LvqozA{l{|bqTnN<tNVHs3fqOONWbu@Sf<evbX}StXx3Vs"
    b"yLOI#hAcDYdyr+qEVn>EW0q^6#}@QXFGy|M)|Qa8(TgpTJ34l;X$ST<xjIU#sZ|$x%4g)`$@HwuQVivHw~Sa7?903)Ls<LroIYmR"
    b"wmGNBQSDs<8x^#BjAvlBVB3_p+*q<gqy(;OYc4J<!;w7%<1YB>>DndsGhCVR-he9;UbzMM8LwOdJh~Pe6LO;zNnsr>-2#z!f`S$9"
    b"LAb4If0GFrT9Xd$e!3aMOqx&lN^>`e3in04M(v1Po`+Lp4EI2$S}4R)G??@q9B<{V0hzxjG4$1zoqEHjYO_VzngFmmm&!H;KVM*;"
    b"Q3Rfu_{Fe$x>VzN0bXYGx53MdUT(vGMlV<4?^E|i7Q}Q%WgEKMbqVt-ob9!t$EmOH`kM<J>bXJ;%v?uzdYqVc%+VE|MrKy>Votrm"
    b"smaoH+~8{fibju*sN9x5)4juw$K;lN3)@ip!J17!e?{ak?-95qL>fp0>s7|d{^%>9_S&{4xX+iau@~571}}Hf%MAZM`X}%gv2Wqf"
    b"cl9}=&>3LLiCmrfPU=4yFHzsri1*%4&ng^g?2o5<s%ps80cE$!)z7Zcs^kRQkv`<T?bkEY+}3IGYO_=p`2YkSb0dee5!Hp^A|TnS"
    b"A!R7LbviPDFsc-d#;22%cy5}0#l)&ETq9Zj8MDlw<tA#GVc$Xh1o|50LCY|Pr0IdV0t05?mM5Ura9{H?nqd$Py*ngbSvY~oGlVmS"
    b"lti4!jcJ?Sf-aI@9ehx*oaHfV=NXsCMW0i+Z{{^9&s-Jj0{Wm8O+Van!9!`<h$LKmD6&Apg(N(z5agqCRIQ&cYU0wYC3$J&{snZI"
    b"vEPO+Gj_QR{t3HW1i$&C?-I3MrgpPsNX}r7FtTRLBvIA0Euc63Q6or44kgy}1Esen%+D@Z*BOf6MNXI5g&vK>z71w)<Dp3WhWE3+"
    b"wTDAOzZoW6^b*k6bjedAj+T}t4TJqxxMmt-;DN1%X?qH(IW+0@24H>SBDeRC*kuNPAG^%p<vx0Of-e{GKQw#IL)i#QB0l2SLub<x"
    b")S?<KYW&yV6Wn8Lm&0fZEGLHv`bMk41qS(S-eoZ-B3(3(_OQ@X!XgmV2e!_Ew+RoDcrbR=mU%BU7xaGa;X#KEuL<7`I(LUsf99#I"
    b"#&&yAhvWrfnIYdoEHh-eiCLaN%XKl5GK$xFI=PA=m`L<#A);XJ1zk1xrZr%DgU)w5J_XG#+x0xn-Li-HoVk9zsF|x+MvvJ}*8meT"
    b"!rgM{)t1O!Qurbvcs@YEa^;AoX8EG1wOBK9k7%M?hIj|vPDZb6x(JE9sS@6y%%D)G-}t2wj~A$AhJ6#Y%&_GyZg~PO*N_i#nSEBs"
    b"k_n^|2<l5@JOI75U~|9RcyABCYLXC4=Qy|1vQegD;gJ<(zlK5K9@co%$N(EF+oMcRmy%M1KE-OFDZi#x%Akvf{qPHB{^dTQQ<=Lr"
    b")v?{Enwi8@*~N@_iDf6)8~Gd*1}55dk<#;p0c5to2Mi#y1>_SZkY^jnRU>RZDn52zNdzN9nZ0MDFvmeT#~)f{G`zj@+V%I?9?@9t"
    b"tVxiHi7j{NPu9+&Lh;FKUaJl>4uTpABsr#S+-jC!Lf1*Zom|{uV@Bf#Bqyv=JO<QDLR*SOQ$N#;`3g@s6sqM~JN5-u`5ajJ99sD$"
    b"+-(kIpA};KLqnd5q_Red&ZKhKv9$?<7~j*_Ledn4dwt+e&x*blp`iYKHIA8lD4?(rtj9JDasre8u?2y^LplviSg}P-m7$lS9@AEu"
    b"rvTSdR4+RoU!T!)ZH*_B9pjnAko<-y(6J+eEX<{Q?FD$5(aUZ4GULAwU!L(_gg<(-+c<SMrDE8wAr_$c>6unw+APJlrm5{TRhql>"
    b";ZE666II`m8lwt@@Gh6On6uUzLq~A1?}K%yYgZ@*`9AWr)a&_V1u`zkqZkBRcCH8=HI+`ZD0g#qSfGgeB0OQ!T6v(i1TCUw(QS=7"
    b"ULB>Mk;@GIHgcJv%WdrP3|_9GAEZ~Klw?cM35B1I)=NYDAwo2m*dEtd?cGw6rg&cSJ;JQB0l(A;$w)2PQxV4Q)_#+IADSF%lo=k}"
    b"|K2)$fmZA+1O_EIH7~^PQd~D>6iy+7$YZe&xp7k_bBuCL{9z7pSUhtxEy_#h=x4|>W4;GjX3TO6v^=AhYp}OaXcV()=XhGl>g~|r"
    b"hWCppJ1BG1G9k40S<amX=NxR!UQYA1u1_3tQ2KPnO-rw>&m~)+%zc*l#OIDokh<JHlOcGv?=*3tOl%YuZH+M1k?Xz9K-L~5=yM%3"
    b"{vf3w!dN64OidofRo{KTREm6sTxRHZk;@ES?qZi`@NyCTU`iWPN69r!*c@Z|9)5EeB{T`hh@~<o^XAl%HGe#szp0%zMr@o(ouF+v"
    b"2*LXjEO<z>>05?9Scs;GN1*RnOPu^sf?l&|6iL3q4&P!<YAnTT`mv9vdlbvn=~wo7ri@yBujUVWqwBkn9$h;}KZBMT^-a(+qn2B+"
    b"<r%kJ1HO5r?{ao48p!JzcfBGJrl|p|m5DM06g%au?%H;U8Y@zrIjOTiVcVvG0xH`e17z+?0hX=-qMkhs(%wXcU#-Ttl_nN*Yn@&d"
    b"&8Ci`<`)C*i)Ojr7NwYSqHCi%qj4xPY}+_Vr%wv)I|^)g_^5YByLg^{#xJu0K7e0l1IT>~$g>ILstxubfV73(wL{F02r!J?6=oTR"
    b"b<v1{>Fd3)Tj8TX0e4?HJyd981&thN@{x9}%}XC3t#D8~?cAtF1W0BC@62?Z*wWF|7O`mtG#1Ak>1vkD;Ko?v(|o8~--ikIIU!<5"
    b"x>ZVnEP7pP{lCI2Gw55GWd<!bQOh%IxrBQ=JP(o(IIWN)t2IQU&-dssQkLozk5YP@B*fd$jk@r*PDqU-)J=H+p2*0I(yHo-ymW`t"
    b"x3x5~J^f+pBAZf6obC_JYI$JwX7=7DBjTzpja+Te=*6@icboQNoR^WAu;Qm?Xx8LB@I=;P>{j)fFvAP@GUJ!~29VhT_YEM=7Px4D"
    b"eY1KWOrkPn>A%}TBzB^plG}*Xb9{3!i7hsDtO2(7v(6Lx1FX{#(03;DQdu8SjT~Sn^`kzM)yuPQ03l1zFKiwSb+KDtn-M^K!!lG6"
    b"HDzwhXbfIp7Bw}&))=&I&Ga;ruT@jJ$XfxrUz4nQfn8?scd^S1UhbopXZUgv|K_FQ!%M+bt8qVVXgHCb?<OOxC$&MJ7T@<$?6%Yx"
    b";YB$c_{!>tjTV<f%M%foDMO7M;guw<*-LNKZ9VKR8c#wTFrBCbC$v#5R~tQEQks}3mhokb76c(fDo`NSuR4Xc8ejxySk%#cHFs@Q"
    b"{}pVRao>b3Gj6#FT%M83HRyvEbgwKK(U<-Ygb$QFo4#}{=9cs>g;xEI7Rh#w)KAiUDzUZGbA)t3V8FQ9oTp#4%wcI(1F<%|&+w>`"
    b"D0#6sN4sq<E>W<dV_xZXD&ST80$RC3s^0fT0n{EWlp|JcGq=xgU-crWq4N>+PPn-A_zJts;BRA>8NA#^FVFDhBL01(#FQCHS_>;O"
    b"M0W{P4(<RA16Y47&i}(g%-4rWGZOXmnqP#oHbPFt77ZNI1$vcKw`9_c6%wbGGz4sm{z$V?iDFFg^F>#oZAF_!jc%bxS$#cUk3QaY"
    b"$gu<%m@#T2;`Ed94m<a(wYOkR%-*imnO=aG8NJ+xFEjqT@Z}l*Mfihgb`+X2<x<qU;9u5fNOALTEVG1`-l#Ke$BA)ujUCm+ogODh"
    b"<}}5nxMAZ}Fw`#wZE8BG=9oR*wz3j*0%`~90d8)hP_Z?RU*c4K68jp4Qg7}IUF@MT4J_8Kpt|^qQ=q|GC=>;HEWTh1x|Y(tKrS=%"
    b"+sI{xE;q5uGkCd(ehZl%^W52W*V#;G(H6$*rgt%2nM(Y`g2E-0X+*so>Fa5A03si~L6ge|>iU8NIxJ4CB<!?&aD`bkIsGKp1w4a@"
    b"B^*hVtTLQEz0aN7hi8Nhi)9{%J-!HGS;*H00bZe$&%l%q;gnwj9c0A&ND}uGtwEMPHP>JrNw3Y;XyYLp;oqh&f(S#?)y`bgX=sgL"
    b"fxe0DJ#ncc60l4!Ylz1x1ym(|1S)ikpib4epwDt}zA<l87#P$PM?Z9INA4{ccWW8T85Hn|Ce^c}QZN;1I!S7QzO|YL@WrU;1$>$D"
    b"e*nJB_~o_%<k<pp)dZUZ8WnF1w0rNS%uXK4zLo1#%bbHALVetu^lDyz9AZB`r{(lEt3jUtmeE}_TCBA6vDwNBNE@q>+RmZYO{<$t"
    b"bZQ~fk!n@{g9L*5|F|w^p(0HQB~r-SDcc<pphBvfw!*ZV5<`PpE_7>rUW<!f;FcNqP24gAmz&6Cf-cvv@5~~mpQayGPq{aNVc6Z8"
    b"J`6sXwoFZW*xsSKW<*QV0M8)sX&I?@2KV%TD@>tG*er!KwkI-f*pCtBO07f#G@mqqN^`A5f6li5AjNE7CfK@|lG03KVQ|C*RLs0B"
    b"mo@r!^MVr{eaefqeX%%pEh2h>U1spNvC9lz?xL3ozFfpVsEl{gP{z<BH4D9y;Z=jf0D5N6{3VsLcg2U*UUY*IDLrdxs>ORPj6PL{"
    b"9NgN2ED-_Kph-{I!%67s(TGoEIQpB@P!W9wqo&_gYL;G6OzJ2|c=X;F0~?GsYyLx9Nlh~y&WI`}bVJsMSgVFG_UK=$)sJJf9H$q^"
    b"Wri+yvC9npCU%*?U&B6FAIDMZJQUV*V=95qukXmR0VT0k-{qfWq@du**ycSuN@bhtMS9S-kJsin0?6vLHD?+7S+R9Z8W|I0ZE#}H"
    b"RA;H7K&&XY&^THsKq3ru8V(`}<%daZ(yDgLd+QV!Gi5{V!?%9qssH&Hy+AE9?3<`%hJ6#Y{1*0pttHFO2+H*J(et8Mra;sm7E;O1"
    b"7Qm~_%*4`QIrPDO%P`OXt%yd#DBn}_hhqf|J<hug12(4CSy3$-YNlz^M*~j{LgD&3iu^_{=wLLMd+M9GYhXilR{3;Os~l<YkUBKb"
    b"7thQqxbiu?@<G7zTf~EHWG@XtzD|>0&pEQA>>m{fZ1hs@h~b8}*K45+=vMBo?)2QSiQI9i)h8acxPH9SY|fO%&))J;fJyys^d=pe"
    b"5@G3F1<{w&r>{BN($^#@t&@Uq)^(!0vd5RX&_6_%61kz^;;d%|lSTzNO-!-XiFD~ay)c8!c94%4LS{>R#1JxB;;JFW7WX)28J4z4"
    b"*bP&Eg%gsw1;?BTx!l`QSNgblDk<~;&Ng(ItZL}3GmNz!L1xAf+0s~IT<e~NcjQy*#xFMO!W*RzmAb>MB6G@Y?Jz*LS7vfzmjiLK"
    b"`lYEvpBAU|9%s)d^mNfby}&D<1T3FJEWd?3cH6d-qlq9zaM(zSUZs`As%kPh$+pGc4z457AY)XJl%1WMoNQ|=QN3jZpe|KX<WU;w"
    b"svly!3WNR(N(M#*-lj%1^Dh;?N@tp?q&a0Rd%zfjV3*%J57i!s%p(!MQlIKLdJnMCp-)mb{@}G)_2L}8!Y{J{<O3Fv*#x&OAd?9$"
    b"T43w~?8l08$%Ga9xD4K+rek{nRYN~kuiiaYRI}JG*VOcEKBqfp>J$iUN83kSe#}_IGE3w`3M#Y5S!{Pb9cJHCw~_g3yoe@tu?nJY"
    b"${7vaik&qmbT(l1s_({qou=wrVa!6mxJV&bLMyRcI#w_6%WMF-ZvmN2aNhzlnc$)Y_Mu5*0$`zp22Za{l+gSStndXzp>ZG7ZEw+V"
    b"A=gthLn*1Y(<7x$m8BKEw-0R1%*?}~$*^e}#b0)io$>z8-4(C5ir&V_9g-#51n^+0&)5k=^wCHypd+|+z$#SNFjlW)%&(8m3!L&H"
    b"pz<N4@>{55SY(fdoCfU)`AGbxt<|7{Qj-SV8j<N=|D(Lqj@92*H-)NKJLSCVa6+r)C|hhQ9HaI4O_c87MPN2_e}t-$JjY}r7$lF&"
    b"U@Gip2`Zvygj=ghe6$T^eg4KTdPGl{;%P?Wum3Xj;t?3sPy<c6q7VJLN&VvdyfT2y7PxN!nJplnFo8@qkc&nbO}G7IF`D91;!b5J"
    b"K;t#uw;>-<ZTj}@D4P+#OdP0b?^(0}8D1<cGvm@X)y}0ujY<hy@0kB_6}C(RfDMT<^Tycr7ILYb#~Dw&@DAu5ppQ2-=lY<#YfMP^"
    b"wBK9v$1AK4AzDyabt~=C!FmB+7W8+)%Zy%b!<QMqTr<GXd)y8c^K1l;h<kNb>0)DD!P(*`PWasbT)li}?lk#y+IT|J6i&Lt>}4k|"
    b"Sz1NNn`*e`t;jXL<`US1un<8Q<ea9_(9;aecd0+e3UwJ5B+H=*(C8x$+85{1<#1|UJvecu^a_ss4qP{+LA@W^Pd}fl7Z#Ak1o8nJ"
    b"$ZUlBHjvo}*K9CE`*we&DP!UigeX~0tUfZG8N85LYHG0cyz8$r;bJgPdn)!rr^m(4Iu?R*si>o#KevV<9C3{jM$6Hocn8%7EOW-w"
    b"(elKRh%4{*i0!kOeaWmS?V#J#ZSrP&O?`@*v0>@=$7KCX2n#z|&#l{)U0`*%a=>0$K^8N}N9-W8AwFOSnGJE#4*Sl4h2)iV(c5~t"
    b"CbR|dCcO`t=YvZy);B})%<`Yfx3zYDym-K1k2C&7GK{oLA#IZ3UQ^-f1`$Vgd=X4gZx25k_0N(Lw7_Wq6<X)19(2weJL@)Pvk&pG"
    b"f0ijfYU&fdGVH(eh7^jc`ot#YI>Iuh@%nhZu!1aRkk8mbW<%V!gUp7wXon%MwO@}3S;)MV(WAP>hDwqqplqsW>iZ^LH(9KvjEdnn"
    b"1GXJ7DA5x$&yf&;^@mj}UVl5$0Ba$QYM&-p>Z@6TMe{z?hj`2Wtg}8JG-1tfgGSho{jywDJ$(Qq8~a$=L}-<LK;k|a?c+R8zKO}g"
    b"4D#hoKm5`WdtnDz4DlH|$ZQDtge7D)g<Q48kXCvqR5W(|iXK?!sHY(7R`>{xojq8Y-@GbIB*$>j%AZzjJiGLI5vzN&MQGRja>c{K"
    b"2qCnl86z=A_zrr9XsnFT$oeTHW^M=3L|W+3o$-Th*=$HCP}xUIgBAo$V)fQFusBxoJfz1C7)}3Xe2~SvOU~?-8Dz18e8v#6SmM4R"
    b"WVXabLku;Y2PFa9gmkDH6XF_(>ci6XX=JK_3F5aSvO*z@-VzK~r^gI#;DF4^I?B3*pqU3Owo&9oyFm@2ABifRX6-YhrM`|nzsW7M"
    b"q5A?RjWgQf`9TzkR6xOp*pBD4T8Y48K!7hEPsXc5^#Zhf6t#R5w)`6RP(T@HsKL0PhZTxxi0EJoLf%EQT&H<;c$;RYvZ>tcZgr=("
    b"VstbXQ-++Fr!6jtupKk1`<km{zXy>JT~YqmOezvQw25O&Ga<wx*i?g>nDNA=Zpx>sj72`|s@X8a{0uRfD+)7vlPA`NELk5aS^(iv"
    b"L-~~vWU<00j3A2@<O61q*$#5i5JU1JY-<Qs)$@%`d$S2<l<4$QB#V55IK@s^)<_j<Ab1!~PnVho4r6tQknmJm>}B~84I)uZWbi%@"
    b"nze$mLks%LU&ZLrp1%nm1kd_4qO&XpENk7_MhG!MZI3IZ<5Un;i(iyHpT7yDAyES$T`$~7!CxwNy|RKVX842^WHEz$zz#ASLath3"
    b"=oXA3y(YbA<`T6v^e>Rg4K*gs96T#!?=}c4J)r;}nh)ovOn*X?1-<hFW5Up)E$Op<41E;4GrrAzeS=XBw$mU1{L*K1o;Htqf54Pi"
    b"oQa0&gJ1m0#-$IcgZ?p$6@L9`E-rSRh@tB&=t!&AF=VUnL_PUZVd9k$WU<00j3A2@<O61q*$#5i5QB?;J7a;ov9o{Jt&`y4%V$#}"
    b"o0efs@A5yjh*ps|@u|~mk}O=GPgWNXVFGi@)x)lx(ymx-Tt+EC6|isyYNVlQF8qsb?Yh!{t2TtIf$DA){TXX~(lDEU8hl18%eMBl"
    b"80!^U`5avN7+(1`;K3L^{1VF#jATWPG!x?U?Eb*>%$j?R@x6Kj^TZ5^^8Zhxb9M5Om58Elf9-+j4W1ZzMe2O7GeY{O9+|{}*;Wl!"
    b"rd&;(r-QeHF8^W0O+PxELi%OZeQ=*C$q3<1gcxk5C!tsaH#(odT|7B2K+9)Q%O_#WuW=6!!|edseOBQYvI%pRa~fNu6$T;4B*(iX"
    b"DzG$!Ui4{dr&QUn{CYNAVIzZJfoYqC5ed>hVo$nhd+APNR9Lt&8hhDVV=>KaDp8;N5VNxlMU)&@4K@Yl2wXL6-YYIBo3K*LOh#kB"
    b"ugxoH(4{--+yoCMvhA)_6JA<F7IS>a8nT!}K4TA=4I-B<GHB{{uf<#jRT51A5MrSEORI~=husU!ci-J>aG2PcOD<<}wcg4Uh>jrR"
    b"`eoc{i;=s<8f^CLacs)Q0iYKEjSWE0Tq|9ZB%EzF$~A~9XY<-TlI!F<dl12lNK1uAvQ7L>syk{64O`Trfl&a~EB&>j_QC|R*g)<Z"
    b"K^80AH-gMoxMqYwHnyFvL|exr9b^0Nqz!DvGnj@#Y-{l!?^2C1$seFah^KTmzF51GA?vM!QqmI6`i5#>hV88HZPUbjQ$S@Xlx@vp"
    b"A~`69E<S+)>*1_QE_SWmzDL5;5sIg*Ut6Q(XR^7|*@DheBOA?x*i-VChWTC^Ko$#pzyPvXK<=7AW*f*gBMgS9Jw%UiI%qJ-dr^3$"
    b"+`uM(L7auc|J&;k#)R(z0)4AQ+oN@oor#fbmyjOkx|kO7cBX0Fprc7}+rX=jHse=KX?eYF$qFovCXn5h;c(OFZqBB2cb;*+H>(4p"
    b"k{l*BK~i+4PBPoU8zbtq!}Y=dvRFWFn?M#D+%|#CHn?Vjo#7{0jZ{xXftVPDyk=_=dfmdIrZJv-$riO!ML}y#D%wufZ#-+<9sbz}"
    b"X+Ii9i#6E}b4DdJW<O9Oa-Hi1(b8Fi*;f<MjhaM55-%|=50+jf1to1*jrTGTu9@C$bljbxOgnPw`1MIr8|u4t+vd)f4%90H$YKGx"
    b"Z30<raN7hj+u)iB1~tp(t5{{nLD3vlXUmLHMO=y^Je08U?Z`e*rR_{D&!az2#5{%EC9<a!jSDy}R)s=T14d1L;uz_!$XQ3|;ZX!E"
    b"3vm>KWpqkyuYXOxpfv6prS{PF)<3*$-sIKOl9w|n=PclK2Oi&-2kHfIS&-ibE(`KIz~$G-2gAl5tTUaA9A04G%vC+R2wqX=r_02Q"
    b"&%41oVtvR;GBJ2MMQSwIP+O^icsSBJ80TTD()VWZI}LVDxc(zEYuWnhZ9YminCVGvDh6BxROnb_#87Fc?iS4`8PSsS`3vULnbx~R"
    b"I3cs?Zsu@l=jNpWWU;^p3?PdI<gN*1wt-wT!q&DSlxm2vRm!K-u4pzg$)g!>3_iaMqiprh@uWZ%+2ZN0E>yOet;txxP+MQ-lmc6j"
    b"FeJ5yyQht$j#59JW)5F0iA)ESZE)^osyy4s)Dl4?hBXr`f+M$P&JC3M6w&5FzI*1W$gGT4wz92Fajnwu(g?CxLGGJD7CU^v3^Lo{"
    b"q8Wz%rfDeBk1~Ed8;Rz@Fj-pHp&fb=No}+4(aNYAN2b%&IK88p>p~O)!Wlij;lS)?)D(K4Ti%r-Au~a8)Hb@w^7CBAG?88P*N$N)"
    b"p4!%y_O7X)G|!ssAfa$jimG1@*=&k>&6NGIzTNaQ#)xNV{mAt8V(|TiC1f#$e8d*A7~><hkl7d)ZLzH{Q(Qo#oNHK5F%<?HLe+M&"
    b"HTQIHxh;(uT49+Vwf9qPSE#!oWzI0592b<F_007`9wXn#%|hc8O7qK;oe5nbgYT;ZJgd<Ox)Vpia5o~vU`$`9SqF~NwgxwmJz(!H"
    b"HfUbrl@9`zk0F*{L*Bg6)}5g~mKkcc5RsazzE4FI;z!v#3ztgm`VpXdjrE)W2nA6VDg81qy{~7nx9w=??~kNs=+OmqW!Lz_m?+t*"
    b"&Uqy+VPDcD2lScEd!xkG#v>x&&MyRB3|>SQ*?hjZ0QefPd=RmG46^(h^ET9pThY6l_KV(Gcot;sHTQ=QG!ftb<Ms4PfRD7o{?T2k"
    b"XX_*zL8qpLh`S%3499Iwt!^-Fg$#`qyn68<*G{d1MB6jxvA)!nfd`1d<ERuxrxq=Tk);UL3ay3a;>FYQ8nAp2v3v}&{2KGtM6s02"
    b">O+ub5M#l*w&_IEf{vxWa|>~A7mbw?_j5aKo$$=S)M;gtdYC}BRZAx8^@sLHq=lfDVCKSJlLFKxJ!N1@@rRQcEXe5evUl@kI#(LX"
    b"xs{5mGMrH&o%4&-8LuJBM={ICK+CUD+nH&07wKVlk!qF+Fcij;E9y{@?XI79jJJZd{xDPT0Y?7w`AZgS6)`gIwkuZGdWhbK%<Jfl"
    b"_#m*&E(fOR9qVxYt4%bs8LCJ~MeMMDRo53A7Tb+Oge{Nfj(jNEh}Lp&5^aUxjGgP+#q=7wtk~r~cv;ZP9r*HV{9DQ%OkS)&?!n|~"
    b"MR<kjUH#||<_%bl-%8qPI#(u@3xZN-w>;!V)rPg8lw=*FE>uGS0*78{Q<M7cDJPl|NJ=IeK#*&dnIM4lz*fMkt=6T*mOc1Np=&&<"
    b"F&Jf=$w-osPQ(6cO>!gVZ#-)!{!*#>4I{{Eg-;kk7AweIGstWQxn>BC)}R0Q_ka6e|M}-%{<{W3taK5TLE8I0>c*4`3xKS=#4?Ne"
    b"=-&y%jXWjH@hqd{FuUl-W;}|8pSj}w$Idk?GlB6iSL^YYH9D{X;!Pvw`CWr1snMz+wIAO#(_^nxPs04Fe>Uz1eNmQXovSMxX#e;y"
    b"3V8WVeN$-q;oZ`E;_OWeldz~|q!o%)bje*&I8YN$0p<3toF$l@V?VsGb>3L$OyNKPN6E#L$Fp1&k63wEJ?W|GxjeqB-e%lOjA<X="
    b"mGmpXf~PKZ8hzwF^%UC@lpYCx0@gZ%C9vDz*WX22m@VeaoYwJeleJAW%{YANkp7vrVq0EwKS|74c&Y)%@5Yv7GmF{f@Oh*V2%u6E"
    b">(LCF5J6i@nRJ?4*sa@4S-qrbv5-Z?4r>Ku7R|4AN4wCYT*8|k-;i=~V={MMRvd4r{-q(Gy1b#rR>^hlopLzTf@s*zJmC)~UM~+8"
    b"@vJ;|ctgEqeA4_){bfFWRwRhoHHJy<__Tz^vI{FLhfk!}w8m0Rle~U%dI-*G`ntmr(4gH2Sz)_AIkL@)9PmFLjGmdwOl%FF9#_5T"
    b"IXb1+!%^3qxWXW*&U-!q_GFp_TF8f*IhGAD+V*gET3LBjPa8C;Sq-Nlg3Y#fAC700i;IQB($~*IL0?mz#nk`$um9&?|35~IfaL"
)


EXTRA_PRICES = (
    b"c-nlu%hGJSZl(7wr>(t%_e=Ht0`4l*uwCjYTn?A3;c)ofjSmC}&RjZ{sv@-4&&=fHBtZaUVBlZ>pMU)K|Moxr&;RY;|M6eazx?Ch|KmUY@n8Ot{>~+@w"
    b"pPji_?LhDumApk{V)2DN&e%%{`-H}e~m8x`9J;Rzx?aJ@~7QqTctKWAphBR8ojS-|Cx50tEOK6@o)d~uYdl1w%YeDvkn`cS{iHR;=|+fKYu@;&TV%2_4"
    b"$u~`?r7j$Ny|onr*B;Q)%|0QKx)CmKoZY#y{8`rp&+Y^DY1TfBUch{@?xKbif$$w_HkE@}F5IkyEX;`L|^o)K->3?T#tq{$Q~oW6wHwj_;AxTRy1Tpgm"
    b"<t=khN~yQX<p?~Iv62F)!q_AzDe?Sr}v8nQTh>nix5GVU6jK`WIxM{4nFWyL~G8zd{VyS{cCGuQp1Wn<QyvXbTbwVCgreFp8?WbSQ0-!z)f+tzWf)_QL"
    b"_$Cy5Sv9rChByVt+HrF%gZW`Ym{9|XyV^Ayi*Uoa!+|w$3v=M{q@OP5Wde4&cnyZiJn`*k>)NRm|A6vUVgXDjF&{^+UTPgDP_VaXimGbmmo%`DTU4b<3"
    b"uPqz2>S(fqo~2Cbe$!d+DF>}(Im|JoysN)mTcsf<u$0_NjFBhxF}B|FDzjLHXPe|X{n?6rlWfSe_ekRz<U?$=<tt>H^!)soe6bI*)s{CV%Uw%6TJE*`p"
    b"tIU5jaF-K{rR!h@1vd7Ub2ow7W<u19lny~EVsP<wq)vU$Dp$Avz_H$@>6B^y<)@Vyzj)%axa-pTQZO5=kh&qX9Z+w#b)I?<LKseSHP^|5+hJ}w%7q;D0"
    b"~I#S#CLRd&wqwHf4$zSMBFyKZ<n?vxGgJZj9?$@Gbw^YiZ8`Ph<M4t7pMk6gJ$m0;%u&b7#S2)@h`fR;;BM{QFI3!FLs#-D*nDoLcc$SI>g)o@(y1u4f"
    b"5qyWeyce2*&MwbpawQt5tp?ct_a9I+=Oww$cDFSuO+vPJ5UZII%vBp$*B`A207$W_puDW$u^-OS42$xB|$U8c1$2{y<cxmNjqvh{lmTH}6`{i|3vIlQ^"
    b"oXOIuE9X5)X_gdpPExD+Cj6I87pH*IZ?4>0S;oG~}G<Qq#Y`s3e)$jFXCnL*smE{(Q)3oH!_)4Bh%XXKmNv^o|j`3;tGY7FXvU&5)`x$hvfqot)_buCG"
    b"9!J3kWuKBQN}h71h$YC+l<M%+?q?EmPG#TrUY^yi@lEGni}*dV=hNq#%ANT6S26mfa*3AzbkJGw(w0npwl?26-9cx;i)_jvZbW;2?pp7D)<w=+$>OM#7"
    b"_;J*KmRD6k=(gsr+9H|-4|!?T#okQdXD9mA->z}S*l#Ri<cK;?yfZpBlnFAnsq-{Wx4NvoW-u<E95PoE$>dcgU({N)Us?;IVE?{*ux)xobPX?iK&{hbM"
    b"K&b4Zt{yD`sSmT<VU;FX<Y9an`yGnUq+8bzg|wFn$2Wd0@Fs#RruWd7qy*=wEa`C>CjywR*abHoN?^k2z~C|04gdu4hn9*IAn9U*(;(B5M%GO?;K@Z_W"
    b"G_@ith=5jXr;;VsUy+~P>f-975K=0>iL?hiN5M~9eFadAezKPQLy`joc5LpFEi=D#a2D&B<+I!iFb0&<q_kX-I7F<)%R8g;Q<u_L?KsQYZ^+lRR9L;R&"
    b"MC4G*2cbzX12VPuQIc#@AT^to3a#nkmBL5~AN_>y_SH5r8S?$@xH%v3GK(Pe(h^#YBnN8zx-y!04`-7P$KE;jdxutx!Q4@F87s$4<y!Rsh+nRTY#NUZo"
    b"pJ|Fu!rrfOAmw(t=HIsIk}I)@;R^FFyZ`zwb_<JzNIlC=jX`p?+;u$PFX7T&GAwQhCTL^M5V;b?4H@Guk(|)sk7mB=CNPw}7K<d;%H7%fe7TrtIXHXF`"
    b"%U8M+%sawRF3TA&cAVx9ISS|_kBLPR~CCyxjcN3yhY#s8bK67sJ`%eVo+W64jN}r$#Nz45_U^m%b55)gCvv`+g4*tuJ;`29Au1~Ah8^+$HU3*`%c>X3|"
    b"exm<qh8%6}fNEQf7@O%irSg71<~~JkEme>|^p7B(I;#CS0i^@ni8p<qVP=amcL0Y~$+qn0m&HEU#W{$$f9Kt<1LP6H&^bC1+jie;Cq&ckP4DY8L`l@!g"
    b"+alm9#WptIT%CW`@DBdl%7ZYA@HC}mJnFKos2S7g}zxwG75$eSfVzDt=U#<?qSmRlBb$#S+ZH<>HI2A!p>$5Pi=$}EOs`WPD|F_t)Z;UvgTzwa%d<*rR"
    b"Er#xB2-Qt~Pf3|$qyGj5g!T<AYxz%-l?X0(45OOQZaf)XX@79+xpY?96wuI4fy2Xs&FFMQ3JwpB^%!KTS<!?8i<rXv2Fy`@2<Rqm#@3Y)Zt_gXxXHe3h"
    b"$OfI|78hA;o*cv)gYtbRXO%kVLN3$ii)3dl8^fbjd3#%Yz%pkw|63v}ZhFQPJtj@Y$T1T4zI7in#Ai5<R&~sfF*6r-!1gf`HQCkHbj*@5xc04DT0q9gB"
    b"iKbcbWE0?l;BQYc-<ZlY>teMS!WDCCYPuLnREIW@jvah$!FGuX?OgD)W;nq0YTH;(*N<_{^S4l+>+SH-DaOX+p1-`%6C<_@vlkxMt+Rr&7b?<1nDyGa@"
    b"|e5)mdt8w(VrAh~+6d{;wtmxve4Y;W0$mC2`6nJiF1D+`)BuqD3q~mZ)fx>EZMIH(OyJPrl;(XI8FWFHJVM++ektZLDmTd6Gnbsf)8Yu4cX$88(U3M)+"
    b"pp+Q^YK$3p(Ak%iEE^DiQWNmw(Ar|_1TXK?_oOG-K>i_2_xli2Epg>Uw8zMKtnwhk|@i;3;=>@uGv$GzLFHHUiI`+R)hoA=o)ZIy|$<ip{iPSRaFnKi3"
    b"jTnD)x^-_|hA7ZrRvOd8csUI8=dBQt+F(Bg1b~|`tu4D_3sV7=iev-HoE2b;o#0p3_fmatRFFz))d)f7dk=)prv+|QoigRr@g#1~y<9rr=$Wd?RWo|X}"
    b"62xR%Ik7N{`}jo9ViRYbcu(=@rOF*x?9oRSw^&wRcTJUDEEnx!W#zxS7&7tMmu#x>Ji5#$FT20w%VjcI<9X&Tn~ZFvIqrRO;ij9j8-%jr@$YPRHurr#Z"
    b"}BfYC-OVz1d#)h4VkkXu<Ppc9}>Se+miBVWJqn#ki4nlxmu<Uhe@`;zL}tbl@X^T`^~%YZPf0{%w><rRAq7}ebJbhyoT%4%hcN>HYj#n$jnMiYRk^|%H"
    b"*b{(lY5?xmuo3M%?#~cWEA!oVT8jNn^v3P!UsUNlh_0;w`){UDix&L#lS#61Ek;@O)e%6fx^7?Xz;+*mBrQoHp@R8(v#CPq@l^m7lYZ7l~!XG^AxKhmR"
    b"-+>Uy*TV=pr_pGfw%?8<rqJ3cNuPL6l6loi+IWUBYAODrK<qOEgvN&uos7WG`jP;N0{vh4GC@>QHQ+0x?kKYLCtHlFspId*}Z_o`d;FR|)H-jjGo`h8O"
    b"zdGXlgpH`3eF7KMK#{9BH{5-2I{Svn+V?FH6$<L5Zj~BmLDv8jyt(|N#nfzTk33F#zW@!>WFP?6TA7{sAvozdw;;5cL<u5`-yyDs|DV*_r#BpDbk(R{~"
    b"OXcpe*l(8BR$h#>43^DgU=6^GxW+xUyxa~1Dt6u^LP*TW&YPI{#(eA&$9=%}PqA&}2#ITE39Tj9nYdwRA@$j13&_5;JumNF96p&~j|)yL@Dy`oKI6u>s"
    b"oR!LUfPm7Ejh{~9~48CB5Se8YRQz({fMU^r(kCL^(xnR#>Mo7XC3Mc8!h*h9E*8=oUmR@Us}s=h&IWhxUJ}Xcf{0VcFbs+=30q?$8PFtkS!+$Snek=lX"
    b"@VwY++uTTr$tE%Waj;O3Sa4R3jd-EuVpM`mQH8w!{f0=u9ijg&a<fU^D+u?C~H6y3YkgoWtz+>y}+0E4?GO<aQ(M9_Fgb>nCAyUR(W}%)DG)Thm=bZtg"
    b"7SU$#xWHS*-yTu;y?S>=;_lTR07YkAH3-(9vG=u5wd)0o_g`y@T}oy$|o6=6=v!qFGEDV?iP{%?6Qi5+6<;&jM^*;y@mROIHjn^g{C!HU=8gvz&zNt44"
    b"7Zh_o2vS`DOy4=aKP0kMbOMS#K3Fq45u}R<>*OP2vncVDtSjFlNJv`iPa(l>@sg{SBTw}OT@y=u|uyg(1td;X@H!F$lJci~ED+r(%60CMCyVxD^3C`R|"
    b"(-iJro4R;fvKwl#CzJnUkWQ)3TO(=P?C<hQNbaB8>Mv3VnBbBv_1(nU0if3K3N+1|Ehv-gOXkYyJRfheW*7s95=hg?Y~Q0wbW)qUEMk}1$ym#$i}<wSu"
    b"h(^sYA2zP0UBc2#n+wFB6;~H;FIc}C@B%X!hT$QUI4~69(PLa8}a=t5il0pw@fp!vKQBqo4A`-0mj)!4R36!t2c|qV-g@roIJMe_g2Zs<)L0aJ61NhxP"
    b"p(JVd?Y1+X+==YO<xeIYe81E!lWCyILAhb$d2^7FWWP28$>zpEM>*Cp$*=beqRc$<3BPQPzGoe6h^1d|EshIekeTPgZVBb$QnD1uHK>F1qlDCfi+Xg;|"
    b"*@*PeLR-S-?xWQi0l6)MJ3d}KL~an|K{<mpFUR#~?HsOC_0wis8hL*C-rkpYz*`)~j6zXWw52X&#;avg)9E|3$G?cDzVC=9$1xeeUsm9t~8G0u<}iK59"
    b"<2gTn%PqNG92C3vI#I=ZA=JWBNzn@P_$RiGI?_UB#7w@D&D6sH_9VQObr5waR*c`Zj$jkl{0t3-?Q&`uD2NG?q9|8kBjQk*O9LZk_!_;(ckCa5lw<=!>"
    b"gJy0?UhLpP%=N=zfPpdK5yUs;5kv>W)a6bSyAa=#B9t%&!^BsWNkn>!E2DfF3}PD#0c{O@Zv_NoK7cr#eamJ~f$zz#SYHZ*Sc=NFegOQ@Z^qHk@`^W|^"
    b"MfY#b$`t%3>CJ(Oo5b%Lto|(g+aVGxEDL{)Oa>$FyKG(eq+c(JFvy>ib|9RcdtR0u(cjZ{niJ)t`T}Ue?ja?musLue36~^4}oE-W4IrTTO5S-Ltv0MCW"
    b"flj=bPru?>d1&?hxMG%PI-~($+|9&W76Y5=OrCg+)GJT&{Q4?Mq&e*${@bnqP3MeCZ3a(<RpZ@F_H9@u4rs#^TcN&pRur{n8hj7}vb^v)5#M_8<C!*uc"
    b"hVdzcw_`#XDK=!Q=Z6-dr-{$Vf3i7dF%`K4X#ANInMxLh3W2XW6ml`ne%XHV?(OS%Z;-co1sTiFr_PN$gT%Uuv#4gxsaL-EMthr2)qi<I9(^2xD~&RwW"
    b"ufJ#2EBn8FA9gZg9GfBS(xxcrVQx}FN?$XPY7&m3()CD=U62t75y3jAY?bHRaX$|7Vc=!#$xp*>_a-TjHNzve-E`S7-#eQoK<s$Gle;AEb$C%Hr<scl`"
    b"fd_Gw*l9la{=N>s8*_1rG@1Gi%Ik-^AYsnpuspE*{vj?bKwvTW54<0tiJO<LHfy|N?!h+bJd<S6g!4;p=wIqWh6;yY{J`xa7Rjg!O+0roX7BUgH8SSH$"
    b"V(A`cgQ90ICEi&qeedNdHVWGT)-ugOR2UO|L<So0)#S6+daS5$`5ft43JV|)=Po7F1r&K#FI^+Qtvliev1<q#Lf~(^+4st<7q#{1+i=L(dQ;5T=^j`RI"
    b"c^Xp9NU$z7o6e>mk6z3t6N_KePpz3Vu&mt@UPSjkcg}c3E-Nt|v$}+Jf9{7340qh}_xbhqwT{MDgtyB+kT_xF9#JIM=dB4=168qin>5O0IMChm#=xQGS"
    b"REVjxHfKP(YB4CRNpK*+Hy<~f7veDXGDkX$cvX{SIg<uv>-7rI2+SdtdR1)_%!ae*62Lhd+_a2xUuaX}nsz{((Qz|g5b#DxjjCIvH5;+z|NJ8waZl$f9"
    b"uBu@!eFPLt?@BmwyJ;!Q~p015_-a>)gF?L|7L$+V};Vm>xF7}s{kgl`kyalp5{bZ?)laTJ^?!*Pz?ecC%Y&UL|{v|Gmhay%Q5?GKDS}+BSlpuy}mIot~"
    b"d*u)2g2ZA3!QpL*3x7|EGZ%=kW{H*TVhr04b74)Q{uJ*`V&OY&+ZJ-QLq**Cp(W(;%Uvh{PV2b=8yu7$?gFTfIC!z&$T037?t;WSU|yFnP5$W;3Z1(ky"
    b"I&Ukq0=<t_%C-suGc~E9Q&k#6n)7H;*w87u>0a<c0q73gh+Ns#RCprLJoZ2v+7L^SGYHF`39T7025h(0b}?cCLD_od4Wu+m|$_a!nv;`&3?!Wg(3AFR8"
    b"spTFOUx|tv!QMFtcvXLTty1D;Xf{m%Fg=Z~3m^CA1q*8g~I+yF@`Lcv)~q$Ctby0X*rI@Jb5_k00^^Oi78VgPjZV*nY?h68=emGkVYoT6~d_7nY{IR`5"
    b"xnoUJc;p(MGu3W0b~4t5X)jJzQKlayw183$|BAMOIl#7Y7(7zggT1b0Ck1%RSpc;>an4|Rc5omi%ax*+Fte5nh(c^2|P<z->Zm%4B+fG}>*BI^%xp`A2"
    b")yjn21U+RKbTrm?tIT7EgtRLpW60ew0BA5$g&c4hAO{tgiIHizF_78KRV5)ZPNO9%H_+c(I#hmI(N*KZ1m`+N7zPaPvCV;UY=E5Q`Q2H!EIPd^3m<zHU"
    b"H@;Lb7gpNq%UqC{gj?xuwlvG#wcT)Vu%2;X`9oZo9!fcJK`gB}t{OgG;(}i{PF%=IjvqMje25F{!&}H~*9O5icnibgpUYdwkdk-z4Bz1`7{-5z3v#ZDg"
    b"pSP;9f!DJmrW2CGPoZ^;TR=rU;ZF2OqhYQ9Xd_HaRA((2hy5<YgoJFHm&DtNej<?Nl=>9!4u8HHxy)?bXZk?0SU-=4XB??UJR}{D`anP1OXC~mC|JxvY"
    b"h;!Pnb;FQEY!1hc{IvxE;zry4hke`{Km+<T+1H6ilCKS^C!Hw$5G-A!kPX{W33WLLQX_p7UEtYHyf>(-5^KHcf)`ZFru9(BkKXA1TkCalI|i-f*AA5h_"
    b"O7khg;4w9YXlH3LslyxY5W`P6w>&U8Q`B4>9VoeW-6I92yypVV4GWV@dhQz1Up_C&kH#qz)_d$M`!N*ih<_OeM#*l!Rt)08kup5M-<1e9cZ4|re2A%$("
    b"yP8zj?3WFTZ>##8QCR4Xmcag{)w|^VPuqP}BF+b+lRJr<P?(3PnI81W<ZSu0_Vy%s{0RS)Cw=T=nG?`YbEttoo5xVSXOVf+Z7Efnbt{Sgw0@zK<g^KxV"
    b";7Iqil|ywihXxc8NIe^lDpM0<58QuX*oGmEt9;6>%5x>>hywN<ZVEsoc-Pq5Az%{5<j;Z*EYH}7TcrsKDu4AIC(j9au2_OLksp&s%dy{O-SA`$(~@H?$"
    b"D=rJK|&SS9%Y?h@A7sUCNLI#cKNnuv<2DEBZFQVIMTLalXDs6LcU3i)C~wHSOpmx^JnF#$oCnJ$=oHNFB0NspF8=Ea7-t4dQe-25eGE4S+lL2Oj_QAIF"
    b"^=sC+sXUNE31{sO%fty=gHraJZd!FsOw|)!+?TvaC^fY<G#$E4Ija2YvZuuybs0D#H%#fU<x=(y%`tUqFIJTgaqo_sNTinOicKj0<#V2Y4MIQL*qHeq3"
    b"4RzIE8|<z(=%GZXY=ZF_B$+)z<6<E<CiQY$->S>#j`KRbLa&)qCX$;UgnuQtNO%9bHy_Forw56-MpWrnPa{GgY7;(v@0wDZFKF#RNN0tueoIS+F1<X?j"
    b"G&}IC}Hz6nUT*O|@aDUiOZ67p&AE)jw<C;6`fGxLXoOJnbU|c6aNpQ?X>U&PEOE&!QU!Mb}>pkfbN=*rlE##I^Pu!AeWD}mXWLe2NZ@p?II~{Ry5_2v)"
    b"dYD5ox*Sz8GfpfMH${GL`(c%Mdd?A0%mgtOD>j`;Sr;&=28n+S>JS@m;lv*MZ_w;UAboEqvA~5LefFGe=mgs2S2N+J(kRrFOfmRctyII-Bn);v)oJh+f"
    b"J&#~xJ`mG33e%7Xool;lY=rD7G7>Qan*{^9x9byxE=O!xs33@PO-}5xXVj!<M}wSEqoXw9*AcF2tLmJQn8@zIF(&|zqA1qcdXqeeK+m)k}zrFV`RtAE2"
    b"YEvkT=EIS)|D%c7ARr_>aSuPVC6mN&y2i$6?hSYJki|woy~xFU)Mm=UE<Y$N;%`n=ub~E^*(oU0wjO;%Un<h)v6p9d4!NvJ$T-yOmxNn^VMO875g}wiw"
    b"jU``#J}-j(fUu5w@4O)JkXo4=ia=a2_vN6J*ovvgvOYMLIHuqUWM-e>Y19|XSg@jAp(bZU6>^WKuepyzI_;<PHY)0R#qGXRk-`!bo0+-WzrKB1P1#VE$"
    b";mJO#^u|4~&ia{6833o_HB~Dz1^(u>7EEZfdIja@wL6_48+u2a3foHygTn6eZ@r;G7B=hz-IWR6q*?bxToExIcX5IZsLF0)oK$%MogR<H+>Q$FSj?Z8h"
    b"87FYzg^cuEu5cHeoV9gxAJh=^ool@(BNWQJl%tgDb34gTC(4>EbRnGTdzdpOwqN#yeBijjI9EW2^*O4fce@`|vFHmV#r7*Meed#hp3|Gu5bf8Ot7;5v)"
    b"n#Wx`gCWkZqg)cTa<*EAeVcS5}X#80JdYG*Wn3Hr!Bz!1?+HV4w9K1^)Pco@iJq;f`5Q{I@zVeD}w@MPDdYP7xQz!h}B|8Tlft5ub!g5zq0bi(ze<pu)"
    b"`|X#flnyd272;3f(-hQo%{9F~g|Yl>Ir(tALU5vbOb<Z*p|D<F+zvhp`F8xtHxH`@NeV3IJYI58=alD8YI_ilCs0@MS$fZaOs||Ah6BQ79n7H_m9nm%A"
    b"(*NHi?W#oK=VPVSbfai=}>dT3-9zrP><`TK#a<&I2R_WWTz$R-$+bJ~RD+60xkm~i}q;oe*Qv428(5U-(&zcg<+%k6X_7IQf@<mh$wdIzCK@k4r0*0Q{"
    b"X7K8SM>Yel;9)0Ca?mLLc^M~}ntui#J;)8m+X4pv&_)hX-o{87M*q!zuYe@mgj)|8@`#SAmiAC$sq3)m@aHX5X1r*btF{%FwHxP83=*|X7ywdMl+ET&*"
    b"Bd5FWm=$+>b|hY$UfJL&zKBVFSr0Hw2PK=&pg@p}_OP(~q|D|WGy>AJSG5SG#O3PGpn2mmJ7n;`+H5BgWrKQ1K$sb*_+qoAXHbwsjQBtiX(GIfB^deE$"
    b"lLqGrAn}wpFyDjV8jQC8|1yTyDtY6lKCM%P-ZMUci+uKjX?XQJ`4z$#BDJs{Cp=rNN7YM%8Ui?<>oA${2-RB;K!606a}JAexSCdQ{8?CwSCQgasHp&k-"
    b"elGYbg#<`;s3>J^_6_udek_T(EyF)OF_>D?pI+B|nI3Arb9LHRj#oh#UD~!$*{zarFQO#peA(et@N0DK?B%BKPydei)FbW-2l5I)g?~oJKIjrj+`8)3|"
    b"}7uN^Wx1RL?@YP%aeK1u?)<ajs=4_^8Mp2R|zWAz<_BFJ`{0@ZzOy)UIk7Qtx>m9x@Qjc+PZ)8qMf@uLaUSInu*%eQedS0|cZ^LZ;U&%gW!jgD5Hv6-m"
    b"y`QbmnQCG}62GxtmIsXCf3#^>^47x6)LFXCSm9=Jz1ux|uOyfULfd_a!V#`sd`(;3opFsnlK7-N??G5siSGza{J60gaQE>`{7*RMtExswQUj_sfJ}cMx"
    b"d{JZ!E#nXGdQqno4;KX*E`c!W=+EDyw$&2(64X>ZhtDtNkTxi;e;}KCx?jN{cHa;GfqWLVJaOLAybtF52Xb^?f@Xu-ElP3z!^VrP^|2FSO$~pl5;W{=v"
    b"<)3Yrl@@B4}^3;?YFuQvgtjPPJd8YlD*dRO%Z}R|3S{S7?T~RWUT-#ZAug^LnMe_d+IKXX04(mz3yjB3EFcpnS=~mdB<s6Gs05y-!*nD#^JX?{T>o$K="
    b"h@uShdHXYXF=8fh+<f^_Y@GAo+&?v4^UutayG(E58JYo;4%Yo<$Nz<wv@qWAVVn*W={`bK4jYvO=}#%7it&V5|KaQ6xmM5mVZ`{ZJstERh6^hm)|Qe<="
    b"`}LI5PY^OpadUkU`u2{;RJ#fvG3VBIJXT5HyF9D$iaoX9B<;`$6Qggd1%+l7Cf0-=1P{+Mo*zt)!m!CK=(giRW^c>8i7W+5@Kd$=7P*y)D@0pXNb_)ff"
    b"25%%Rkpmny_W85^M_``u%&^t(l-$6BqV#a|`XRyCBDp6-+90>3nxxb%XNp$(kfuJUHt`#p%?C&+o&Vd;6^b%dhL21-6{BR%^0Fa#5`*UPZ>X!on3#Q;N"
    b"#?RF`emD?v!8BZod*V<B+dmWt*&=dEN{=bM3;<VDfR$2j88lhB8*@4Z0xy8D;eHWS==<eBl*3k8=~?fJRL#qQfVlwiY4s96*V{cP&Vi^r@_t-cGS1_N1"
    b"JS7wCfvS*%DzU&IS^vd7L{*zGf{@{%YoR7)cy)PSdqr~vLNK_%IlQ~=Pm(Mt?|QxK%c7b$EOlk=2rO|3!=~5#5)U@O5DB+UONjy-glqn0F`GD0rw9Jf;"
    b"gh=L-IL;ntPR(22n`W1A4~1>)Pdq1_4{HqCId2AtCfbgFpvqm7e39$N~TGASOhZ^~^i{NrQmDDp7r0PFmme<w2ma2worSos}2+<v~>H&`XayRo>FBUmi"
    b"p!DcKIE&c>vWXRtx&#%amp9W<Qe6GR9+R&h~#3_=g)%Y>i;N7YSY-mM1j!jib;oXY4C%VuaHKTHVFJw?{<pfX}kmcXKRtECmcmR$lfm=M&z<k{|N5?^J"
    b"tFA;+5p@gX`UT&6;<S!9|M6Y=IDIy4Q*2n%5Av!=uNnx3v4PZnF<o6(K_>hi1SN#$ph)vdtJ<^F6`j-eH2Cq_G>kozuo81(b2|+z^&E?usfMrXg1``4^"
    b"3HA8?7y(85VM35cY`fjlMi^?<hYu5iA=FgfXS3J;%Y>kivY2EBnZ&-6+$zg-02ayRie%1VG9XrklM~qNB)FLeNF#qdsr}EF$&lq0z*$?jT(Rhq-b-74j"
    b"jPU-XC(6OXfRqLleO<!+-8mo#bq^kpW-!$IdWA~xr<>kX0Lne3!%VjHkYyh%z3acaj2-Sv?5Wkkpf<G9=&fI+?@0PZGc>Adq?D8wbq?FK`+#Vo>(-5fX"
    b"Gm&`<b&HA_EVeC_A08a1vm)Z1zf7_}~f-8IU^}sdQ%=is1k-48~`{SXOgI<yPb}tHm<!I2cW3a4m&`R?%$t#-UV_nna_J$ahn4cwj5i{;~%pyxn#;uqg"
    b"8_2}4LqCb!MOq4HK@yj2a*r`Rybg<}_)Op6?0{P@BY=4tihq`@<KI|d9>nF*i9Y7yj}k|qs}QJBco68l@%6hq4P(q&2Hhe_?9PZ!uIDWoUn2D(8i!&2)"
    b"8!8tT5FD=Q_c(GgOF(se~HZG;?rh34J9jY(kAIE;kPkV}49s=@LfSVAKkoU14@5*{RJR>C&Km)Z}DRQ^sr`AZkFQrAw{bTeJd7TN8_P7!Vl%0B{p)y{j"
    b"Mb+O@QG~Vjb(H0;%$zT#UAxKvII7I;sl~hgad~ZW{w$9|^00$<6qi8gq=mbSD1)bO@#x~DQ@a3`bY8kFEYqJ3E5noMrn;r6dU%qTC`{Id3cO_an^-qU>"
    b"`sFK(S-rxGze&^JAPVg3#v;;Oz2)9w^zV`c&T5#5DN5j)Td5_#}+Tryi1hWW_3875@fNT-8>C37u;AScnD}Yz#p@7F8_zPN6DwImA8DS{dffxMNBO=J9"
    b"VSOG81AHw!ER@>=g(^_`22kBS;GD2MwQagykN%09}@sSemP5fJ;u(sZ}Nc3Ti!w-m~G5Stdt3)5a-p)tLmHljiV*l8x~UB5Z@#mb!uAxxgCR#ch;WutE"
    b"OY0(^N)1YsVw)Kn@}Hdqwdu8y3l7exc-Py=YCz0eAffejNU_pPk1d5!R!5E5Q)AtBJoy=8&R;bWu+9-Qh`9QT+|fHeOs%`r0Zn<lbk!!WX<mAzDweNe6"
    b"%C>In^q-DM+7recE;;;whdO)tC(gkUmw+An{A%|)94ZZH3A~*5#cNk$C**Rl-6fLm7Z1?Bm-#;5bHWhZ?ACPOQ-j3LNv+k;uQtC}tJpW+OQ&qC@KSQ}T"
    b"WZ#vW7pQIS;cIY{m*iyxP|6*$!#a4hKw_m`>j_CLjR3;TIa3+2=6o#%<ttU<Zm{?yo!rVz*}zRJUx;fb)oB<#zGvSG3D4swi?)vIs84uv^^0(AwYhW6f"
    b"Wa8`MYu@5%9@S{jP@zHejzTZ4N)U{68Ff5e;}?6)eXEVGEH(L%rC^X$r0`qxkhnDZj|j|077yw*W$<Ij{ZToxBw_-dGfk5B!E3B3Q#jB!i_=U=s4=r)j"
    b"F&d^PbPMc>$z2lX5FWAWEwD3vdBA)lo}&#)O!#haGbND<NP!P+9(|>=mCuEExH<2L&r%fNMkj&CkXih;V%XF2D_hDpGn-85l}0z?IdsgI@0kx@w=|UgG"
    b"hJy{ylm7NX4MDmPb(X`d;zAauBRpqvsCfDgRWg1F&wzQ{YlH-COEg&{J$MZRO}-TgpLUx15%oZ2<{=NEE{5@5qyC^v*N8~a4|X?_4M;&BRBM;-M6lkQ="
    b"%%4o>k5N97iu>??HwCJo4)*eK)<jZw3)ms2=2sHKiqV$2ch_vNA=9ZpW%l*E;@D|B^iTs{4A|&ehg|`4w$WuP>MilOuZ=*~&=+^6jH=<71&=%5Wu-VIh"
    b"hFnxfTlOY?+Anf(ok6eetVA*CF(%X`e9<k&pxql;TV#rU(5-@e5cg+50Q**DHwRos!^{SPkL&*fZprm3i`iz5Ut1x}+8l6!&Qo%Fu!N{wYmT^N6wzwV5"
    b"8!Z*uDL|DXk(53;tf%`Y=Dcn9n?mwCviXK54cr3T1P!S-!uZb>sBc$ey+TO5o7wiUt|DRUHYc>eg@URt_*R}tcNK#oIxR8Zg`8>HgQ8!iN|k`!nxrs(C"
    b"y*K#G};^cs6*e!Tc@|q+(DAQyaboAr(R4J0z3~4BR4nL`3rpiA;cn$!Z|*G4lg|jGx-xUZ%38c6?I~kjT`nC8F&8LAEF){6bruFoCS68+v&c>qnBjt1?"
    b"vYEe26=`bD<LV35$dDW(a*_XpV;;$6tn&TApy^IxWfL0bcU2RwlLb6R5Xg|@_mXf@IbwoJ*P^=7U<YSPF?<>yLzq$@21q~LX=0Jj%ZurIWQ{$c52O5*L"
    b"ehkj^<5`{S8L8MozKgGQ`qp(fmikKtHq%A=-wXg?X)*V!$6VLQ=(~T<63V&nlIM~z6O&8_FM<wJ8f{XQqwur05x|avFdXiJO+O#W>crDuq3YSZVqFOg-"
    b"&~d>Z1PZ>u);emXIR}jN$hJ%`Hmwk8cU)WjD)&0DMFfU2+YUI&uSmxRDm*nvCXt74Ie*K@(B>+`N^MT|bh)~-XHN@}I_bVAd)h6-?%7kWh9ch9h4p2%J"
    b"a_Kd(*m8H?8Lg+)8&`w&7M;FPtxq(STOp>PxiE+YaxzZezK=7Y!lg2Igd%}BxYn!HGBM%J>A;Er5u(grGBzWkjH8!U<*80``P>Q?H!PysZBMw26?_VPR"
    b"0@nD=^{eN7oU$IM+E8IpvFU-N}!Q>xgb7VN^lX@C<kya~^TSf+`-l;iMbAp16!_B|tT3KKpR-A$(KtJWlB-T5*)!?0ICvh`&jc)KHbg`faVIw>noOlFx"
    b"r>0<$W?(ojj+hcM;ah)1V%b{Yj$uAhpg_c{s4PVNgCqoiKL>VK>INwWC<IyuW-R~@&2awybkWoS(W`cL*Y<NBZ%HCK9;UVd>_gQt)b<J-59k4d%3{~qF"
    b"VQ=!K~`=IzZOu_0ZuxRp;4rt3O_(<Fgr}uV6jb`XIA<}?9X)rQOu}w{dXTvhcO>#IKUcYMgT$nE@;O2E`Lv<j>sj>ZQD#r;n`m!Pk*>$KA2JK*{zNm4u"
    b"B0L2C5zrl0Xdv5`YDaaCx?J)=bq}{gIop-;SlhLb563#yk20II6t!#HCMRb=b(Le^sD!N}jLQ8jUcCsZne2jHbc%vQguZp&8IGn&d;pp7;>uCjQK`J51"
    b"-6#Vt3>6<p<awwZ;{cg0FWmclp4EKUPE<N_JNU?I|4?e(l0Q4md)z1=q8{g>0VVdQ2-c@1Cr6C3CYEIJBMU-XCcV`tlIm;vT@XQ)8xRiaio5cJ{`}NS4"
    b"6?y8ueD&s_2S#k`rrDhiy5eP+JP!qOCWYpVo@#4<Wnp)rTepvR4nv>mx4`yaCyvnDS=dUT7{M@#ly#gV7@EF6X?Wco>#SP1~FnT!~p+RCqT_`QvP6wE$"
    b"j@MU6waty*)#HEma6=BBaCAqyvaNOo!R9ID;~!7)M22ASCH+P?^8O{;=a_Bl$)&V@*YJETTaH`zb10jE<ws3QTr@ajd-H&qdI<zdi<P~_Z{sZ$v4lA6G"
    b"dt$GF*Ul@T#^A9rTrmhI>$^BNfC5F^ci)|_p2P`3&TifMx^C{yALxV=$F6JRF#n;#NLN=K9P4h1{c{zHJcw*_OiYTr5!jr4m!xd=DRy*xki9{j`3PT(h"
    b"N)2vfGTpnSm3%P+EN&{@Ki<Oa<BBJAzqPb_gG>iI$h<($C=NG}zNLyLt`|z`hUK0KrpS4m4cAfcLMQU%5*9ZnEnjwew)@B^j2KsfavNBq4sgk4>Fcubk"
    b"VmBAyTop%in3WGDUKcByA_d<KB0^yr>h!_LO5yLJ9mT*Q?kNI1UzU7W58l2<di_!o%{jf)yfSRRB&k~FL5qfOEk7$ExS_*(28wW?NV3iVHi&?PDdH$6l"
    b"CpnSWgCz{U!$$SUq{kMPFL78a{>U0H^K(8A$RwE=eqhhL@QU@}xZXPLG-C9F^q+9JzERav9ap5-zS?EyIb*G==ElRAfbKs*wp$@j>X-C68r?;97djCNE"
    b"$h>~j;6WM(oAG|W*Jg9$;PP2cU*1%mNjh>IGP`n)$<2zU`0Mt~RPbulnaQk#}_0b(W7zQd!SxCB4Om>^(({j?&~egH+Rc^>9&BR?y5bTsB+5h-9Ym`cu"
    b"|T+!q37Fap>wK;I6qLo^!J?Ev76)-x-qB6dl`m<I;4aRRTlGc*{=!(XF%wmlo)XJQeZ8rBrJ^!tR()LB|?Oy{SwKrGxRi%Y#62^aJ+EI|MttZd8I1q(S"
    b"LT$z5m0#Tbys$~TRji8l)3mDcw7x7;<<`V3)mx7u-cTaKFr-M$Kkiqxl2a9TSSJ`DI3QszyRgOlwWM~KKSa?Yci&mNAyELbn1*NP4O4)fmBN$7O{h+x="
    b"r~sJD2<1p8ncL)XXPP~av;U??wg8&kLxjjZf;}0QL(B;CgY%+<8N(oifaGkR8%b@&+b(8qIA&X3065mgfypOl{Lqsdc1Hs&?@<0Vi0ooRI9qIxKFrl$1"
    b"`knG3yADKTh<N13sEHL*V9sPrNMvAq6OpQgmJG-%12gE%?~-h-_GVf*)1r5oYy&U7PBZZNU+Z$B@OZF?A>!)q@}0c?oidSy}m|)hVc0UdD{KHQtxTU3b"
    b"a|@SrQF(JOV)2*9;FipjD$(7}7|rlA_N?#FdfS=$UnB^jKDHASg#FPds1x5rM5q~xKq<Z#DjgPR)&0;U_*s8Z^WtPtjtHOHx4&Lx9V53*!yj^-C|wRa4"
    b"I+_Pq=n{QRi_X1_`A9N#3ZCSGq@>k317aG>UN#D<sivdj8^^z(0+NVBLebAA$xqvs><g+#KB07i;x_oxO*(j!Nu1?M}G>TDOc$G`8y?09@*w}Wh78P=s"
    b"%S&CgCs3MpFAhSsM%$@4<f<)dQ4PX=EOX8-DKEF;wv{3LL^JM5y=bRV%YrGTj<VUB{H4jFqRMK=2tkY`TW`ga^VvPEG@Gaw7ui0YXlq*XG)=qG5Jn$CG"
    b"3I#V>$~gUP;IJ5-kwN(B7lLGgDpF@zeTm09<ywE0;>6hc`h!{jhJ!@0tE0QJ#!xW)U<uw*)qfgxLvzlnp7h1ZA7Go@erplURpxvVKt*{HfSK+;g;f{&W"
    b"~2NhP6;pjFRG$;mAoFKU>t&C>g0P4o+CGuJc=P`n5smYna8gFUEru8%hyh^4%`J3d9nx8(ZA<eV6w}M(n_jIlLb2THqWjae^{pHPwEd_`ND&=EERp!5}"
    b"~kVVw@AK_HO%Q4hZUIe~z}e;N$hW6EOUa9YKgOaY=-JoV4t@u$?SDIQ$W*LghsrSIo|{(dL~2qm4amoJ5&QU)@;R;_5Ol^mk(&p(`_T+q!_iHrY)LI4t"
    b"peAHeKVn0HO*%gXmkC4T>KzrFy8{yJpU0aT?$k@|WEx#m!Q~3o);g$$ax;U(tMZh31pAsngtaNR8Sp=Y?8PnaKpPS{Y56&PIl5)#IBgjE$bBS)O=O}4B"
    b"gL;UOJI<O3|MF8SoYVNw2pH6rzrCYYI6Vltje+Q&_T?i?=vwQg5oldoLq+f@euE?M@(A=0$}9O4Ztf6dcBwP+)!=9WYwnN{HCZ7J2RLGWs&|89Z~Ai?O"
    b"G+l;r7c8nc0*b-#W?h~dua=w9_Ns;6KV4H6bsK#$;vM6JF!PQ$~vgwo-dIA7#RW3_LiI7K8c4&pbdu+5=l=z-pJn`=fKEZ8`f^nP@6v2mq?INh@Zhpfk"
    b"<$%1|t%nt^tMasmpDVQ@GZa+!_5%o~qRQY(^xIK$h>H{e}N?{t^k0wckC@^q}@nyL8j`g+ofWoA#D~)-REO8X{Ql`>D5l%!)zVvP)`eZzW}9stjwEkX`"
    b"Kls`Ewd%a=!hUSrK#I1~kmH;}H5Y$GjKAM|tQdr+z)+j619=y|aA2mUu?8^3PQD=7x`sPA=TJ6G{h%BPet3Rk`3awRBuifPfXnqMXX)DBsM)Sf|+UNI&"
    b"CjoGyj_<`gf>2ia%#WgMfHV-5p$}83t1cf=Z@i8XfT)i;~>L8bub37cMC|@Rl!Y`C%K7*n&ZF4zgn)9Vvp7Oq^rZg%+Ly2gavYibIht8-3<bzeKG!W+~"
    b"@wWVroNNkvLZ5(K`Ti0Knr0B|jshVvK>5ogXj*Lc)GVQSv%f?Fd|HSh4@rOr`49<^q9Sn-Cs+3HO;}nG-w{(^J;WzuQ1H@>NFe4GVVxFWq874!sRUh#!"
    b"s8)$tw$)>s08ADcO~aNgC4#?H_TleYs4O6kg}&gR08yxx~lrcpfD81CSXS3o<VP+qhb5f35dgpAubDQA~2J`bb_J%`&PS*6OyF)Lnjzoa+~)x@Z=iyPp"
    b"K>w$Gw$x%WPE3{YNYuGKWfN?K`MO1)vcMsK%ha><;0Q|I!H%eJk)=E}eh^&-En%$b4Yz=5TXlpGPl3*QQZTw|0xyXM3nyMgmZmpTfmUaVXSien<dxGm-"
    b"BKuHdA##`>}VmgaJL;M-IDp8eCCoU;tr^$-fzA1r{SCq6$?5XjAaNdTK(+z42=hm;fgL)Lk-kT+}Tsi)47zBd*Ci&V;O1*GhSQGX=9HR1$OF2P>tzxAz"
    b"14HodcySv9D;O{hmjWANm!6%a#;3l^%IZEeOk~=G^X?v8>S)~~cA~<i<2&StPe0TszX;lQn{rTk>ThXG^0IGyJWYh0-XmeM;Gyrm))DK+0q*E32r2*6o"
    b"GrvXUpIARvfw(jPiBGi-=Xy%wUV5f7XaKwr%23N46!N}71E9es>g0D$Xu0Jd8i2+FV<^qv@)}iZp1KuL;kQw`tk=Q%du^3>PU&(k#A4CdCX}dpN0HmIX"
    b"w>)?GJyH?3&vT5eS8ZQfly}8p2<Sxh~i}nk*Vz>MP5%m8%`=+IBzj1eK^TBnvNBAm>}GMZ0;mltyu1WHeC~(?$%@uB4T5cAZbdIwq=Dxrv*4fORGN+w+"
    b"cDhd3#BxsYy6*M~yY3VbZXywVW#|28TJc869c)ulRLr8+U+<a}ENr?)5b6L|UiY(d1ZC>$swz6q&W&i<cG3rBMuZ|4X)k*uSAEC>0Crph%6Xl$GNPcy+"
    b"yd5hT?-$E)~jp|L8vvmLR(M#sCZtt~@Eyla8Py8Ml-a<V6bN#0vaBATB3MNuzwwt3rr%Zuk^)$9$>yVAc;;+Q-%mCyO~Hq*9+LwjG{5??M-RM&0s+7aP"
    b")QCFM<aot=?8KxKD#fWW3?ye<oR7k^=)Q9(2Y$_6LZI+rCZmq;C<Jt6R*fc9LEu;-Woi2$0+W54z&q9C_TsEG3Ly7Pwr~E7Lqx_)?$OshSaarU*U)$EA"
    b"w0AT%^78U@b=vZ=mLN5YI5Owrx^-kZVH@6sBNHh1l~p5EIU_)R4rXi2k%x<e4lSW+w;WhybfNZSztT4@i%Y_ymx)B*b}YQWSjeFmFDJMtebtFIS{7C=n"
    b"w^$9q@ItV)9gs;-Sco(t>azSlFN1~(iH6AexU;se+I0ng!bO0@gzuS;c&?xr0}_xZO>}oEUSebj7F+@UUhXun!ppS-nmdcHTuy!=Cx;)-OKjpZo*z+tt"
    b"hsS9X}wvTjLlK$OL1`L-INfeBl}e<gDzB;ysEX2n3oJO+wbZS_X~ME;%!gGCmc;b6Bhe62Du&8p!%uJVilYPdU0f3hK!Q$z7RT6{Az?dK$}WB^F&9cDp"
    b"V6wAti}W#43EEcU_agiyVTx9}}=BF7PR96!?lyhe4kwwIGP?}fCq{n{6sENsD<y<ig~i(cTB#D^}dm%sVWh&-gy9nVI0ci%h@-H-XPbhY`DR`GTZES6p"
    b"v)zLvTh5?40gMecSDsj!+pj5h?>l42Peaw1_lt84Z7X>kQ<!Tj6tg&*GlfV^A)}|evb?en-h^va~Iny<vYFdkDd$^&h7_yQqtEY{jNMSFp7e(>4x{u7|"
    b"EM~fgjU~)nUNlK@o=k1-eh;gnfnL5>s9q?y++AWDyr67$3Yw~%yg6>gCeRD<zAfBd$nEa1Gh&9?@-4%y52fzDa~jj69umfgzwUTxrxx5?VTeqWAUSmd@"
    b"EJ$fTq9cl!S#D&7$9c#>4k>_>CbFOjmko$D0GXhxuWGP=e8fefYQO_kw~J2#)*#gv`Cmh6K+@Crk}-rj1;ZvTk<aKoMGBDCa0~GrIK6ScN`6`9#scgvo"
    b"?wilf|z|AE%pF!k@(mdmbWbCv=K$@5hnPY~DUktLO;a?b8Tyuj*2a7;nUCqelsuC%SzZ)<clmw-qR>y8niA?cEF~u0AaHSa>Qax6ufc{Lxo;bxw&EDyn"
    b"q8<5UZ)?Z?2<Wo$ZVp$H$ca)uS5rcbD7Nhq#an3j))CASEO=k@%jmev-YnqV}E`{l>cTf2_fHIt4OrFvy}X^69Vbv1-dxm!JVDd&F3zU=vR=fFb^jAs9"
    b"LZGUkHas`URT9yT5$0)0DK95ejZO4;QIK`WD&JRcwa%bjC%2A`*xraZaO@2*ZCTpkfb)s;6a$qS`p3F`VeC-hAp!&bMc$v}~iQ(4es6o<i-Pum0FKHKZ"
    b"bupl`vr^tr3YF1%1@`f!8r&?GGEFKmGCzJW?wdi%ShNxFqU!aG;q3H*x3yZRz>s5x<>*aOka?tmqN8juS93Mqi?|Y8U5`UBAUX~cpg?VyvfkrCV+<GKF"
    b"1)fvdj|>aXfhTvr-Zn<#(YC${>URigVmnSCgWC?9K?z|bqZIiqfJFuErVU<(X`6=ki-zPp4_@>MQBFRfphlb%g{O~8~a;%gm9yVbpesL#~VE9L~;LV!a"
    b";xHSU7&V6z`VZmG5xa5B+a#@==g}cX~TEuRU(4wnQkkcrPBrT&y`ao)`&yEs9pD@<w4Vgt+|i#Kr~Vk;*9jya!rgAV4g(WE@A1%mkeH`h0vK6k<FA4mQ"
    b"W_fTQ(qEelFo5O6waAZ0SV$GRRDIZw41(W^A=fi|~OAX<exRS%lZ8z&o@<`X>7Qp>x16qTrPhMZgkNXVRa6qU}o8Fclr6I)v(nM6FE7i_EK#F2ttU(06"
    b"0z@CBX-zO&!a*22-3^Y1Fsw4Gp<&`7nc$CT~eI5Cq@~k`h1KvY~Y&cRM(*bcpw9$>UU%4$>OK;3b?~dv$hRQ8CP8&idKU8DoatG-xT(wtytlYZl{J@1A"
    b"$n6^MK;nM6D4%1Y`xo&xsfK2_EaX6Z#&&uvfQT2pe1`W}r#iN`D^7Ew0dW*;Wo1^{-F_Q~qEe1P)AbWF>i@ZK66kEXf*rLTtDCnar>-bnhZYuQzdNnLS"
    b"9yZ<ML+K1^7yh}w5WJGd8KOyCSwUBF*Ttw#;-$_+;-aNMMP5{mv|q_$Dh+v#jQYM*!?kc;2W(pm-bhATnp8^7ISj*+Ll`60e3_mbapAr7mjcedGTR^%h"
    b"Gk+&0BmbPq5^;n+Ez#$>&ahNbt~HNdc+}7_^I)&=0RZ_aZ9n#qV_Fx9XCp(|9v-GB;ZI+eM^1-Ni`1eR&N1;V}S$wo`*1L<Tyk)zdsZhzzgXchlTXH<V"
    b"E0Qm7`zr{pGQyN2HD=kFL|m`>dt^-1<5D2&hNfBtSy#hsh#m&QOEw<9v)-R0?XKcgr&{^3w5fQzTD?0-sQ$V!&b%3n|2_Ykx&8iTg?Zq%Y)Fo6{Cm&Tx"
    b"3qcrQ)5fkSm+Qk};L2d*sgAT-@_H_|O3wSc}SK8>=2cZY`Lt~&<U2m4iI)m1ZUhj_b(p7avqI}UKet&5Ul!?N0Xb)!~YO{^TfD$a6h(|DYMWQ@;0dvDq"
    b"ePQ19Gz0e{=cV39`%f|ad@*I(553~rv6e<-ka(DGG3}KeXcu@j8biTDOy$8;an$RV#y~VlQ>;hEwuiWe(HIJhoR;>3;zz$ov)<w?Qwo^NgU{DXl{OYbq"
    b"11Ifs1r3+p{ro)J!qwnOMWWvYYejWp6W2ChsdGimzTu=7Ef!kXWAvoV=SX}xITG2K!0B4M-BmbpN;}jJY259VKSH(!$<kVesJ~Zz1|$?p44MMf)MFxn{"
    b"K7oaxoy)vffhH`DHQ4l5Du?p-(J6`30~ncS8R=G*=!O+h>tnp%?w_`iK{<8{l0M0|q>kw|K$u(myN)5)GNkmO$QT=o4gz!l@{)PkBC`)tAJ;?LwqBUXZ"
    b"(gNemJS;c$mBAt=vZ4g<Yy=;?H~<l-o|FNXo8-;P*h7&v4qzZ?b<IB?7Z<wPC$N9!9g5a^;;=-{Z#d?*ZU(T{VtE6fKkbA1^MP2syoSR5{9|7szSH-rs"
    b"+h1_Wob)jkVh-ecf4pOc0MarM~Fc_dpP<wgz8iIINwayp}DAX^M6fW$#`$IgiIRTZRyLlm1YJc;W!O*E+BOP;<Y}UiAG719;2-&qeD$8-2$Ctw}5FaOB"
    b"d|7znLIpp=axvT<(B6E^yjQR>7$mA7ZVH+M3hLJ=-}Gq%LcZ{=I1j<V>z-N1QOQA2qD*rAFc@e9A+gDhE);-e^UGkEH1iR6_R<_CiHG)OFicJIr+&!^b"
    b"JSq6b(ef2Sh+H33?kw2r4*p0w`t-TtiY8n?(B8tB+ef!6b|?N(I}t`(Rf&qfM?~)D3CWsS;&0khxQdsGD5-9Mh+$DchuBex{Of@sH~)@E?6#F#qm`r*h"
    b"(pCBR_1YdS#_ep<wsJKz>XcEwaDl1P}}m?ngAd1Y^j^33R8Y9wD%K@=G6u0!=7u2jmbzrMXLa$O(sH4Iw2ILqM=U5(Q+tpm<Uu7fRPFRJ={b3`L}E4Fp"
    b"Z;diM`G0S~>=fV;=TjS@<Hw|yjPxvxY4Z9qTj+W@eI5GkCAeiIl*P5?fm9b>AG(ls5{UUCA!Fwso!&!95PN25TSe#vnjH5hS}q2`yIKx&K_VFn!xjiUM"
    b"CCKPUMVCGPj9y7#(t)?0cZ|l8m62CQlH3~ZAB*<o7!hrS(`H&ODC8sY=NDGYZuB&qs@cogB%MUlfg&v%npd5Hy)ev~y!yx|4O(0$0sbspW17d<NHKA!!"
    b"lpLBe^uzlVC;$W)U2V{1CTLffA7%oH0^m<$CeRYZ>a@3*c5a4sO1@gv;!i~XZx(z(=d8s5UT_OC(>nRTrre)s0oK#nK&Hg$mpi!3=kr_k(efs{5QDhb="
    b"P8TQ>dHP&&op^%$Sz1f<oJAF<j^dm+7U?tiYb;}qX!z-WV0r_i)$tIi|%J&n~^-tL(jiS=6iW*la@7{O2+XwHL)WMwvtlCf9XDbZDUN|5K9;2p>$?H?A"
    b"l0-s5u%tv+`|PHiE0VqwQ&#O`4@9tGKV!h!GgTla0lrGIv=QL=s%R8YN`vt7;%5`e)@%6?AWUe4K_F$#Wf@G>@LBvvz~7rL|g1_C`Z+girH|wLdL@UEi"
    b"8yb5aQa<CG}t$1^oqNf8{JyLM<Z?c$aST7+)bE8U2ydNUM(U6y+4H@&B8rxwYioFSR6Q~#GY2q7em?V5(46`#rUd|_Cf&f90rRD43*#?w?&Sz;2=+=gF"
    b"g$%{5y^3IdgHrHwSSnd~)kYZvUlMcEnCJ<{*)8^c7C+<NhbhffC#ShR%IK73b{ahMN-;c9G*@5{cuI*{zb5#{4(6{vj?b_~Ci`f0+nBJC(cU_;HHm}d0"
    b"n(69?(~kxmhI*EG-y57WH)o;@1siIyk2iXjWsfx|ZZEe?fe%v<O4qlm4L~KgcSRPHfV|l<y+ip8F$*a5xL!8}p;~llk_`DI6%BTgU!#P~$b3jR!~MTv-"
    b"?#vS+u5$*+|Xq1%fVr7hT%bJ#weHBq9eTS8L_xlx=9hmKA@(UC_2Q7pR<qPE`7jhcCg-ehCV7VryVn-tIH8q)1okbJTI%B1XzX`ax?hK%%C9K&<pxiYB"
    b"t!L05X2u-Ul=Uq}N28(G0WAb_Am7xmjOslUE(8r)?QY`7=f*-<87?ORkE*v(cmWa;GR)l22F^g5)hI=V<Y9{PJeeze-K50C>@Z&>ifB-fDcW($3$AYRH"
    b"RpEn^hn<m4QIA0;1=O@IU8)y@eirz@9FT8~7L_vdXYY;%SyDz7FbyAB61BqdN`9xI{w%wDkz=LQbXfld(Y!`#mE-d0hG;GM&~O{GM*gb5(fE*I680BF+"
    b"`!=Xa3fLsEnq`@cpCzd=@%n`THMMO>+PaV$SAwsxabM)C^i*E~ZQTyF!uv{?=Qp>Z}rx`co!uYhd<FmkSt3Zl1I_A^bESv5T_Gy}-w{$OMdTS3(gheWl"
    b"8Bq~&F^r5HV!Lb#omrU|UZ&GeW8>alCBRNKXe^o5mKUhZoQ>M9i3Z>*-jIW9Z-84aukVLqg2$bm(@;)_l=raf&)Zu^jV+xUTyajNgy!ZQ<r?xs>G?R?%"
    b"c(ee(GZA}h4hY}9plhk+JF+y30e^chSyM?Jp^l#;^yp4ohLiKdhHGY)}+4wzPHS~FlH3d7W}jB6dZIs<hk2b4u|bWqvQDWf`M%5EQF)v$ZXeNsWgfQJG"
    b"nX@5}))q>)>D7cEG|xn((Ah0TItFC6}E=4uxdodaN93b<;6gSyq(yt2bIb{9#Wm$Uder<>_a^Nfoo?!3t%;8HTG98U`i9!;d-?78(cNqpm#qRhHi_NDq"
    b"w5Fr~9J#j^f!T;-~5hyAV5%mKM!vr~;0e$`daDXmYi!mfVuz`1Gh(ii8aTJD~fa@1(KnJa72EVLCTqR3PzkPQ>Riq=Uw7o=$u^z7O(VzKqCyVgBL9kql"
    b"Xh0I@7uktLNeA-)alK>&gDjq{56dd{<>v4c7ugNZ4gPChuR%~WU+gfc)QqWgWF4ka@D7?jCvxV<~!M2cUXf|C-oHtdpO?|thFX&~OP-#xltkCt-4k-@u"
    b"-}|b~qxIpHPUomkNHfWfI)upNO_4WksOxeEa-b|NzVw`r_pH~U_bpl43e`^wW(V~ndva~+$_4Tm3TpM*c3Q!radmei2MMJiO;-G*iw~N1d(9MnU-ipL%"
    b"jkQudtD{g<t^Brp@(sM$ww#R^Onr287n^QS@z9M361KgsJBhvA=m8OyL>)Rfvd$WfW_U4#h22Nc)UZ<+<(J_r3R>e;~rcK`#crf$@ry^n7fvQE)(N`(!"
    b"AS#JW;OZG~A^^!4GPno=?O)#GvA=o>x=<*4~+`zQ5nJ{euUsgg(_+4Fei-qNU8qS<!xeQor2#8}w50ZDd2a>ZpDluH^ycqSBCe9%VILNn}Z%k5gGSJ#x"
    b"V}<!xEaN-YA6@?wk<SU6Q>^`DqojI;~8^`Uv^6Ndez9^_V`k#S;Prp}@4kFCY_FEf_pDX4~M#?D3JYtwdC3GMoFC~tqRI0z|g+S4OjLcgBug$z{4r*nh"
    b"}s5l`rJz*Oe@9hE$coO78x-&|M&>bXHHAB=y_GJegCPB*94U4O;*L?0v;{BxXX-Q}9Ktf_d_IQ@QQHSm!FBC%@rE=z8$tX9Zm2~onl7<8+<ym<sH{Kz>"
    b"(HSXQH<(J96HQA_;!<A3?%L9~&*$SqrH8GQfK6p}-Sjet@SQDSZ+`=~P?q+D>kVYg4sFwt!Z9M;?pf6-ie|MEZKhW+Tv>OjCak9uil3_=VMC$_xgJbjO"
    b"i69x$&0bwuc_O+`Mk4?#&(%c1T8@9kBgTf_bv<nrYY!UUk;#m3LuIK%X#}B`jhl&K95`$NN9XkjV2_^C{UeR>1mN5zn&*`$isFsAqBDLdJJt<R_SobB#"
    b"86X1sc=@_cZKsW*S)&XHUS-VszL2DX1@58+0uPq0HXuuH<D5)@?s4w^Sj?iEC*1qf}tDh{6U=#Uf8S8OiPeulmv=M$jTAJ=$oB^3o!ZVqve$e@ctMk>u"
    b"*ONUd>(sG~FqLj<i#3R1$)-@#gPyWJWv<&=>JCK;dq`MY%k2dz~o=pjbX0}m@>?kKU)gkyE5;QxJ?89+(Mg8dU(M3vv~bPu@@9el*gE=U)nEgD5#xC1`"
    b"q6=g_w5Zw2A5opbD-o6cK#;}!?`Q*c9Uir(!;Da(~?E8b1e%^WIm{&{t5rSA+(&MA<AWqT@WN@httdEL$&7O^ouEXS6#*c<YEowdjKm;a?#_HwH3o+Rm"
    b"!1pHOc4Z}E6kOHbyb*IH5guQ5CsvVEEUvYYj)d@+aH7Px)GX#t+)Y;uJJtJx;$pYq#RiP(PpgZ1N1@2&#Y>FZp&FCwofZ{MbG17R|0RDZE=qeO+_`fvQ"
    b"Nfzpo!7{eEm&<Zs=Lt;AhkP)yhrkm)TzF0vr@a$nsh22>n>^)>(IWWno3=59_5aq_vBrNey6pR_&e@$$pLu2>W<QUtVM8)l5j6Z-FYb?uEduiiul9h!Q"
    b"`?Da}260*2^bMArhqjap&Iyo$`OJRmCc2yhe0x;|G0Sw0~+!;k04m)%{Y3;NOxFHQGIcYDlD~dFMr6H+YhFSkF&W79T~;s+gwuGHuN1qwcVd++eA9Ewq"
    b"&WOINC3kT59jzNb^j{l#@BHVbMq>rPC&G2LN4N*reLe)r4fF`YK*PHd~nX}%j#OTNDpDQc9ktZ_QDwcs7(6O&V`@--`lg#b|6KB`bhu~&?$PuHC76O-c"
    b"sIdMO~S*{?68CFzyNxt@Y#vDD1u4!u2oa8>9^}1NHXV<FAHkI}+{?0M#PD{*{=H;FjIewU6ggzb8Uwqf-DO7Lnyi_nezNwANamjA)JLLiNTf3u5prHBM"
    b"dkQ3!4t&q;s#iP1xMxVb&e^Y_DCF0pU60R7brAcgK6!DCu7b`TGe}A7=I>DH?D181RuaX~M8&@<({<p7>{j8wqOouXafjdUy5@dBGOm012|_C1Zkz1pe"
    b"&o{w&fm52WA7lJ7Y81(JYR{lL;S={A62ZN1oIh_qq)(w_Vn44E75z;Ff7fW>iH<t3Ue9t8Fi8K`y<G~R?<rO4olJA#COC@(A;y6Urg(ouYB!2z)Lek*M"
    b"`mOPUL=Dg=p$?JYP1V&C|8_Q+rg_QlDXQILzLonn+MMV^Hrg=uV7Wa6Vje8`ef}5^a<mYB=WQnSPw?YwyV#;JCMER1hW2-Xm02=e!07L^U+1uDxHBr;N"
    b"DWsjh87gY;1}cQLl8ZZL7YSB$#DNNA@#N9@*i#WjpBS+(a*o_AF#I1G)cYwu}`RIHp&hryNzI<gIFaynM^MoIK%%QZ;LJ}(uN$oD|XEi&5r5;Us{U*&P"
    b"_Wx+eTYwy+`G(x5C^R*LmUe;9JJ_?0})$$!hdEh;^Ztc<k+O)pDwrQ^Z<%HtO103B8t;`W>M7B>**v_K|;};_1-Oskr6lPL)cN^`js1CbKP9S_>*Wg$a"
    b"KaDR-6VYIti5#To(nFDJ--a}48Q^y4)2L~F>6KmkKkQ3D(Z1FD%bcVH72;?Nk|_MLeLQv^94)f+!9k4PUgm!weGBM#Nnu(w@YC6el-<y#ETR39_YYHXk"
    b"Y&S(55nJGy?sfD1C>CEy+R*H&QbgF3spUCwugl_FPL?ygOqfmwh&Ee<Uz_$k0erO4Z+b%`WrJSNah<-`zQxw<e=)6=r`uT5t7oW)o9DJ>V3UEuqnB0d+"
    b"5>hcFD6=Q%j3+IqT84YpPD&m(8~oDa!rQd3l0+RICL9ktfB2Z$H87l)CmixtRR)z*8ROhZhHRjPlg_ir=(+!v<IN&Y(f9KDu4ek;yW@NHP;vMPGYa|Dc"
    b"X}nIl5e<>AFaLiypK9e!=j^J$Y4E~_PaQMBo;J#>8pB7Uf2)MPelDq;|AgFd{liDNTU?6;vY^M@BU5IdruN%XGSu597FF#4cU6?PZ0&+J78P7I^crJ@;"
    b"fX;^f4m>*&oO`K(sR<xzTqpM$HSf^b<+0g>9qvSTf%rH{l06006ZOZbxvP%u?)Hy@4zWgyl&He{9td>HEw!G$uu0Ti_TNxYuan&8H`V?C`{b=#*SxB-P"
    b"l;bx0ct%10^qnJPNsEJFlNc2Ij78aIk58|Zl8JwCf?8<~#9Hr^qm)Y7WhIn|AEto5cuQMiV%590Usk~eG_I@XO2uxKsE@AHz?YSqH>GX4Iv(-Y(FLPS*"
    b"DhsBSvAeGV&as`ohr?u+6Clk4|AaYeVSxYbFEosSzPTjcZ)7rHEMCZauIP_u^G!%PvG6KcBk`-+%Htb?JMI@wR3Q`p0ruP$$Z?(lkX%yo_4<XeFc$@A7"
    b"2oHlX+;USIAm=L))bFam%%Gmck}&K5q>AXEurAtSM&KI8xRQxz^<}znPj1O4;MBX|L+!GDAzX_q%6HJO8kkg+q<{HYl&pOQ$|GS%tE!GO75ZIPsT4m3Z"
    b"gFsw%oN7RJucx}l4cjVePYNdna|qiKvvVtOm#MPrG}x>Pb17?5>?NJrS(kO@+#?118esqmzmDxb#EX&p}WjyFIwR=UD#)AUbr>o_u``SrZ>3W$}GEqv{"
    b"Y={mCue4CiZGL?j}Q!mPR^sG7X;-q1STKiUK(@uQX>_v5r;@1&s1T+h!;j|TkAU&1)F1~9(79a^FX9;z9+wDR^<VSipaj>jCXu#ULvxEp<>UM!W%5^BT"
    b"xiy#6>z$Sk&Ne9sAo<53L;(pI16tde4{cg{pS_}DWQY=Z-_e{hu^WGB-YS&NCt`8S70S`-)H)o+MPGNCsE=a6q{_S^O2v!PZAg2va<X5SpESMOZqFB#n"
    b"dn0An#%IdX-OD1O5O*eCFYGvIN!Xht1g-x`q_s|IEVp+GIXmwsYBAHEmkN1|3{`Xoa=#w%h@?H6hc=`$JnPE_++uhSx^i*P`69HK#L+&a@<{<G$O<MzG"
    b"<Vdw`WxlhL+o}yGRaF)Ie<QQbiUrOznOgp?q&rgu@4o`a%5>?ZAA_s}uti)*mC&6;X8iShvbhc?S+kD#lfiEvgerv($LwC(qEGu~3oV@@DBYr7kdWoo$"
    b"hH>+SgXq9tTEp&7B-jdta?Q9Sxr;tYF%DM}e_$I8h$tFVA=t5fU0C_9Nx?W{&}URF{O)fF!tY&jQ~Ktz#k$4iGGnY1;o_qeCZvgUZ}5HPx@v8mgcT5j#"
    b"cs<~9?-(S1zvDv*D+d&+}fuBabr5c_jaxPwA+*IM#5D@%R$|)}Djf4Y*;KkW|^f2lttkAw#ig~yPMROVg-%Es4-GYWQXw)cJxWjl|Dy_7%5Pe*koOF8a"
    b"#(Bv!-LPj@6@zjFEtTCg#FkS;fA_3-Smk2o2X<;Z-F`b1)ms<6s^CJ=;_O2+r>zg=KaU?(P^&TSEC-)17j`cqP_;D4VAdTWg_6f}IZXIRemP_`-s(vgV"
    b"rU?-QD0&QhPbzDQ<!TY>EoW9JxeeLU7=s=E<0#-^X`=bLs@w|y2?6D<3W<~J;G>io*Ujy^L9Ikn9tA+A$N<j)Goi3d}zOKebQ)Z4?pbazR<BY4m+I-=W"
    b"@wQF}B^baaAft-LRVdtwA87kzH)L4aevbvy>H9odyX{7q7895wWRVT8}?+NbTm%D1Hfnz@D5&&GVKF(;o(!W87<KMRM!g$CI*OubLNX6llRZHwyI?ZB6"
    b"p*xb4j%paX3>wsZ%cW$!~zvQBOVuvB|dJ)W3s!e*_lP-m_+G<K$nSI%o_>N&iRGlSO0G%bNb2toH+3mfPNi~4G}zKiV6l3R#x@OjmeG8G17&CLN&)j-%"
    b"Z>oi5kXUipYhu^Rxr{26y2yvm>t9Oi{v067ctINF$52}yx*eQvh5N$E{8-hwT?_EO2jEJYv@j7hOt}M&v(=`3a?!31})n#|x5XwK9!0Gxj=!ByLy2pb~"
    b"TZPR|=&WM@M-hUkhkLb^vu7HrXSDm=j|+_W`E1*(s9-{xsI*copw*%Ts&P-#%K6^wW2P`A<%&g8&Wm`M33bj6&FgezsCvKj{@ru9JBM3QlpEM-kz|w42"
    b"oUCEn?jp*NQfPmTPfPuw3I83gpm1Y-f6TEIwoIOr0B$q?q|>O;bt93G+e~d^+p^;6G7Xp7&Ks*M9<uZ(%0)PQd9L9?^HS{HJmxSx*h&144gMsE#%uwbZ"
    b"}GT-kgtzHX{uz?e@Vsb42<ZIMIxv+{rH_wXSxDHi}!@f;Lp(mBIQ>UcS!>ZJD~jY@vz<P88o1hoq=5>3Mz5%halD@5k1)%xYx6UnmNg-guk3zd>15*b1"
    b"a<`i(shMAmlV=U%6Hk*jc8@Gu|)wP(vgG_K}BXV_@+8j}4su!(ko?53VU<F~3gf)7Jx215pwsYC;~4@0I-ay9xj|9J<L2A>#>%X5#>EDWNmIYY8lP)#k"
    b"DZSnK>ZFGLCe5Az!&db%Ccs~F0_tU#1;hU)f=4Hqnk^yQ7w(w2+>VW{=yy*Q0wc=f!1n98;IY*{}+i?1CwkokyzZ@BckpPe6kSZ1bkYpIOD2r^*sN8-@"
    b"GEE(VnQoT|x@6tVuHCHUnsHce+X7zrEWacfPylLc=KGTm;pUF&O_S&`YOMCllHtCDlN6~t@jZgZaB+vF{V`??>H(yeJ2B$X*7~!sp==U^h;i$!eTLXSe"
    b"mOES3OeMiG^g*~l_N0d272Bi!XEKWGrp?cA6)W`W#{Jy|0Kz9bt2oF;>#Z0j!TkhDyV5XW@lJy^G64!DeAZ9RY5^+@#e!XO9rJXIV$yXqEyp=|IlO_Q5"
    b"?Dh<&NrO{Xvsy`Sj%*F%0plFHHu?bXM~2d~TmIe|a+KXTzQU{$%~($;c=wKt_*I^J)Ln@5HpxNLsP{qzAq{88jc|29Guyo31(gmnYM3Kw8T^UebJ+8sm"
    b";yN(6{?MG^CtD1#=>A;I`CirdSVC__Ss`#2VCMsw%OlVL^!q1SlfPkH&Z0VIpIRy_C*s;=e_PX;rg&skz#Bh1tCK~qcAW(->851x!>yG9Rr6jEz*{_te"
    b"9Jb_&4eM)3$+b>T>hEbS1^7CZ@I~Y%ft^~-A)#tl<bZNTCscZ@gg5rpXI~beCkyGe^Xe7p$(R1oUfN5l<hukBvsv}yTUjmHQG}Iammgs*PP;I)SHd=Xc"
    b"ys2I8zYG|h7#jFp++^nm0QY$j96x~HE-&BV8gs2{$!o>*XKWp(z%<Ip@{O?=wc~VO3QPmeC^tE)zZnV@Mu7qPRk6bu^fZyWww$CLHQq6=JumiqXD@b*{"
    b"$%$plC5389GC`~813E|ras|^14HX{oa`&E1Il!f-OGUih(l!Xu6%hK@;U{E$cC0jVVVlWre6+>9DQz?Xrm$CamqifvQ#=s?ehJ>xIHchh6Y#@I^&&}=A"
    b"wT%FbYb}{Twt(4$3bFM%D6AG`;hxkMN0a3GvkWwoct=P<tkSZ8@b%+sdfUu<=kju9c?1RCVLy+vfi1^`%{)Au!%~HKl<6uv;2i5aP#Wk!YLZA9hRYD3H"
    b"=3)kn42u4%pW76pj7FfOA;rT;$cme$ds8lK*u`eE&hh+lRKqT(GC?hexmlpl5r9aG3|UQP!$e)@ym(x_z_oXb0GwU8e3CPdo1WnBskvgqj#b_>C!So2_"
    b"PQF?q`Y^S%NK|%K6p%z7}(#vj<okLUfl^@d3LzOWjjkp)Jr2QFG|6sR>H-|B;&$N2}gWW=|cg?l`$q)Lxlw~!_%d%>hBvHH{6Kz&@dx!ieo{@y3mgH%-"
    b"mc!|Db_=RIv}1}+YAQAJVYjfE=`{MZTTA6~b6vlkf}r`_KqzbXA9f3!wF!Dd%?OlW{IFY4I2bwl%phUke%LMO!Dwr^OWkRI^eyAA!=H=}Nto&NWw&Ub<"
    b"6*SJL*4m9s!I-O*Ir^l+zEXl=eCH44XSXPAF*vN1-0EKN^&!el^^C#GzfBT3-vTqg|uMqgruQ!TRM`%Yt<N(>L1(|7~Hvqn9t%-$CulJ##zJZ5793;_d"
    b"nbg?J2tY^}w;s{g>RL5YR}W47OAW_``15RI<V)yL=NW!{-mXr2)t1)Iy1?hc{_>F3MYr%ESIBai#i0fg$N5$LTgCB8<Lf@p53$0-K}6pfavgeK|0+|HK"
    b"gve$Tw}h{12^G&&y9#IyH%>juAtZNF}Nw~2~I|AXIxLR~2#p+)J@FTVv}bj(l?)TZgb{1&oBs24v%dl%=hT2|gUCDV5d;PL+QTMz?667$Bk+iUPIy#@7"
    b"hB+;*4(VSjVcIhptC>8rIHpxyiIal|HeCd4jta{VH`%7;jnMp0gZMRgDjR|%O?bvd;!k={G{*&CI`q|X%Tyo1)GT9Hgg+zgD%W8fYm}AAkHPoBt77fV8"
    b"+RMo9hgfyl3Qfgxa&=A_>338hwrl^O5>kqFEkZmJ(d1i8h$b;KZ3~^Jb`?Pd+HgpOy0|v%)>CB+lsNq3D0@{C_D1V&&;et*7Cb%8@wm(ifXJMp^!ssox"
    b"}sI&g=<rr9b7aGO(UzNAPb-}^Xp<0nu#gJ?utns48Yl-JY`SQ3G$?wQM@GH&YwpI2)vIDlef4u21?lgE!NS3QX(xHkA+8xaaHel0qMKtE9U~^hyqr7{q"
    b"zq&-)TN`U-U$>t7nq`))rn4+KU%4e2bww1_8gtk52;2;hpVxDGK@<8b;T?xjkVdI{;f;E|^Aohm5?HH>o%~vPX{pYA<{AYAj8NG`-d?-q!{N!D0KM+V`"
    b"V->jWA!LjLOBhZ!>74n-7p{4RDCYsU;q49?ATWOPV2dHVt+MLxaU$Y5ztm#bxnib!!FQ1$;2$Tl2NPWe<9(C4no1bz8MO(jU`-rNR35A7Lq+ZRj~jE)@"
    b"(sjnBS388&CFSa`vmn$6VdK<(bW}QO=h_^IgWqZ$hdX>-Y@)S*TvuSv@58h*1QLayxiRMwur6mjVJBknodB>?NzVL-kfzgDE#_gTlpKD;!SkbE2m^(#;"
    b"#C!&!W{5wO`NZ5Yg~gJRvnmnv9#$=d1F!N8uf{$-Zw=8WkFloOq){%62>WchQZ%@*EM;D?W$>k_A2*L@LUGJj%B4~aaP>$UjR4b?u_vLrXtCifE*k`=a"
    b"eLFC?M&yItK<SGllHUQhZf=(lbBrM%9n3|9%-8)BSRjjtqY~GTS@wvhUKK^_ztQ?K@?<qXiiN6@2@>JN*<HWBIZ?*?{CEc|B2e4H)3UDD1B=`=5f-!t9"
    b"Xx08YN8cMuhByGFJ9ob42Inb4;}nyya#Vl@#Kd^s7uE1_!M9fPiQk$?hrh`E@#@mFlOQW?VHn8H|iTUxxN%l^00#jCwx~HO{sRe&R@`{X;|NGU%r@-Ej"
    b"x;EAOLEm65k~qYDCD$lKFL`&;#Ddlknlsh-+9cNkx0UeyIu9no_&sJ>lWmb!$gpv^#9e4HKXA~aJe>?>XVVn>CEW-`aXQRgc+{9~O_npp1L(;NViB$sR"
    b"&ngpEY4N+_W5wktV6lJ1magX(J+RjzL2c^8<EL5Q-Dj;EfPC3G5{a!3|c}lkh6|nPgpEjWhEAB&G@2z$ko}YE6Nb?vRZE}dEO?i9&tEoM5-e0D@v;Q)Q"
    b"@)2EWCbETBHV6rVp{0Ev1a3VD9878QP~Rf;hQij=i}NW`|5T~dmjZA597;;ar#3LQ6_ZewCAlHU_wQ)3!FINc4}Bjuf=jovcYOZm@75%V^q{7j-YRv8Q"
    b")n7tS$rNrerJvlNWTAYc4Q~>xYIwYQ>W)3Dib%~M03Z$K2lVmfIF=lej=!KL%oZ^^`nw>akB=dzW>1BIz2DizNs+$%8=*JJ_w&IQin|&=ly}fK~ESh#q"
    b"@!Te<3&&#c3=Vv(Ih(fxwZ7m?=6Lz`p$hffFOF%~9g3F6jRva9xw%(P0=kcl_3=qlAndk0`r8WwAGF%WkLE;a1Tgc=7|mb)=qKzz{UM=<5#%4*grrOh-"
    b"F|JpX{;I+(e<@o0Kb+N^&-aJ`;VshAg@@DBtBt&WQ7J2BW?e?o8_k9p4<Y%g5u^$Wqtti%Ae8JUv#2qCmcRr1BP#FwcC>KB6Ja?d4X*5%%bdEKlnZ78Y"
    b"Hjp^sre*rkE@V2RRo<S*;wgZ6cq`A_?TbBx2{@`!$7saHfXHW_mgvjio8oE=ImJx=|U;K@0m0GX(vg|E*U;M2jI6C(|wd>7tJN|}77$rfWf{)<;9{?Ph"
    b"h;(eY>s7Re@DBh-zg?&}_XW{VC;tJ!>4n(qlZ4v6{S>NWi0GIZ!V#Ggs6PO>L8bbdvHH11;q?XJAZ4T;`%C2~|G?i6dWLe-qvgr^1Amivo9<|l)kEE`{"
    b"ei#1eMH_Wg!8rS*bn|TrZz_lx%*P1{QstQsrJuLqxCsL$~$|)c_J7SbzL1A${!#d8E1Nrv=DP|fdTmunkcpB6w^Ay<zJAF%KNlu6lHO__aBsQ!kC@uB3"
    b"Rm4{!f%n95`ylqOXaZyt}_HN{1p3^@1Z>fUoBl@5Bb3c|swdvZt88=fY`7(bxS&e6H~aN;g%7dfjwd*Nfs8r6WN@YI#PPQ*<N<m<|NKnn0yq9*fZU2d1"
    b"M%E$v$GCEBB+`r3OjAIQn}dm(db>n}<N^LpHtKYPnzoR=yTC>^y>+<m^P^(|F(l#aN7PRG8c1di=bm~Jho08tjH#f{|`rb8Z&e1h*BD0TY}lx}Af5%;y"
    b"xaLexL@GXImD}IjOX#mBs^w-{R?KyXE1=PG&|0z^&ctUvYemdxU*#1EBAT!e7(<d)>ZIqvWH%c{LbTjcmG+y0*AbFq^oFbb&Dh2bR^d1{^7>ZCFyN~Mq"
    b"DfD)GFF^;?tc#>l4HMl{oKZ+rvWj0FT8!TRs8jD;XowQ}ypRvi{RhdT-zIffemL;!B5Qq-Ji;t;YrYm}y5#!P)(65J-h}&(G)WD|>LPilzyTmS>;nBg1"
    b"%F`qsH*Zu-U4dT()Gdnd}8#rN9o8X2CE{_;@dHmFw?s>fI)_q(1r4F_|S{-i(Bu?fMm_wceHfrD{ecQ&Uq<}q1$`1_Y`#dcfkR;Xpi+}QT3vAJ#xCJ)q"
    b"4vWl-KD{xmI&v1#yLdJq^n1dZG30_GXeEyPmc`-XJ*6<E{d1qI(57lqXT=G<iaO%?q)%FOnx-*FZPmcIJTvahVF<g`E0|GWJ7r>ru$-S(-*ry}W#9t0M"
    b"k2ZVu&*rmY(;a7IDSWz2b+41M{!_C*Z}^-SZ7<xQ1NZ2>KiqzMS_hT`D$^FAGf*L#b3xKB2f#)sGVX|>l6n71ieS#h5i?zA5;4*_AM0B`>mI-6cR*T6g"
    b"yCqu5Wi^8I^SbxDh@=gf0-`4_fV|~HAt$nnSE%X&fjk15iJOZNBqg@Il^85qksluqL4%ryqNq(U`0JutZ;J8dW<oK>bGj5X;NWS~NUO06ZhIS}#5%oOl"
    b"jhNy1f$}mQ4$?w5{G-dv_(FM*hUv)>EKPP?{wZe%E|=qR*INOX_Qm^TQN%H7fgI5ld4AzOI35V=U-}&N+`n)i*_vLI7U;hg(kg~1p>f~PsETQq5YlqAP"
    b"gb(l5xRCAGWAb2`y>;!o^BwtBKuae&m;KOq6%F_mOgOb)biLoE}VbzvtPJR_B)lLvDWk!|F$`yDxYnXq6U3Bzw^R<h>=rSl%s`7cCpKg_sM-skEigkNo"
    b"qL)cL6`vFk`Tynw?6lKkz=T4EkmG0fZ1*ynR8Uu_6f|1KiNkrc~qR20O?O1rA<jN*C4AZh@{uJaj%aX;3Y$Q9!^yjt9`Um+m2=qdhh)Ihdy^N!rCOjtG"
    b"`L#OPJuRyD6(UAqDxFNZ3@TwCp4UM3H+N4b?qTE0nzywz(CBDOtU>X_$3p}{EwbUa2t;bta*!^njj^g==d%Ww-e$>MstgpRC$WVg!>(Hm(|$9+KeP8&M"
    b"wvyK9L@nAk_j$ow~>n_WRxTB?XDc`yH14VZk6x$Gl#{br6{j5nXEycEF8_H=-xAOyJMmb*7+fHlmmjEDC%yq4OQ{{3m_R~H?OW#l$rOe!A#j9?i7Vn&S"
    b"Cwp>5oH~Wp(SQIf$3Y|f_#^J_AE)|K>}az4iPU@GWoYiolh}by2)rfCWqg{nLbeumb7(bMyYPpslG1zjZEs(>*J8_%N8fe2lsu5aJiA|4PKMUo5HV}{)"
    b"kp!dq8N)d$GH0y*y476SX+g@y5pRSHt4lK8&-B%_i!A=7_wCt=cMkMG~lg21FA_^#6YvB6k^xg{eZ;mwuKiXOX}CtS|B-`hP0l;Mk^c>2}I6`qD6-qn-"
    b"S)3MR|p#x5~3?vNpxGT{AUfI)-EG#A39ZvR#9Tqb0)g>-e9y<Po`rVjbtHMB-?I2(<&QYr!PBz-RImc{86p)jRD(#9;Gm(K&WH*Mf>IA%WT-GnW8(+|b"
    b"lhJi4xYgtm$@Z$SQisF=`iJ<fj6fYp>n+CE?ab@L{9|4$TamARIu86^rI@wTn~usk(YO81ig{uv*gidyfEL5Vqf4VU8<AOHFLK>|26zkPg3kWd^jT&}h"
    b"wIviqk&p#Z&TG_E^ko>bgzCc%0e~(WwPW}T3*i?_x65uH<srwfQpo&jy@O-{&uRm}ATDgN0mB)YIzc>KqKbN33%ZA9~&srP`isz&J(;v0nn*%`ke+26%"
    b"mnXZIBW}-G`;}iuAlkt>3LuvsEmBrcdc;%Pf1m(p{iGf)9_k?Z7X;u<BIkLD&6IM?KTrU=%g`>a29-J@xpeuK6zrGaZr2it=$jRSrN-{KjOC7Q)-MXMD"
    b"dG+%7I!eJGHz0c;Ix;gctZl^*bmJIO>*KlkE0X#69m|>6w=L@Zf=<TivgT|fN5MZ>@mDQ7yz;>6<+RLE|N$2ivf`Kl0p5lZ^`GiUksoFNB8WW76j@1D3"
    b"10!N?s5|p*t!?677NjFs%UzL+-IXyLsFM%?yTw@}qZ@vW+`0>Jr5s-+7(pX<rb4GBW=E)%DXZ?!OoS_NGwfafg-LGU{Rg9M1x?q+gA|6cqLpNuj~T9@>"
    b"lIBd_@b0dOPAO;G052;6=CfdF)JX1T6eu14SvtkVzxy4ZF!yzZc0LhSiwgc7`ubi0YcQy=qJsg}yrtZnbEB(yfQ_(1@AJ{6{yGhbQd{zU*}5b5=uTF5="
    b"8Cu<+6D)H!Yu;DAt!EXf)A%u1;yQ4}=e+bp06^}6KJL&>HF75|u(qVl@<e1b20F?DfJ#tJ6T<8Y?K<9==<2hzN<{vV(Dle96+A)l#pWpm{&uZC62nj=="
    b">c9E_4j@F6u8`wSHJXU$n;6UB5+UoGLR<D`CF$Y~N#~0C!sc4v>_07qlI9)mAo^zgrvJgu(ddjVh>e>+>Hn@YtkGMHf*0|d{+DnAVTN)y1gWpcO4iGVN"
    b"AU7$l0ry)Dr@{FkvZ@}mop3j;2!`0HMp|dt!OBeE&NfX(^U;(^?ZeP=|T6?30@pB@}TV+%YqW<ANhYoYp5UzB~G@|Px`;((5p_wRoUG0g2FfdPp@=B%#"
    b"iDxq59}MqH$xTdIeP}I*$U7YwAy(UQKr;kTuCa`F|*l@Y3!Tq`HLt7XToc1c=^ZV(BTF8J<>^$VU$R{l)P#&b|OZrwE8{qIW68c0I#<6rg15*DTTfJ^x"
    b"Y4qrf*Au{$y9nEMX^&`}_qVeE@GA^ZaY=vuth?<GVDcpUEgi-VrJId&Mi`Sk|^&{aZY-E#{uHL~Mo?mG?=bH0O6jraorpu~gj81a*jmit8jhUS&S-WS9"
    b"I+8+qOpnA*NA=wqP1Nz!tSc2in*JeW08Gk|mV`*`HdNi#=qw+!kGpTWH_sehr`X3O$M2>HzcDG`ip%iX5O#E~0iyL1xBKhYSz*5bf2Wv-cH2+`#D&VS_"
    b"!%I5|9NL}_)zJD#r=lFVeza;)bvi187ieE$N*n`##zF71@u2bfN2_+s(G(sHiP>I4Vz#<KMS?F8#SWXy+7|<u;+Pex{dzQ>5AVh>0QiFxQb$wur7h;Z7"
    b"{JtAW>A;pMP9B{^MqSE3fs{yKA?-{imx<@%K0Y1Nvz(>$7QcbmZg<$vQZ9pG{SZSKrY}0dGP=1>&&ub$8jw?p%=c`H-oA9PouaY9)Rwdk@Z%6WL%oLjF"
    b"LzYr+XAAt^Pp(0DT*^d>F%ex~?Mtc7U?P#2^r4ugHV|ETcb<=bKW9OKx-xA>eev90ZwAQs;{S(7C6fpH>*!0@RE@7{G!&ROa(dDM!Cu_KRn2WUUD4%uH"
    b"U<+|E7ycAkv5bM!&i@6NrM7oCbAW}G~L{kwBt%`b6vSC0&0tN$o<U}K(AHGCTIF>xeWt@}wfc`f04J4ftE3W`2A1oY3JaLB~#Pw(D3IjW|wr)_jqzurB"
    b"a8l*WToM>k$zgqX$K5lGML#UH=`1RKPD)wRoOaSJ!ezoomI-(KloC&yM?N{sm>_27Uuoz06(*G)TNYvizb=W}S_P2G97XVisS{;nh|F-VwbEWFy^s@un"
    b"iT!Wu9*|{TO}V-50V#d{t@x)c$h7P0krn<oi&R~qT-Z3pkvV){1+xV!-ak*g32S(e0Ikrmoxg7<EO-@KC#oU(a*4#w36}d+WF@}aFbMxRaU7TmiqAdF%"
    b"}xD8ay+dfQ@kX3k+a9gF`tD_al6noKfj&cA{J@fFQIlcz!wp1ap?#y_pKKeG=p^WFszeG?$4631biH*JZ^yoM}X$$Rr{VoZ<<Y-B0-mBZ7GVC%{YwU?L"
    b">xtMTPc_hA)b3#@?5{v%BV<%@xBR|Ks2#W*Bo(+;ghIZc8of^F-~v<(-jmDN9|%9XsMIvkJXi35E3;qq}A%kgdt~&bY&)x+^J<9L{=5oF+=0;OFg@OeT"
    b"E3N!-IqtXiUjy-APB`L1D<)i@8#+r>RQ@unx*W!=L&W%O0eJI$u1%osNBQ?<2-6g91};~qQ_XU%fqMYm@CEWY`5d$qCz2+4S`S@FM?;yJ?2inKMnORjD"
    b"M<r}6>(l3CE;nv_2e-?SmzVwMtbk9`2BhduH@sIOvp2adt_F=RWf8?yQXnEi=J!fmr`93rxX_#lq#cXhOwAPb<d;ss~Te<Tdf{i8z+HlqYx4&$5>~GpL"
    b"arm!w#ZN6fRk1M}5-A}uZ?fk}=72PJIET~3%6Ov+<zrzQ`r{@(z?CJQ*p4UX^V9KzlgAmmC&}TiewdhYG|^Owkrzuy(+~_Id%Tqc^41L&Aq@bIW=+gTw"
    b"x;uHlu$?^I5}(Dz3Bwl!bcKpaaMc^+n$A1HS>D+pWZAg{;W1Pj1^7-;oCy$2sbHP;%#<t4huP!*kp5~%xJU_r-bt4<Ajr{ci-`p#p1KZ$IV71-T0wp*6"
    b"3sCx1ZOC<gwg*;!TG1zU<^e4iz{YmS_EXi~m@P$VB^fcc}rXWu^SwHa5CalrMkw>p286(m-2eZ+{ba7CnsJ)K&X#ItIw|dI+C`*4a$55_nJDlgvf^YK<"
    b"@tMBN>ieio&(qujk|)5yfzLqW3V@vKCpG--|6SsF$tIZsi7ZNyEwqWKRtEu9lqP;}aSe;}iL<(z*_9G-x8;-Git&+HSm5I%5b68nKBi^61w`y1~%^2m1"
    b"Q9q5TBva9m2l`LB>#)!kyuZhR0tT%ZeFYJ~;{&excYIol?KU{P3Z13APt$Y4ClR^%aW49ruma2NQLZJs$+g+cJxARMH7^r1;t@G4RS^ib1&DDPz!13az"
    b"{JV2q<L|G}pY74ju*&2wP4~gd&YdQM#nwePu_I%??|myXyF>_SvacQ%hWVJ-{rY$Nu_T<kfaXjm;bnd*_0RwL_bZ^m$Bt9MFWd~WK&JQnT@sJx+M#NH{"
    b"=<ixnFZAUz|G8D6q~E>bWOBI{T1|BLG`l_<`$QCYy>%iaj!Irk7Y?x7L^T-R&=5<KIPHTaJhjh|9*2ck>P0P5oSSD0;?*ih{4T!t?Ylm;r9nMux(;RdJ"
    b"Ha)$6c`&+0<COfASWwt9Z=yIONtMPnOC~mC_{y*x(+Kd?lH&z&)Gdf^^o$y`RA|zL|4dCL!StW;Jc)ow-NHb8m=d89m`tUyTYc7}+!&Gl@=eMj}V4I3<"
    b"T@jS@C@*r?oqP#e2Q%Wd(!;a_!r7(0GTZr;Qla7z{j&-UPPgb=i<IX20SqUgAW$O}7@Nfp+HrWoR5FEze6uh3aETlw4GZVrXNks5w>6^{hxYyr5|YAiv"
    b")sm8SB)*h&CU=gZd1oL+9W5y+yM>;~Fvi&!?Pc;zJ`FwK#D|$gR$5fof)4TYR_UL@7B_4P8t0MDS2aj(q_LDgYw{t8#^ph<0x#KDbI`P5Sjm|08qiW3C"
    b"(x1U$2*lax-1^ycOBSvY>$!jIpgx$RRi7Gr*1wwS`}_K<@<HV#gQ3=}Ki=m1#U+$O_|8;iiek9O?anc{Jz}1WTvxZC;R)E590tC*2;W0IYR~>Jq!$aj("
    b"R+?pqy++{HLJQ;m(j;ZTm^ALJ{WxN()!J^3$OawpTRlgQw!Pe()vJ@MdH<tThb%Hi4vQATbWpA$~k;I55C1%YcTPGQ~E5lW#<u0aTP24e9j5XSo&MHWY"
    b"`W{#`DFYqoX23bEs)%F>iCly9znn2V<0at#)iM%&<~pc|k+%gCSN{_p53UY(}YZ&4%>|ru(*rCJQf%Jn71T!;?Pv%Qyi*_|yYRxEY=y#Runy^v)BSx3)"
    b"g)U&s)Rv7GyTEM?acK7*<0xqk2Q!#ay60~a97k*6e?=OvjpjN}_kjJXfSrUA*hWPb!QEx#vNAqUKe4P|dt+QnfpD2hOYz}2InpOKWDd+f@+dQJ$f#Z~n"
    b"FAcYt_RBauNoT%iiCI-*(nEFATgmx%>9u$Q246cvE+1;(XWM^l=k)`&%j1hPYGMk!wEO~#q3OVB{))Qly&k1ZR^^j+ol5_ZEoF^wmoTb^t4DAnCERVH%"
    b"3@$Zbl?s(*3hRaLLbPQ6bs0YPl;p(PO5!$}g^<?gDngFch;%YS_EpW9BiDSc;?bRO>o^-t7tfvN^SO%5X&}HxGkTP`4`<NbR*7$}57Yw<=Q<IaO0J>$d"
    b"gh|G7kc~(D9PX~nasHi5cg6*o-FqzZLyGGwetMNWUT%KX6}U@+|XsP2aOoo!*r8wVkf%bjy!*4*OlWM9*N3;`!th>4wCwHme06%PzN5w(f-qt{0%{Stj"
    b"UjRYI4-->8^f_MRi~QOdGp$h&BKp&+%Cm+_^1{x<*5B>IrDEll_pp#*)5^n}i0_oDAvHtxu(}8<se?eB(Q-c~BD0xsTGzb#GK!qs7JtLF7RtC(Q<Nn8@"
    b"I(L7d19ty2VK0xg>#g5+(u#rVQ$1m+nKC00j5tQ*`?n&z5hT)_hz#q<{9wZb4VPm~J`PKW7%Zpm{>Lsch<bn9kEWa|{o^2nP2&M|ZlzwB(9Y5RgjILLn"
    b"FOLokwqSCQ?B^~(9WIwr!9;xvtcJ6a)>mZwmCeDHv9Lm&@A#`qLHsaTO-u6Huag|Z#qBWK=VCzZHGff58Qju<k@z5421f^*5v7?27o{kqntBH~5;V9WH"
    b"Z^6+}Fo0f%kZmZ=oHFj<Mx3t?rUORH_u}&e8qt8#MbM@QHPU%X%xdYf42Y*;E}Rg9=({*d+KmTv-wGB!!qGiCyL`Gyp{3tx<WdeuMLdgEc3V&q&QhSJo"
    b"#?i4S8v|T^Bk$EW`VT<`Bi`<;@;Y&^+RY$DU3a_APX4Pe6X^dRgf5BKkSsb@)Sf|Exfh+6d9<*dCjSf@XAA3bq_C+Ve$Nq;p%v(pMmD$2-BxZ*mGXO^t"
    b"8t}V^!i{EHZ|jvLqWQ6KL|aFsrV<F(8DbTX6T=#m-0l?)W_Xvrt}<0M#^hBBq`tMEJbCA;5Z1I@@^hb++(9csydenapib8UQHhwmGSCm6T#IpnA`WpQn"
    b"Wa&K1eF>G4UWF+??SQyOq>weXr8ka@_eDlNVKNu}s#;`l=K>|l0H4ngZwbfb-MN!Z=f+6;>Jx8$79Gj==|Y-Xpxq^mq%91#NNSv0OeSN<c?(Y8HBbbWH"
    b"!JD4uWoF7pRT$yb;*6?IYz7N)^=*G){_vYKj`nZ^7$2TvERBGIdGh+*uQY0T^8m3o@J!;MidV)6tbaZu?cuA^=OSWfy2Z3*}i4^ex(aXxQ-6M5Ww%C(V"
    b"kv+0US0~f)O58_|R_3=Z+xCa9D`O|*bxQ(ty+5%2sEuL^=wNU*FiC@1Bko>F;*51LtZZ07YNmE|&JQ|@dllnH=kV{GcYdIm436U5K4WW-3mf0_<ag2`1"
    b"B+wR-kJ>bugb&XVX)%<V-Yk=NFk0^zuo5ok>LIZj7<0&4~EdpDvA4t>A_>*>HWfa;8{^vE^l_*$Is-s6bUu#XZK+rr}SO3&inDRo&v{==i}sl$f60e%d"
    b"^ty<0wM#R_<4@N4hpF{^#R}Cge7W>~{{u+cfj)n0iVFl^q5N&xZ%?7@1XeGg=<%(^r~o1R)6@FIdz~4@u<XpX2cT_^G~e(zva1_V%`%RCkWPyaO#iAK&"
    b"<LY2vV0?B&yLqd&7?Lk}G{K0O|uj!aeDPWzOh*|`ZcZMr_5%vG+5g@^b(x1Hj)vA3ps0wps#kq@bm##10;9dW&i78XRk>}S$}szgU3U8y^|aSpm!MjM%"
    b"|Clmg9q7k!3)Q_yxIt=xj9A%0_3Tal1Z$;zX=uadO4O@;Jcd0o)iyQtm%E6V2U8-m?(~L7%V&da;zJ?^w6HAsP!$b2H>;3XYfR8Fo&hpIJfDGkaEqb8t"
    b"Q%Qau&9BSb;q(mqC_f)ZPCjq1jO37opkJ0^1Z|wd>iswwjAoYpJTDM|bTF9Kwb@@Fjm6LwS^@jsGJd!rMbE=dfi9;>cms=4@4`Z3)9NW#Q(a72lGgjGU"
    b"|`hm!)$hFw!XSj6A6F_S=sFOcInR|Vd)^-4e*A^{fpA}8tPdYRh<)xX{CS79F)?bI;$X&NN&c4Kh8M}2u1}wCU0^*7f;V}>8^8HU1dwL_!+&`sd&o#0j"
    b"o9sdL_zgi!xCNX!du7@L&M7Tbt1e$k?65)Dg2b&MtK?o>TlxMM1Cx=#C}#zGQ7ORDS={O73is(CvOhVxt<;K7T`E^m6fNoWDHfh^WSp_Ik=qmILXREi0"
    b"K|U$5+b|2tdQdCo?0rI<zdxS#g(`9J@DA+f^2E&q{{ZES~oyLFFsdQNHNEvDx`e4cWr_9Tn!Uvr%}g_`}5ObIB;9#1(A-BW!tz-3Gd-Fjh+$E+(^yFt4"
    b"@gXya6cW}T1c;Uk6RbQ7SEY%U0F&@QK0)px8l?C3OZ$kGS{GcD%*jh`yOn_cNGI#KJaIOZ3+`SiV{gLF(S!Fza>zvlH)K!<JSt?S5G8NlceK6i{Ne)2W"
    b"gh63x0}Um*_(Y|n6;^u^{{t%S7(7EZrCZ|PjJL>e_8xiRq2DXh$en7RBhs19Ww60J#9alms_r2LsMd$MPiQbK^T5T39@zqp>@WeLCP<Af%)~1B*!bDG<"
    b"K7zkF_0pfJAg6rgw3YsHlqzH^M{Tsi-0N4JCc(&XuLe=g}RH{K!939yhdn`_rnlx00_qy=P;2-%_y#dm0Gv(-{D-^VGvbF*>dm08@sd#&RRd7!8L%t`<"
    b"gs<daT4HIHNEA!I_lE5bvMk>|J_)28ZVyX1>O<Q2#t*$NF6JtdDOVoZ9RF-PyDdvO0lzz;ceufN7G{jOt`kj4*o`WQXJsy+LEl-GfHf2SCQ)m^l2K)@6"
    b"HJW1hV@w-~!?K(Xg;A|_Ph(WqHvdfpiZtfAQ&wzW3*{aX~t#obUaLkk?8y{6rL{krTyLY^^r#R79zuC?5458+YVlEtnQFdFUIDKLm4kRC-0e$}?v0wd~"
    b"I8~@xL;<rb9^V$J+5p%hV@O&&c&t#<hSo_D?Ogh4Oi@fL0I!=bO4<7sZ=0Vo&^57Eyx}F~9bE_f7BlM;#iTsQ`uYIlKVM*tZnC`r2jj6*sEQ`H9PsaOv"
    b"ZV2bzoWtS8vb*Bd#zr$>G~D=?!xR>MJ>0QmSdz96zPpL0d9^a)_OXWSK->s|R;$?RuQ}YD2mCvr1Z(RpZ%JbYnc8swk%4$5@HWccEy@IqM$$n1flK>QV"
    b"trA<Q$A#zaq!i1LG!jb48ZN&g0_S^5V6sxM|zyEnW2WkfMVdKB9H=iwkM9EhB6x<?|f?t-#+9&!?h#mQ9{3X7TRj5!vZu|w)S{5*pHZw=HTu^HO~$;k+"
    b"_9z4_v9h+rG_RlYF-C(Mk`CS6IV=x4}tH4rzcUd+a91sUCiWWh4Au!lN+0qCVbkdPG+<@U~N|+Mz}HI_GT(Hy$>n2W}(kK?W-HOS0wBYAjwFF_=}hxTz"
    b"jyIN;K5;|E$E`CiL>T*WFl$BA<s?LKkmdqR^<nAq87l?i3uf7t$bSp+y9+CLDp)kLN_iyw?%?<JO*A8j8AWK(O_hQhbD3&RWNk-+i3YAfIpv{^fQp;Mk"
    b"z9*pil*~No^)`6p>8*!b#6!29i47v8?a7jgM?m`R#;=-$svSyW#>*GsbhU?<Fsu6?9vd*bFV3JL`t83221$PuJTb_$UJPXErbrlEa<{BbDTET3NQn=F~"
    b"N-mAylaIe3O}be%)}o`A7uW3OF>_}j0ex_d`Z<N>mOYP&wAC7L9v<vXkTpwI<3#N)hiQlNf-2xDBxYp%2Gxc**E9PA=naSuErmcFr|jf|iM5Y!CM`890"
    b"L>)ekcx{2vrLC~Ahy|@g`@;$dG%>t?26&Rw=9xmUfK)ZY3HcvQGPs;an#6EAFhYT8ixLWTp@@CnvZ^wX8n*^K9U0>ZmJJnMm-mlW-XU=xeaioCz4<{ZJ"
    b"ez>fL<lmY6`^4P)gkK4(vWkvs3e=bMWZZRoD1itQg$aj7RPsN^V~W%X5Bk@v(K4fap#kGp`f3$&=3$G-q?yM4ZeV@hS_kmq-(x#_()9IhzgRT5<CIPB1"
    b"bV9OOQ%>SmIFI{w8F^FaFqrO|&$Q!642tzbCe#b8dlirU^Bj<)CY);@<*8!FZX<uc}h(l9Qhy`nveI17zMgFI)x&jtIw!QkVG2@0dad)S$Bt->+zv0*X"
    b"0AqVvE2b!}b85f>&FVqybQYTo`FL@zknq9_BbP!pL!*y>qhbl-GMnRys8CVZ6F5Jcs(X;mrpn%|ZA<L&z!?jXI3<k^9;CnQ>$2s2V^R;7zNBrX~YK2=_"
    b"POm?eHpw5cy>piw&_jJSm)roBVdV5L!ZGlX6ygX%i|r1EL_ED)!{D;~If6>uA-GFGd0tJU>ig7<pg8CpH6w%U)H2l<P%EZ=@L63r(+GI8V2ZGvYrKu#B"
    b"0>UMZX2suV*_X7@G*pj;b~(uSz(3T!SJ`%D85ZKsw7<n1ui0qy@jPU+K2x8SWW#TrBheA{)QwpaHOd|n73Dhhb@Ek3LG-d@i4r6nsFNQZ$7u|Jd>BX4i"
    b"Rd-roc%110F+kd5c1DH^kAU`=JsdMR+69%9~q>XoHxW=DQzq6X)N($Fo8<P&OvFUTcabk6Q&L%qv~&q9WMY_;LBz94-J8rQl5gLh6~$(vx#s1K5Fnnob"
    b"xO+2lsRb#nJ4Fb~(+y+sl59It7PhYedf*Sh%nUB8sIWn8Z6cMhw)TOgJnwR6g6zer8jdMn#&hMexK)t}o&`8p}<$8tKL*Z3}pUBNeP{pU6Vz8$q-8F1d"
    b"KQhd+ZENS06J%8?*_MSZl`(z`DvG~?^o^bVn&5|@3MR0!r9cy7Tu-bROWIm360lG#?YZt>96G?MEwElCktS-pQU!97yrdd+5&nzuSXl7Rn(_lyCu8*HD"
    b"8}!ocscJ~sD@2Xn;?op6^%fc2{?EASDmtK@od0swz59!rS^M$4;}LClMddf1?YGw%C>Lp3&8LhrVUFHA&{0ui(q0GtqW<<GF8=Fr7T$fb>K?fvURyZJm"
    b"3!$pzFd`?37BZ1X|3m(NZFJC{%N8TrZ@_aO6P~BT42ywTcB=Tm<t5J4xG=Y(a3ElIAD07xFND;P(Tgm&E!qq+jHe0674p}(DI!<Ea{I!S7(#DtLsD#Wr"
    b"?}ZA8&vN^1@B9W41$!jquAVYR0(*SoGKN{&mt<lm0q4I2WNc+j2hkx>7|>yp34Q@=hH7%S{^+Sq?)$)&5)z?~(G<3)ssxPUHV-mPh*pk?wD^JOIn}Df1"
    b"q<1L`+{l;wpx2DWxvrpfrFE&zJ@=7BGQvpehM*S~K-U(33X!e?06y_b{m`9J@D;SPX1VBml|z&R&|K&nt1)J(D`bJPp^51$rx(fBdz)c+25&=4rg?Mgv"
    b"Db2NzY3Ng!X9}F#8)jxw@`#c;kvg8{`@d<_<F*b6N;Ta7~mb~#rxuC2f2FG^G+qH75V)MbIs>wm6Y0S(gTL;bD_KqR;5<9ElWpI5Gb}+l`$?3Vpd{+F5"
    b"*Tb0RY)$<8@`Q{^6YaSQOfW+Ll);^(La>VO)XP4}WaWffh@8w))E*|5qA$mkCLM$a?6@~1djf}<FKRIT>IjuNmv^e87I7VwR4nx^aobuUd_f)5bP$4m+"
    b"}KE`k6pDsSO=cpeS3G&8m6jhrfrV##mM_{gi&{qK1?6}&6wrKH)B0;PCj}tmT@Iiwb9N^Aq+9)%31H!Yh}e6%`f8=e=Azr)SV*<z8IX<(pt^Oj`djo87"
    b"V^)UZW#gk*C2Wg&zjQ%tgAHdWJM*nj5GP?-JZ9e@VP2%G9P9T%HGmfX3MsTMDE?jege)I3}!QAp+u{Al5oYRy3`31ev7uJ%hPn=KG|Olb&YDEx!4IpYS"
    b"85#!zb(4Et1eeoLS{Jt81jb#jYs1h<vsPT4T7Yh*SJYyqk(@Xme&gs9%-G~GuaBP*HRq<$b6(JtzhPb?;*3y)4Vp?J_>D(%(%GG<*PP=-o+!*;IuV8Qg"
    b"aWOJg9M4`KGX|RO{c7OjkH-%{>=BF^g^kgjT{J&b@8$6%5vPA>_JZi;5S;&o(S^KhvRiF&S$}Oi^(*)pb<Aa&=Q1+av4Hmz;zVj<=HMY`C2o(@7XY+n5"
    b"j(gf1mJ!231B9%5yAla<0Vl!u-Us5t&Y_m!`7afqz)O0LInVvDXylQlH(4n5n!11%LlY7%ONH3pSBE1HPr$!86DjAo!MBkN&xENgz25Cf>47jajItJp#"
    b"3G`#rg)OM(@&}p#fd}xb^;l4Am<qxk6E5+xS9hw%cADm@WJO`72*x7TFpj8?PT=rsrn)?sc3v~#n4DWn~j<Vl8ZlZgHB%<4xVe2$Czcz0Iarn`Bq#qwv"
    b"L>w<cVs&X|?-R4D+fKasZF3NF0lA!YG&7a0jO+UI<}PA0^Cb>Hp*!gL^oi-OXKsHk<)wF1yDymr&o7uX`s!8waJ<+#UxsIz1X7ZsDkp11lKjjHPHj;VQ"
    b"Lu+vC*q&F4{A4zjblghqylCI~7L0gw;7%N}vF(<2yy(?4_Z92<VIcSEKns?7i}&QT(X7lw9!n>)7;-r<6J9(x2s#pMMEuX>Js6-WF)CC(Wm%{BG=$kxU"
    b"<>UmE>KY_X+1A3@WeeUM)cr*@2&kej4S5qJk|FgM^(iu$ReLxs6X~pp*;Sl*yEL=G3#bBPXB9nAFG_bT&EL~5nlZmG<eYvS9MV0@$mLJv0fYpTwxVqGp"
    b"UhDP??&*OV2j&oEOA?W-<2_;t?<=C#z!~B8cbRq4{Ha}(?6Vup$Cq*N@OtPmR(+OL=Tk99xcc(;K#P|<o~1wc9jmytqyoSIMXJfoK+n&=uKqT7Tk5I<7"
    b"*+!>X-Otlvcs4044Lo&Fs!AjbXz#8J1S;eI#c*NLYeQ^b;^3{-GoFMd(L68Brce|c{C*eksoZlt2?-+Ffl;9h9tD8Y2SeUol?I{qZfjtZPGt|G55<8R7"
    b"u@iJB%MU4(3H=11vXEIvg1}*ZX8UZEUgnWn}+gRKt>y{hP-OPif1>MrTyy>)D87R*eWxDn(ox7}~lPCuZ+ijKHR6?w2va?_-IXZSJz-l3AHUW0XnEO+%"
    b"KN%xbuX^Yq0*u~5X7E#MB@kejdZRluftlE&yBU=(^hX(a3#`)c?t(tNPY^e<Kk_boqNuUke-V1(Ml8z%$*Phu_o$wV*eVjW^Jnya{m@z7$oUa+EE_yUR"
    b"p#qYi#!}LNmzL^Th<wf5?=iX&>%U*ylOWyDhsA&}YCJK4s=^rb5vX*Uht}VhEe&<_ra*_rk5i7yciu~nA3r@m=Sf|)@5euRxt<!`FZ4ngyA)`f3YQjeh"
    b"c7nC=g!6t!qU+{#p0jLKsRj=_ElOI%&RdrvE8xo`M2mE^8k0dafxb{#GOQXitsIGKY**f7X=ozzP;-t9%95fPN?Ro?9eGIiRZaZhsKEaPAUSgmXUFgSb"
    b"c=PU1?yH)A1K;`>jx`~tcZ0f{+O@zGK#~k=I-RuqEm98g09Qf=Nx}YUynFE_%<#r;*3Mo?KgOHZ)<VXf^DouWE14(^bs7&529>5?`y!?d#o^k?4-4o3o"
    b"bxRqEV=Mqw4Up@&p-T{k|zp)T^Y%c{{t5Ksqr|Xgt2(RiMSgaBMmriK(aCLVl;G3-?s?B0G8=;KxD6vB<&m8}fI_P%CLN`*I8&!?*NPq2aFC*9V9|!Oz"
    b"6e_%~NK4gD07b`JRNANGNu5&p%vbcX@kSFzZ>g@I(P(-<sHO4w?@A@=yz*Ho{QBr#ca1$}mT<Wl|l`Ykx5ePSV!Dbm=fJXu&5HEciXbfgcCV9~@p%IPY"
    b"0`<m23_rU%kaK#)gdE+8F8A*@SLOOST<egzZaX%--4FTj5OK_XK#eKelp|hl*!<`Xou-j+N^aqci8-cIPb@oEcOtM1%0EM%QWxB~W8=cM%g60vaO=p7y"
    b"D3wE$-N4Vx;j<7#lrV3S%P?z)og%?!bo&*O>>(uC(=|J1tLFeF3l94GL`Xy&J$*znukH&^CLG2hSF=-%2e;*-Qf>bjiu?NVbS*XXzSStBYVQ)=pcSnYC"
    b"f@>>ztj6;%|*+T1>}C*sEYm5e*JShG8jp?s`Z>^<U;WMacqs0CzmXtzPjSaR5`g{`Ujf}2P4kG|LUz(u!pmQarD)zkwHFjLG;x@d<y<^ZyZgt1gj+vI1"
    b"J)9wk`QOYn{CVXCPl~fB*X~U$0(m^>ZX5dL<$s{o{ZB-P-E3Ml9gxZK|K*YF1}dgRv8p7S3M!-_}wmk@hSKl%xN(rH<w3Iei2#q}bF%OMPaLtLlU4LFh"
    b"d`Q~S6LC-MSXmfn@YqeZug!9is)OA;!Zt-;2Os4=+I=ul@!tyPg!6>b&fck{vh$*RaK)J=8)L^Obwd)d!A7Gn+CRUu!wank^<I~FI==+?v7?Ydy3XV)G"
    b"48(K=RUwOF)XCe)5R?YgnnWW7X0YtZVpEmNm^5}lOz4a%l-foA_8ii~LGSvB0?28E$-3TUkaKRp+`X+idy67RFy*Q!y*Q8-QxRZJn5Q?9qjA~%)_F1EN"
    b">RpQBHO!XjG0Lj@c8|`2nCO<pC6pe%SF|h3@Hwkk1x2ld*dgfs=i$IAKy!xD>Bgem@~*V_Vtf)?^+{_`ggrR*eD9O*!J%pP>~q#o<J71drzJb8F%AEIB"
    b"%d_PB6Bp~COF1^?}pDAB!}76lQILQCo~7{+|*DwZR@!gDEh*C3l-w(K5O{(oV_Xrk0*nM+`?Ub*3Lpc=QC?_y^VAdKvF5XbLP|4M~qG53Af=fOFnCM-0"
    b"}o?2KTUenh1&W_F3C7E$TCLN2~kn4rThBalt)p|5}UM3aUONpWACo76|Bv&@oqx<FwkG9BZQI*1b7l%ASX%Z;O;#l-RyvXEl9rj|!0Yvh0y1lff6brMM"
    b"F$<31$)ZP@^~-AA4Fvhxs4rl9}R3Y|*;Pikg763-65FX-`TjXh_<EN^jv^WSIwz0tgegLXU2$^3sj<acqB3}ACx0*yQL5h((1V7%YEqIZqGi+Ay@<FlL"
    b"=w>X;bh_6S4T$0b**=pNxPlffd_M;vB?F4r&&b>Rk*E7p|1WJ*u=h!6Zqy<@xf#-wIHLZtDA4(4k7j~fz9N7Te;OJM2#=K+Cja}g_PlvHYe=D1Vx%vY5"
    b"I^gsfV_U=ne0nBl=AE<Sz~apxw~uiUTzX=(9b(EbQfs_PlZ@Rb@g7$G@M$}>?0DJ}m?A_IIKla8K5N!I4i+sP--k<2IW44wO^!5%;zL<{BLnB#mo=DfG"
    b"dJG{W5*QD<xaC)(+1*<wj(ZLMb^c+bFlK3=B;2Bp0hXa$a;+@2*)}+jPJY^tPc0iF?h_!=jzPrc?>jfkdI07>^`_ZsrAi_W2z>O<QKw3{F*TcDq%;J-K"
    b"mkt5d7<WBzlt9i^{1XNNqV*XU{d~@E-kbno5}C$z72rFL&RP$Zmb;?iSbNx;{dhu5sFT$Sx5C?uC+^CL2eJIO>~6e>8y40i~c>a9c|HKCbIC^zUJ?=Q-"
    b"TA)qHCltD#GqU;aAbC0jGma093-d{5AKk7)m5x-Du`<C(@1W=7^+3RgTMu$(<vO43STqT6{Q9tm+M7Ss?<H5ahk@FH&Rh_hz2JaLdl(k|I4J-MCSk%QF"
    b"Q7z>wVx%LiATISfTc6xbO^iMU~%)ODK*+;JFk?|R`;IdW4qu;bhXm|T@rwcQf0u&!|Gz6i9VCEBn0ekd*+0$~^=h3PkY5HJZydLdbq^v69@ifR|Yh5%m"
    b"pFP5jiv6y-=U2yKqAAjr!66LAfB-Wcr=-BkzsV9`SRaycAB_K<VA4^Nr4~p0-{?<Ed0V5!MRyi>Ba1>FrsQlYTB6O4y`ue~my+It!PwOK;O}stX&ab5t"
    b"m;`(_<2P{56zJ7pgfw5H|{0lc;Fl@i&0T6cvhYQi!x$%T6A7@kWe}kc@Ap?yVL~i-UX)?|IETJlEU5-YGKr}zMY@SFH=KF3WDe-CodFe)FyvPPl2~Bgi"
    b"pPAIzL!;XfW@$5AH}OvbaZ`jK61nWhs2x=FhPMN$T0*f)CGr7bj-(Hg}~GMBBnK%I6p|XfW+7r>u78Z6Jc=2;oVZ?Xk^<%8X&X*q5+JYL2ix{GD1b?P&"
    b"lum4wiwGQJ@Z?^cpyKYmQPU3P;7fmTGdY>$$Me=tn^cG>AVrzfuq&^DO%v}Xvey!~y`dS^-=G09RLo(YHuJG9PA_$LMTl&0<qL{SwMSG<`^OAFz~XYUN"
    b">N_-unbAFFCcj`!?rVBWK`FV%K6+uEev=J50fkZ}$6(OOwtQ+U{rPBv}S@hX%b7we_Q}}s_*Ol;ED#Nx%J3I}|;nTVEr{pSC6n+?KxlO+eWRMQN`Wfi!"
    b"76V0+r{>PT^C9LK0rX7NZ5E%;;4d$#2kG@aY$*t?LU43@e`ozI95u6kAFsKeLM$Kv;N*7B$u0Sk2Jc`xaeA0_6uOg9Ef{YPcVV6U8eQ`_h(QkMcQOck#"
    b"^7ee;2JbR9)gW>=C;lkS?7DoEh=;Nb)OTj|G&YD3jeHQa`GzxJst$(MN9eG;RC#>`AUoV*S@H3`SDfxYllP3Ie%<w@L572N8fh1+9h^-r@1~ukGeAluq"
    b"mlh`?<Y}4`tZro^boJ2n#UQlEf?HN2hLkY${0Rc^J-V<IWsKOS@OGesqZZ?%4dHsR?09KC|b6Odb=0;g{F-Wsqox+qC4I35&$E{-YC4ACJtII}e=m(5Y"
    b"-SqZ1P4@(B<tw77Exbvb%LXAg4NQi|NhB_|b8%)5DXe6V$~<G6(hjrcg&scip9B*GOVs~K$p@3)76T*P+L{(gL;*}v`n0rwM~^tH9w^a6Gl<i;;S2R@#"
    b"Qr}ceR1*QnF^iugSLHW~iaCYKzFn4z0_hGuzLV4+RSttH_8JVa3-S+u1=m#~qCV@s^$GcfUeiezs2iIaJlsM=2e0RSJz)uWPet-FwvwE-HRER6f1<C|S"
    b"{c5_;`?yKL$Z_$AU7OM-2bPCMO1*!5qOY5hgabBA_+0h*xLLQ~yWWfCG3nY13wRe@uyVeyAA4M%=HtRx(V1cpyQ{p6=nao@IcNy;G2&0pAIG9fYdqj5{"
    b"%1*{UFPH8*YzSewL4Ai_RRa)6h^yR5Y&yVe4d7rKWF5vG#t)tSjWf5Iftl4OXLbWv;T2AKiv;F1cG%>ul{~H{0V{b*eDTMCLbl>J@)7Crf0-Bq)<M;9M"
    b"rK~eg#4?w5Bo+V}nWvRTKnt)(dP3-+2cazsL}>pg{=rePWS{<Cc4mp0J9~Gc3WreZ0bbxl|rAlZ4)(OqWiS->yoOffaD7)!Lp{9W|`XQ3u`=?K4_2`>n"
    b"+pCfy#{S?4h#OKx1o#b>N|x~A^zE1(<t?b-OaOBavhi_7u9_XX!tX+#0yX*q8XL23l#+_%+i2W#2+ec&t5Rnr4cM<sa}&si494OIRUv0ek0p!edNd79j"
    b"dr}p@oZ8q~*?(LG?j0(7+zc<dT&$LD(4FNFLeMj*)uI;6nt5~zH#VT1$Gk(d3JhLg6t<14ANoyyMk3v1RP(uC>^R8|3+Rq68QL|Xb@MGvcYL>}6_8D5b"
    b"n1uuOxs{h|#{qj%b>DjrM}aLUEL?y6I}i$nc}4e{$8MDr2POafpMU>Qw?Y(hzI&nLZXD5ik!%riU4N*d@xKjsGk*|sF!=AdTel~FcmOZ{kPkS9V0ly*$"
    b"m4Un)yA~3B~S><iZ32HoUy;#MJYK9PSO27Po6o?6xXr$=3%>*X%d}ep5{=d)1Jn;a>v;5_+@e4%47Kz1C@Acd$k<85~v$#XOVyoF{kYD3?Ab_-739U@y"
    b"jgY9*2||{AAFR&1Zr48cYUf*D>6hXz8`$BJ$K{newpD%eOY%DtcvpN1C%G&oxSQhd0%nffT|%qb}1m6DWM{;qt*|v#-JAB#zYFEr9rGCnz-9gyF;mE1?"
    b"L%vG=J)9s@nMXqA)qadwJ%`%-5`vZI5X-s!*Y2Ys{dYZ{_q0@>I6d^2W);jWd<mtV|EOkH}PamhH-1pIbUKRFy!62X;j(5QDqtHX|C77iM`fXd>Ufj7c"
    b"1t6(qIvfCk8Vwhh=;(QW{6MIR-<wcNper?>6L~ZyePKdkGG=tJ3*NMT1enWABQmHAqxj>iff<A0;JVm2g%&yNeMhnFc*YwXHWdRi<bE`|n@4qRF-3FHj"
    b"+uN9mH20Apj=V2D`OR{;0$4MP^66w(=vBmT`QWf-!BiE`o9rZ7qHk)9%puB}uqtQsIi~Qh^4vA~XXpwNEHpDo7U6bSByxOneFCktYUzSeB~#e@;Iacy="
    b"TY3Fx$#9|#qi&@9zzr~W6i?u?^ujtFu{t!C6bG%O7Y<A8oc1nbssyQWFJsgquh%1dp5c5=fh@3B>~x)X55Lqkl!P+pt0hGu^qB@{PlFj4fWmjw<*KW4+"
    b"#lqOH;F|o1?tHrRNpyVQ_-MHkGF?nBe#AX4g2>?kAiEN2s%eZLx_P#JG4W@cRq^%ytp?7Qp~G6G5TDMnexx2ptGLw@{A(wEcd-o86Bj1iFysn53n#)do"
    b"I;Q-6GbaL@+O*rF*@ehz=+arb>}syJh><uv89SU}<R!SEIXv}+vKvq<-?nr)IV7O4e)<NQS<XNv6JEa-On@`mSY4S)|h<y@NO#^N!Gtgf-eT_tchl3>q"
    b"^pi7=4@n{{zXYuTzp&v0ay!J)T6Bd!Ek^vvC{`gdVJNv!n4q!kctp>Ax`Tc7a{$7%D7S8)`%53ea_Vk9#14&)iG<OWYwui}~HV>v0&aWVdx5as$<ZVvY"
    b"zFV^yhuQ=WYy=i}Fz-oKTBOxPElBs22^c!)n(?M{brjlNw%h>Y$j(}lrr0vO{n6k}cp#d7YC-~ebj{}#N-L{$IW=OB*JKc{<3>5?a1bl#=M7wu0$&4Rs"
    b"#~)R3uQS4KVg_u;{M%Y>w+8|DR5~DaRHX7<FTGXt<W{er#PGdqI!z#P&6Ol4sp<Z{pd{1Ggq49ZWzcT+<?CCKku9$V6N)t!F>+@Bv{?B;O-SqXj(a{IB"
    b"UFxP1Wc2DBTTP8(PFWmXp(?+rUF&Nw8$*dUWA679+F=x7)_<@emOD(_66@6@F3xlMC%~+L~kBq2?-Hu!9M-fa5qy%(8UF<a(bUsJE|L#!+}lS@o;%6iQ"
    b"`_3%rBNZz%>YzT#zdv%S2A#x|C$ig2`ovO0<sA=qqHFS8SS%8IBJB6)@{mo(<_P|_8j3Uvi?hp*sLHQ%W}_YhD?T+57eSel05%IOTj3Jhhvc~p%n<RFN"
    b"F^0-#=*h#W?D@6*U_)zGWX8Y_x+EceBy6SX(b~a<O`(RK`ZwuoLLU65~<a07f!4ShiW0R1gycaNjSfd(D$KAhK#}Qrg!f#!kRjHgUX1=PFP0(DGfaEN3"
    b"*U-vXpY=JwcKBFTC^F80n5_vOJ%81nCqaGp<RSqHmN|WUaM6BC`(nbO)~;L$$L|e%E!<_5IAEL$qTP};7J}Fw)tmf_-mecP2YShz0ose<fIimFt?sIY;"
    b"Vi%ZLSYjr$aZuDA1$vsb;{9TGe&G8HSqIT1sv<cg>P<Ia7_sR&7ph5WYxEvW(ujLWF{;xDy(naYWnm(7KSq(i+5}_A9-~F&sao6KKL9%D6XmmCuadO!<"
    b"jpnjlkbMorrGPxriCSC&dR-Bt#=*SzkjM5~T9$HY*Jsf&b)!lT#usj)6*m-bU_?!T8uz_sKd>6m~34ijy;2yD2fVAT;nFcoql@t-d|9eAW)6vgo;|2K2"
    b"hx&rd~?6Y>lEBw#iyjySSl70iN)BqwM6Cs06x*_0gYBkyYW53?_phDU*@(vxa1vQ&pjL&m-2^E4*THpR!b9@<IdDQNgFZe|%>dH5P|UYO<Jxz1YGt*a0"
    b"noTnNIXE3FiyI;YbL{TOCtFvCxeAZ($&xzglNvNHaS9kCSZ7n5uLH|Y05&l=)uywUMl_(B_=Cv+kP3>48ECV*Y59_1nUEr^32Syy_v#hh32BS^t@*RXw"
    b"bT;$hP#<wod0)H+0W}OZ->yf*$XFAtVrg{;ce7Y(3Sv&xLIl<R)hT0qlYwUf_@h9!cIlND7gR}94C=G6$+N~QZkVXib<Y_nmA*CH-l=Y~b#h8|z$YW9U"
    b"Q|$>9D6Y453H_kmFY#;2rpPl)VV#Budv?OBA`243W;0U0);Ous8+zYRaO#fy5X~TGL|`Fmx~MPRQoOY>&J|gP{`}M*^z}b)gK)lJ{)-RR&DGNR5{?fzx"
    b"sbdgVva29k{Eh1q7xKi~YwQ8?2_TJ<9nrs1MJd+1u4h)56k~?n3`OWo64uqmiW#jc8{9B6ue6_Iw!PQrD-^4ApDk#GW`XMfgh0dKR~}3_D!U$8D>Szaq"
    b"FP_9hqB1Q{9mdz>l;cJzL$KS6vPGrHKKQX(R~-jCxbIl<HI<7j`(?y<hV+^QM<bgU3RO$QebpETWAfCkBO5OmYui33COnLBSjY#(`s6;7+|bEQ1b3LL>"
    b"bJgmchdg^u8Cn}_T?JbiRWt=KMQG8{W2cB;Ex%P>~<kk}yd7pFl?Dyk!vS87`zi(|Lo^ht<uP<VPuIUQ>BmVjNm6;P~o8zu{Ah!$p@N?UC#s<15jqW^{"
    b"w-0MpYs*qVWp4vA2;a>=y(|Pu^Ja0kbttC93_&0^Txk<JTh`kWAJ5+sbfNG@I>&DMcs2vbDl)PmxY*&v$H``uqcugc5p4v?+RjkRwGpS01NHgWT_d&hJ"
    b"~HH05Un>P%fhrmZO4T*4=&2j+rr~mHE*Zn#cZlqB@&&VVg|l<1+>2Np3k(Sf~b-JpA{mT!=SsRVXmfR3aCB!*_Y?0!MwclhWE`z>Z>584t=LcSZUp_GG"
    b"&JJeSA|QU2JWWusuGz3nGb(p+yAr2h3Q{q&&YI@jmJ0;x7z{-O4ipcUW^=D2S8TXXW<XGeYAOaJ5Kl{cM22B+>EA{RLm*NsIYT$vv(dUSblX25Cl19~r"
    b"?A&4f*Pza}51k0O~eK5W)9f<p;mB7R9pN~ct_Jgf@^V|+9tG>jWgqCnGY#{Vl{_y1!bpq{ALNCL1C>Un-{nH~I<`<0rR!swQn>B|_`Qv4hk7DuXIH~cK"
    b"sUEGCjOrx@vLZq+(Yxxp)&kj&Ypnh)|Cz!iF4Pyg*qC95JY%s@lxMpYKWIFS^I?*N7gAN^JUI8J3I4sN3RU+Us0U<A~XU?$+(hVC(nt3OcV`Q&yy#)7!"
    b"hh!i5c}>Vj+Qm;#tUj}DXC7db*Jjek=>#ICf3E!;8I@Xsp<c0+Qzb~@mgp%hh{*|RDf5|iK#MNAAqR#11;YGe6};KVj++40O&PeKwJ{UobaynfkeMI%*"
    b"aDzVaZ-!ic~0SR7G0>D@#$(Wsc1e}L$)uO%_fdh$xvJ;GU8J!rSZIGgXc-;JE!D*53~lKZ)>Gpi5Ux5XD0s_1dZ9wXLI)}KMEHNG@id9Xn3XH!|ez(gh"
    b"`yN?~{TN=A4&HYmQrRfo2H(pMQpnlZ=Bbt^vhedyen^@jw6mE&LVzoq6;>*--#t%S>RuOPKif)DXKo|KWa1`A*9JW~SH)Ifa=Y$u7CK$4qe$tl^nBWPO"
    b"e&1t#r?j_PJ#lw&Mx#wT9}cla<<ghR4D*uI*#-HaF?%=$w3SuABlVKfbwfF3b0$k0Q~Sx9Fqp8O6D(cd(o(febk2xPhCxn^k?Y0L=Q8F|HE=tN81ScqC"
    b"IKzl}vPw>V$>mx{+%`<;06?A+vjuAfCtf_bP!FEiGBoPj!p(?$%L_B^Lw%waE(q|6SJm|s$nux|$i+l>w|9*nP=(J&<;e!Vz0x1R~R|~w_%4+BFV--@$"
    b"aJv1l^y2`mO}6LBLxd`Bzhaovftqu6-JTCL2sD<o$U=!9nI>fP;ynHitg=&tzK+)n6a5LCOFeOu%BTl7pD_3Qh(*sjBh%V57&b`p&}GQdktIa#0=#8Ca"
    b"SO5H42b~U&#*E4UJ~h1P-v9ivw!pVNezYy9(gAG05*G<2=x9ysidLT<<_8|33lr~a~N*~wvF&T>*Ub}J!E$%VX(0{gespEfz7#k{t;H=JH9zWi4(L=LS"
    b"{5JH#>j(7lSc}nIep)%YQZ@My3=WJ{fJ)2M7oBr*zlg36c^|M(fez2irD3cnz-2EOA_BLTpS7ZuKlKdhUlQ0G}tL*<Ku3P^??ibCsxw_l`?82gk^QI<G"
    b"}j<Q8FEGy{Axs`=+Qx^1MY?O93Ka@F|eYE$kiQ|MCD)h_TZYfKz<R>0dh8>PrU!i}!P6NidB6se$%4iDpKao#r(5x<!4$MmoO#;GSs=B2qU`Zrra7g10"
    b"gy@mLi<><QcYF|S02oqQ{_RdK%OwzV6kN3Nm!oVn-EGxu^7FCMft{Z_o9=^Vjc(78jyeEk~h_VjLykxj#sv3OuYP?Xigrl-qFBr~gXuH)XtQ=P<<BXER"
    b"M~%$u8djzQCU|!<ezUBP$fiQKT~9sp@P!fFvG@puc(ntt>DbH>7imKXUiNwbsBC^+Rr(_wRD&&tItDwW@JHk@<#}lfa~aM!8r&^g*!>ZS9g!#iLr&5)J"
    b"e_NuV_OfDol-Ul{lV`0yp3*xhxD&MYS(XXSC%E%!k*0|(2%YN*w223nori5^m51WWUR@yvqHg2^i`2<^g^6SoN1`0W>}+DR7c4bh@U=bx%>wdFpT>ul9"
    b"1~5vde5JW|TVnA;r-KK~y~4Iund3J(WODkDDS;>~iC1BHAyj;0r-(v(CpK5%^T5qZUrRx|dL#BA<jO8VvG_-4wOe9jM^cL<L1(8k=)vfNl;dyLoL!{Q0"
    b"g=z>~q>8hna`IU`Z*%u8KQz|(o*ZXm&zaE<qP^F^Sx`dBG0Q*kR9Yh%20b5cxW1v)&!AhFv$lVxRQB~89zpQ#x^sbD*xo>mUid0qkSwIV{W4QP3M#tU6"
    b"~x|WP`uFGf;uLEYMzVAXUI#@S`ik|<T_b-?oFUIUSQ#jD2;u<UPtY<Jvx3t7KNXzshUDrIa`ARs>4#ijo{3h@lJ@Vhr?cNW{ZUwN0BB9FCO;E?J$c#ZB"
    b"J1~#B;A<w=?EHVtGV=FlF#EalnV_^U&m&+g5x4=fL#31%U*?P0>wWBgqoA<YFk^&E*gW^7Ru{5z!Ld8ApP5Il2#sge+fI@=C2b8MRJL%nB06Blx^qm|V"
    b"}Tilc*~M0mqTAPu7<e>Xz<yCYDi>BG@niOk5nqdgS_qTr5cz#Pk9QG;w)&Cgw#@d))Z+__e>(T9n`KR1vBMj593Vm@Uv8_SJ+trkS6+Gxu1+$+R$er<u"
    b"?J%5)H!iT)`dp&(AMe&WnUVKI<~XuO6^9Au`3u0h75Bfs=`XaqY16w6oLge3+Tgc{z1UFc`0{PsJaXhvQ=B;6y?9fs!y>_Rh~H1zc(l%S}n!tI5?<s*g"
    b"VP?f|z3f~DY;t>F3C2uW?lXM++-y&Agz)xS7@$+3=Fa~yBdWza+{mIER&Bwb|}os!jp4ax1?b=do*xK0mktE0M&=6gN+XciuBxJee=&#vqI5*>|hHHP`"
    b"E<?IS+uQ>5K(vDo!ylFo?+z3ERKxT#(7s^nSmFJ4@eocZ{H<GjlQ{P7vRHce)Td5<QZ^{;1gM(|F{W^@6R>dGRkv}$<*%h2)yP>g;QTHjrbcM`Wu|czm"
    b"&>at7K%nEZQ!3wC)=W?&_dHASc(S1KFiX|zCWj+)aquofw{whiKwU}eQ`C_KMZo6R#lLwNkS9GWGRu^&t0GEYi;&h29FIkgpSdm^4*Sr|+Wac&au<++Y"
    b"X%9LS9J=TDOH_ONcPyJg`9N~EqH%kF<wX>+rJoRj2Uv)(gD-j#lx{BUd{*Sl7c`(lGQMf<>KKuD$XUi-&%?z;-KyUt$H4m$xt<Mr@{yiZKCE-#9h1?G9"
    b"KO?{`=?xJ3E%B;&Y8ssM38f&#4}-i8!pr75GjX?J87B+DqP?z)3i{^hR~jl40X{2~rU^%-+^K-LUa4;_ZV4ak$4mb@=;-{7`<4Uq|PQh95upx<Rn^HN!"
    b"R+`8D2d$`?qvez0D_pTXbO0lJtk6s?xPw}+J<U{E7?Xf%qq`<|?yd$heKL(^ypXKF@uGEbc@dPG)i=ZCMwP&xu;jL*HjgiRz1(qFqqV+y0-`c@ErU9!0"
    b"4&v4P4N^hP<x6oZPUv<~P{*iX?s{ou)1}M`-qB#N0FV~}!iezi?@a(DHvPIKg?oUDJKRzdI%R%Z8HIx!EIRZk7Xz_6(EaT(Y>*OMdE6um_Mv0!<C@Sf{"
    b"jpySa?{@=(^f&NkyATx{V_|&}-<rA{mdW#R5<>3#cj`=fdEdj!$1BI#;SMq;K>U62m0eI5pHX>AIJU5Q*>zsKWC#gZ8s+EGIdLcgmx(jA{?MhvyI5Jp1"
    b"ZFnf5;x+~(a}v!94h+DO6RXnTu<C%-Yfy=8rA30fsXvr5#r=7Omoo(Lq&H1fR18&htQLc6K8Ns10q#0guT;_i=g=mU6;mlAr+JJc;cFwl-<r6<Z>*0a}"
    b"h#T8tw<T<p8n^dtyC5y_Hko-Fo~S$_L?@ISV5rh-IXE7|Ry4Q;UOS*1_g0^w+6=dkJ6?mSe4wnUW(t%X8`Aan0}AMzH$9*4#DvJ%vK(n|9XV>=dB;x6O"
    b"U?{_V1?m7z;dXb-CVGg-q1Chz@yTc~anNJ*?UK1cWC!zAJBo-Ffs(@TGzS7N%<{-n`CoOKqsII)pl{d(eM>N4Js{64X#E-n79lIE5jo1`j$*LW|UT@Lr"
    b"v_hsXezXxpI7UagRi>{o`X1SF%+L^OIAo2cpn9CsH@<}^?!Cdst^Pk)>bQ<Rkv4_(AO>xMb*SMHkY@+C&T~bR}5Ic_0fBv1kzjoftElDxVlxPY+AOHQ&"
    b"m*G&Yrrf`UmeiobJyqz(p5;3PbI*VH$Og7po9V-U2fE5Og-V2lv=qS`26W-DuzWDm(3)d#&_|Os2G`ib2cPXXMOX;<)C#0)g6}kWhmqk?SEN`VbIT9XH"
    b"TJ9u)F}|y%8EoJyfDXubRn)+cbUFt&iNUe1JD4AY(oolGwO3`&)^b~9spf-jO?-+;}K4t=z#-td2p_}Zyd&FOLqQH9rGC+MuVqlPqw;iFn4jb5`#x%_1"
    b"rt6PCF)L9HeAo1{*50Y^20ODVlOTGmKu1K?X<kZTc7*S<&GHX=8FWeDEx<Ftb9+75Guji?2Lm!$T;Ut+-Dz%PER9x6=pE4YZBB)xEuSR%UYuj4$3jfRa"
    b"Xb#_sBSR@wt8eDEqK^-xdN0fgqhYp5n7V$4{9{n2HTP3jHDN^3I}x1gk&43Xm(emLCy4R&br6p}MG?FZ<xcSHpX(wlQKc5^$J;32}LZ#}X%fdRQNnR%`"
    b"vc;NtDxZQN!5n};(jQXm-p3iO(sgkgvp&*R8Ki53`9E|G#)NTQa)!Z$&M*u+i3?vT<eZRTs4E{pK+}+Z?Ipm>G!fH}R6$k%w(3)}0xEuu1McE+cOG8AM"
    b"liOi&8IO7K%;wUqbUji&PsLTAoBc$LHBem-1gzF_4F~1V!zFZ_wr&Y^Cj)Nctq_A(+!GvBs4C@ehd)LQ3uW3!Ih;(->ji<Y$dixstL_f8wLXbDoCKisx"
    b"+NdS=4Y1c*b!caxgwGqAB?|4WUgZ*8&CduVz8nT)YWJLwDi2$7U|?r7e<brp~f_})nagYz!F@Uc27$v6FRzf4a>g4DSAtmJyg1~q?*|e&FS~gXh#lp;m"
    b"06<D2xGt*y8a-I~Ie#okVPfW@(PeLvqM;j<F{G)$xiTTLjDglCav;kds0xDI*K{Hyf3bi#t`1$8i*mX9#~_GR<=x{;qO_Y!B3BP=6AT4il2P%rj2R;n="
    b"Y*IF_S38{@n$2q!%lCWrzVjx=pmr%d3bx!o|^++ZWH>%6SnNsh)qIM0zs5#?rTH;1|k-G%K$fiqRqIvxUq$|ImIvmS6bpXi>m!B5XEGB+ECy1vcb5&C4"
    b"Y(H_h+o{+do<WZiEqi5O{+mn`fbn_DgmN*0pMMqDbeUD1{Nr<cDe_~B35PjmY7{QMV1>%zf)^ZqaQsq#8Mv7v4d|J=TC&7sU-Tgk*U!Ek^0fBL03)EKe"
    b"j8Aw)9(anBG(bFX{tD_T^m<R_YuI2~d4Y&=QYtbx0HZtaM31D=`WS<D`(<K}A|p7ZOBVb|bj_14rc%rEB*FCjBIbxt7EB$G;R?aylul1mGd$m%!;J47L"
    b"YD0Tkr2u~)Dj8FgG6Q80qR6r=wsLdPZsC6ih<wVD#{qd=jB;8Ez;z1btN?CiA6*;y*$b4Y}1ceK0}U9UMR0m&hHU?kaTxQIAN-tM|pYP;w19Hzc}Ie5e"
    b"Qc|@1Eh<ZnIOF0%!+Mst<<foKkXZ7bMgpJJB4)f~C^82(5*}y#3*<Btz{-NxGzUrEdng%%`ndCp-WyLPyk9J~b7z@}m3}91}xJV@?GYL80hE)699mAVE"
    b"-(Mu^r6uR!^I0&QZ_cLzf)FOLZ<4jst@1}&q*bJ>}v2==kH7rabxE!H=EX&=KIXFd{D8m~>W(T%FLsvO7Zh3*;ttMvNAM1lSvu6+9Dlufnb5Eq-PC`BE"
    b"$@(5dZtm|Sy_Txw-3?hWq+lP@=<e{0V3a^}}^(~|<%Jmv>SyzN~3^GoVr_N!-UEPEgx24Bm_MTmYJD#VNNC1^(W8fV4a5jmv?y@j|Z%yEx|G*uZx?&Fe"
    b")VvbxPCSFeSfu+NWV341x@DL<67Hg9HQnuL<k$eY=yi)tU~XuAcvW_m<^700??K0nu4s2hG#oUp85kE)hB6w(d?lw#rnX&uMAUFI)LW-G3`Z9h<vIqm4"
    b";~l7g|$OX4u_q>f+MXqNOPK8fpB#gEf-m{7sS}+5kawi)zXpZwvj*0+}d6y&$;7KrffR(TDy&Xe32=hymrD|?TLj!^+z3ZJIrVK%)R<I+pC%b;v$w(8f"
    b"r4Bh{P<Ot7YV7hq&l0WTlfMi!P;SCxcK)_!{m9sH+b}$#!ZyojqA2l84`Q#N$2Jdr;;1vQSxlGotAfD$WkW`*YbN_J`^y;t$AR&4F-H7vDVV!r_t}lj%"
    b"5c!@p$*!iDy3jEkM&)N6Ku8hlnC-`d~9R>8+(Vh^gCVI$#kGmf*H;RsTs_~iP@=XH)V<)E9e(jhmu=x;F6o$X8>5F9^C!f&N&xZbCD6&B9z&O=Vw*C8B"
    b"=Ks443I-BMQIU`jI62E`(J(elE%)-g~a?fVc@|@fOTtT7O<iJYTXV>lD%&r;u)>lYYIk29+!)#_^a2bJb-Q&e~_s$6%snOJ<yfGPUE@@Cj^a<fW!+BWc"
    b"D}y|{-ODIHTEVRlAdsv9BDz6C0^z^wVg0$CoKN;c4%mA9juNwRQQ-EY7E1o&$cSP?t03AB2efi0Zv3bb@E!Py!47MCyPJL*M?k?__dNTZXo0s#(bfSTP"
    b"rWVUc+jnTWcY4MNAnMDe?Bt!Wo)d!@D?5fl=*i-fJrv3J@W}I&+=D*JBukvKh&2ysJ1gwVB`V!<FJ5Ame>#{4th>s7+Es6_cn5l4_lVI8twz9-tirD{;"
    b"^g9tI=*3ROTUEPkJ36Uq~q~T5t~DW*9Bm+IfpA-ktK7A|=EGR&nWY`-JhBeOUjp$qZYYFwp8{%s>g@WbC3A+MR>Vuxi;Q9_7ng`sY(Jlf0xucjh6QAzY"
    b"&Ynw(3FOAMrxmZkS&s(QYiE%Z^OUAvrzpH8pf9tT)J447#ybp#ib|8B-}kOS(7KW<`)yZkQtJLFsopK5@`V_y?he4yre3CDOReis$W3sS+(OD3utlJRV"
    b"+Z=p#iAg&yL-Sp&+vjA}AE%#cwinu@Dk`M*_vLO2Z6~s2oOXm+#QOy|EwyP(Jt-++HntzcB3?uT@FdA?HblmUs^9D3C?R4XWU;l0~Y+yAPshE~-GyJ6Y"
    b"eE!eB|KAty$Ya;?A5%#1PNsccAska^Mz^XF{6GBP=X9NyDHs1Ojm;FG+q+9N>Z7~F%F8)*``}{XZIPK40Yj{%Gs~`#v9yL~jBRl?NER<O1TkY{@e#y)@"
    b"C<ezoJl|fkEg15wMC#YLWLE!kmrTFycZjb$4q_3wlZU|RjfICs23#BteTZ->v7$q_laqE_XMzpW1ly!cyB^wlhLQ<uEA)l+mj#1y$(PDDG)Lpj|;=TZA"
    b"SYnhZ~!2h|;$j{{1;c&XM)fJde$^%-IK@m%DrIMOe;y00pa3@4iA_7(U_6^YJ)d2cTdkAG0fdivqaTNa3Lk6ya^tniihbb@o2q<VfMkB~)M}tgJHi5TV"
    b"Ga$rEDm<=%lk;3=y;h8~-N@exy#_G2K~jXCX+Y{McG<035BJFtgtZWW$HMy_g(u$(rZJ3{dK*@4E4*fQWm55R%7`+^U=BTIu98~OA5z+b~b5<6h%-x_?"
    b"*%ZN!d7#?wav%%i752-NwftLLT8u}HvZ0KR+9z}1y8=pjjM}I9On{}h5-+{Zy9rHw@um9x1Y`pY)Mc5hiM$f*R*u6$F8cK}YD*D3CARA48KEJ#&4Ms1w"
    b"le*VHQViaHQkr3;bL!Mif>iUgGb1%WnaP0k5zt1rRD`fI*of{PG&bkM(f++~QES%B`Bh_aqKbSr0_<}VVcn|Dn&LHqwGc8Ji19-w!IrEl+>t+Jok+(M5"
    b"}iDCOKH%O#OOb7KT&xbXPFuCY@AGU@<jlL>A>?gi7oEJYTn_6vyy*t+xd~sSgTU4BRD`Xm9u|y3)F4nQrC(gg3LRX=5rCfJtmT!Wlfkc-mdFfCVhjk8x"
    b"Dxz+Z#L@jf{mV1bJ~tc2F3b|1()dXcwx6I#Tj)K5P8r_DF%tBdKh(I+b*A2aia$BH9XdyJw>{)0g`<mk3P784?Q!b^WQb*UkC)#*(S{I78Bp@@O>F2R+"
    b"C4uJ!mrTDrL)w@frc%`x^|T{LaKBmg-}fXQ3vmj^;~@gbanP}n>s4pTc^{#ry$ujsi0jgZSN{2#8yiWl`f)lY8U-L8iQH(Lc_lAGBJX|Q?lH;-sTVBXv"
    b"G%jkp_hcRR=;PPETY8Y#|aE26;@Y2q_mbG}(-L~9Oym(n-J+X4928FH^Gz+Y^(ldAj`5SLDQu2nA7A8N}V=bBUcruJsv6C|#&Y5X~Ec)Q{`(A|$r_tna"
    b"dV~G_CX3gw$?O*GAonF6DM*su!6JD&L{<GPf2|M4dC^O7i1C~@*4OC%KQ$B(N}_VuZ%kYC=sD(%;XI4;&t>T>gtux92x5|sg@3+~TNuF22OE_sTIo0ko"
    b"V`>4avcB`9u{Y|z|qj}?Z%Z|fE8t4_q?e6bSlqj<O_Thatp6aj|oseav$%G1Dr>?rAfxdtA2cve#|A}{O`a_*@JV>Au+8XW?JNirRAb+OV18zbvMqB#@"
    b";fudY;<YYt4|`&JiZOoG52@{HQkr_d;$9IV}c5KMKZB|2ml=tHeVgy8oCEmhI3jR07x4n`k>d$#R>0rfKygg9PP$Tn2QV=+Tq=pjrM>8b*p#w;Ud1#q`"
    b"2(LIo?r_NzGr>^1bZ>>{KyEtk-uMoXdkojnT5!Vbox?vZN6NPuw}E362MnGBC4$`GD#<NfAkUbv1F*wLXmSV(s-hlCxN$YnOC(quyyS-^5{TXPNHSzMh"
    b"MLcwH!zc3a!6zA7^8!co1p}{(5Ncuz`=2{+o#>?it=3+fHgz9p@Cde-NyNWK#YmAx+vPiPqvz61reO<<v`wBS>;^QW1a-YOu<>gKfr_zbk?(+^Ko9)t!"
    b"(Q(7V%rAqEWOuCKJC(>W2Di2yWi36V91<SN=|03+9zbSgDoE%2OKpD17==$r)3VW7mNw*+FZRvwT4WO|9{<eo4CR-%^eN$M1h!!?vFlxaZkTc~d&q#8A"
    b"%}U-Ftc0ceW~95Ur&k8t-@yWR$M$#cu2UBMS3iTds*<O1UIo{HIDDz(B}fZq2H}FE5+Qhlf?NlJ)hN7j2_p<XOqfhXs*T#(H()5>+Nwr?$jIC#-RjJvK"
    b"q+wadJgQXpEbSE1*#7ulGg*oYdfo^<0s;v1JF7*5`w*Pw$40r}n||_hJRy4dOTbDVio~Q2#&K$yquZVzxP!g|aypZ;|M1bWIMEz07;NW}1|qki!&8h5b"
    b"3YmoLkf=g5`mNSnK>Rz6+ZMGJ8G!i&-Mt2kcz7gKUf<U&_FL)unye?bDBN)Ho9KN=Mi$mMnOYfKXNYH~;=L;`VJ`k2M8Rb7RG^Kr<CRyT=oP8V5VQd6z"
    b"&7Gm3w+K7H0_&}CZra{+D?k5YC!lRd-+NIK~g;V1e*kx_Ssncfu7G<jv8bX6%ZQsYUTU?9!b2}+tq@gKL2!c@7E9ldfH+uU~7o&c?bgCQ<oRSif$f&fv"
    b"@pF&jS2a}GN&xvhsbvsO;bCpxfpUE(_xVHRxd;fp6L(f6YmHs3;MVwGNLCpvdL0#6a^J~p78(B$*M`PT?RHd=i6qr5Axtup==nw5(YE8sju;}^MqM8I@"
    b"DNPbwdBZ1qvCVvs5~?*f#vz^`E9<$RUC^iN#!3iKZj%Ym93yR22nieP1tF#K85MB1e8ygXeo18hTqlaJVuolTO@8ZA$K6cX1kgCb&|wX2XfKHC~)8XsE"
    b"6@!EA{V!G>gTvHyI*+CgRue26-E2xl*6#sEUX!%e2cxuJc|wW<KX3y4^&ic~}bP2)(MqA`FLY+UQSxL|Z;xmeHz*=TB$W>;7ChUdhU!Lwj=`$)y{1isM"
    b"rVtlQrrreIjFDLy>`eC4HR`P3g{;-8z3PK;r53*13EXiPdS<gKjf0ZWSZ^@S%00Z4aFlX)dV`z`Uek^c5}yG<sD8sUvMaR#mRej0CUF#q)a?&2mWOfR>"
    b"1NjOB(UG;pY^H0Ovxt>pBzo|1Z27nkU$QqAx`EL1ci_o-CXE~(Fr@z2a6$yjFK(Zqa#b+<vx56-wT?><mk0YMzZX$`nX8k1kru><3*xQXox83i&^rb!X"
    b"Mg=ExJTv_w5BwUfbx0Upapva)O4L_+?%DY<bKP5hwjNSHibB%PZdi#cxI0zG=whWe%n>ADD$<3xhI9H{%l+-3In6%hZwJ*6{?GH8ZbGu$+!OovF4Ypp$"
    b"<E7pg&m0~q?+qHbBym{3z+BEAvfhurf(o$z)kFx$<pJ)%lz{1^9K09>UMuQOc36-J8v*OS84AOK_L1?g?ZQ)uc^`)J5FTKS?<S4`LT5DXNfR$UiRm^K?"
    b"~ByCkFwL(S6loEI#-lJ&&BZ>g$0$uL4hjU%cIRb-A;x(@ohK_Hl>+(tr;<4r%PjoDYvN(l#Wy;zZ+Z$nUQ6I?F&F{yKJ(&CU5ZF_tU|5X(HSn(y0Iw%p"
    b"u@_3r1_-Zmpk{`oeC?XN@V>+|`z*%DRFJi_tzrM_4sA{CH$4GH!EoY%-C#PKiB;p;E%6s5VbplxAtsG;`^;ydGAZ%lhD`swCc=rczv!hXv2B}AxPK3(a"
    b"*3AVl`DDY1n1sv#q!=Jcx;dJ{t62ge;`?@l7*RV-druC^pSii$G>-RsymV&qD_XzKmog(2oKK|$5Zz5g=o~ggV&q7i!V(xF9M2i3(UV>kv|6rHUX~xhC"
    b"|F=jywA|*X>ctZ_W&wU;^u829aR#3%di55AXFwU|a+b$XtoZlxsp@3#2;(w{NPWu6p23h=<!xeX)MEvR6-t$N5<JwsBkha9?SVg$IPL6Tyu^XMLsMAEV"
    b"aAd#0ocZFf^%CGk|T}*v?q+$q@OqNJkw`wa1drsT};K{ffcOztM2i9bIA{&i9uge>tMi=oZ^8pxUU=@gTL>{IT5ku-Ll$5+<|*k+_Re-$czciHTz_sUw"
    b"tr2!v?n^mGD=@`eel5pvx2eWA;Y+eN=h~2z>Bdk%`w><Fj(#I$d`t!ST)W0Y3?Lnv$V)bCKJl#1|8l>Vq+u_g+>9em-BU)+B>#KwKTp(a!3*oNpbicvB"
    b"FYr5TzTGP?j^A`OR(=M^(&i~t8I;fO6ytsw$>&1ag!dh)&^_ugW$0gY(IRJ0y+0$gn^UBMeah=iXzLO~u7<$@}HOFOK7$$D@5zYm_KVG<#j6p6i@n>BC"
    b";3PZaIbhh>Ip25pt<Cr+aEk3wf)vlC69P_c&h-(gfazG3pA|Xw)dRH_ZBXjs^owss;0}TDTL4IL*eqDK;{qT$`J92@{EHi$b<+w*~9qI^=Cj!dNx|Mbn"
    b"FXs5ISqcZkkQrNoxQhI&odk#siy8g~!yMV3#?EEb$E}Yv<)NrONJjXY#}r2g3`2WfY^Nk=3%q~kEv@uum<pS(XyVI)AI0sqFHV6un(KV_)FabvHec+K0"
    b"E8zSof~{9@2{h=bXM<p_4+7*LnVCUx>T#3CJ&3UUq!c!Y?meB2dWmtDa1iOJpg7v#(!|c1{qa{3amdd8EpQz0bka~f{$H9Ys(_2bU*KtnU01o={y$OGZ"
    b"+_JX;*RqTftc=9}B)^dGb{;Ndr4VUk>ZT+090&NvcXwnXm%L1I1W`p@cz_JiY$_1tXin_l~8edq78AE2JOl;05Vf4Kbn)H?(RETRryVwbTFw26Wi)IRy"
    b"7YZK|H~u*f8Z;ZSCV*CH74sZ6VfFTwMC#-gSO0TGOBk6mSrL9FgmVc2D$h_<bFWveG{Ko<!S&!F;vVcjS<9_v&rut=s*1GC5gYuUF(l_nSY8C+5?MF8*"
    b"0W0O~qwcq~H;Bd|QqPH4zoM$i;(Wb-*Tr;qw^Hq!PM;PBhRZmks;uIRIuHmH?%SnxRIZ9%M+*`M7Y4tc`kpu=fiFmDeH4Ubps+=>Ex$A|3XmY$;MXvuS"
    b"+gKgF6iJUU9G$As)I}Ls8)cVEVgj8WmDa7aE|kgpZSfc${z7*;L_vUeckdnMsXvrV1pX8yG)o&NiKQQBF=AOcIJ~uC){V745<5lIgDhuvvg=l^JrLrgA"
    b"E{7xdqcP6kA$dl_zMV;Q@H}-NU-a6|1{XbQUgNd25r}UG>a+GM9ldv-!vV1@)R*Fj}RQ`i-|Dt=eXbuT#0YFdE~H^_Vj!m-lY=Wbk)RfcVRg%JZE=V(^"
    b"0QR{Gtk9>00OmB1rYY*q+2y&~Iphl+H4<z6h6ZZ2!)69vH{*WG7|U6PniCH4WpK?Q3ko6@imVji7t9zPf##)#M3`Lrx`cAwVOe0qdI^wEh4PX<|$PY#g"
    b"-DVxs;&O4sRpCZ>$6O?lJ79R`|i-l^t+^ud#WqvVj;dAqUQ(xY6TFz;d>5pAi(gjNhUd_8cdo>~5yTIR9|DeegwF=|AblJk{9{dJEbO4Bg+tMjO9E>7("
    b"*TcotlVXiv&n}?ACJuw|0VF#A2cpcr7=rZBu+lMx!Vm@!*sYSk?ctvFEv@2KnJT)WW(Pi@RuCSZJBk11DM$dJ`rGDHJq0l%#p8aWWkHw`X@QgcRJF6!E"
    b";b3z1BTuhBzo7eh7Kbe>i*MtMoSL0|MJ9{UYbTv>?wSSBA2qLz0L^l<BI1q?U{$$|^o(*m!fVZp(=+Z2w3X2BW7qW(*~8?!P6s^6Yq*__PnJ}9M^*$1K"
    b"W2L8f$78D<+k~7j~40bB{G}+ICL%jtRWexbuj)@55yC?@n{#TV(Fma>4Cd-Jet+c>RxV5gDeRO&sv_&eO}D&NyP)~Dv|qkUHVM-;(pmE>4Ud2h??7%eq"
    b"EraL7DJ+mI^g|NBs0uq^MwLTpm?y$pbEU;v9V*{k5(xsj=vJ67v9XT9H}@++F3ohv;LA?#cTEHNaErwmE}I#5Aor?-xAJ>fjxQiL$-i9SL31K$$fC?PI"
    b"UY58U}3wZ3_)92!b>8+Dk-#TzISf+<_~H*d`%!<*_Zm`%eeJd2>>b<gL;NJp&k)mOM_q%Z-Vtg+*}T?JwAISAC@C?7SLn`Z!;Eoh2Lv`W=Bb}s`UT6!A"
    b"ZJ(sO-;>_UbY&^;zA4vQBS>D(+LKpdFZjgLChwO<tM`Nd<!4;8T*;ipV%*(iLv4h4mvoyuw-Sfrzz|;(F^n9_JGf1pw(qI)tH*U;y8Uy9(Crlx1AZLlR"
    b"d<ie+hId|Mihr4fWI$$-^Xkv-<5c^q`7@2HxYAvlGVa4=D-cf|ly4vX+@d%X--BJou18Yo`J+z2S4p2wBY!=QKvQ@Z@X}q5_Rl@k-qYtsyxA%7Z)r{ZC"
    b"S9>_LfVf`4qtNQIydU<*mxLUtqy$#K$QPT#KU^KO)W5E+M)c*P5Flxe;RM@+e+ED7V@^eJV1!gb2{xFqXRc7-$XqKvoyo&{roAY&l7?_;`{k|x&QWg?)"
    b"k@P{|E8p*$yzNs|IeP&4wQu8DrQ#6PV`k5R~ta#BZr~7|`r5zoW8Va^he4`Rg49;oZcT{tch+s;wFwWrC5vk5fP6e7S3U95d7D&30%?qbl3Yf|J^JkSa"
    b");(btwp>KgcUWSQhb3p@o<2+atep7lE-poc`kY57)h?Zj5zEtZxl&3z%M4O+mwPVbm{nouV_6F00EuDS;Nxhu&Kc9OMrt}GR?Lw&;p2Nf|D<}J8PNByY"
    b";0fEhiWR($Vf3(WeGwqnQiv7TXQXnY^$K^hN@hJR}e@^wC_Kna+1uBcVNq%JFh)X^C<FAcxKE~?_cQeDgsf^>Zz@1aYypJrZFN>mc9aXDvT~-7~4f{mW"
    b"VKbX#Cdp9`X+X|fjx?j-(cbgO?;|&pj(R*nh&{LP^IlDks^&0=HF#8h@7vs|D;pVVjwRQ9_&IzvQkw6YlCAjI^}X$=BfVV5*l>JO<$nzF;FOT08sJcYS"
    b"ff8T4j0Iw6UteoP*P3>+c6KAG<<;11Uscs^xQb;YD?$0^Te7}yrS)(qMWtif{L`D*Y3|>x0awtphQt%GS`%CN3z%`^9spLV^r0x{O%iFg1b1IAs?m#LS"
    b"qTRJ@5X$Hi9e~(6Qp$$#+v!4*o<mH@iobv1qy$`&=0g-9jGh(;X+++snbssbBvP!!rvUsnX>E$?LY?HFDNwgr@JNC0xR`OiRg7GkH$EFx$B&r_k%q>q1"
    b"1fa|EesA$iF7v(kF3`9gxw(a)lnBKeb~S%?o?vkuLrPPe}tAV~6d!BF7bl~JF!?Yttnd&`ax`?J>tp4q50<(^4i3T6(!R+`S@q{Aq++}2%V@y3t$=JIW"
    b"$9_;+w^E0=nto0@tB5EZP(v;0Ewr6YYgg!ra9FU{l;~YE~+7wApDn!|JBV|n3W7+lnUEcWv+F5C*mJcg5IchQY`=x2at>irG?@e0>3YS}4pg>RxBqB}1"
    b"FfVtLI3$kG^|@)BqNL>*q!f_(QXK&|`OIA+&zwUqo1?uCJLQ*}Zy3wqDx{x|IBqm4PoXMDyWyL5=F*#<pM`?}^oB~F=!Oe{^F$y@k44I?wW=IRV62*a="
    b"6)R6*5^O|Vc5_z*xbOd|KI-yWtnl^"
)
OLD_POLYS = (
    b"c-nQGThb)At%UcYXLSro@VXX-_rDE)$$xY_P2`a+g{*cJiy)B51VH`sPx<?wfBuS?b@e!<pZaT*|NZgT-+#3^$EmyQIJ5q$<@?u9t-Y@{cAF>WO2407X"
    b"Fa9#HrM&p{`~PjfB*AWjnQW*we=O>zp`*^C!&^^{M9TRweK-TS*=I<d9=NES?A34{-|~5TC=agJ9d6`tNQB0E6Vx$@h&^++H<dV#`@L9*N=0T7NgC!k6"
    b")8tXTxA8t=TaUFWs%^weOlG)>&oGvg*5L^b_UGhUx$J%g=iI?B3Rxd*pMedvo4%)e*xO7we1_^`1DNJpS(&Y{ny;OkR$Uz&59xmX9OG8LY?)r`g_U{jk"
    b"9iD|z44|L&#LU-7>M?|N<59;Gh+{MEmn*<<%P+nFbO^XHt>7M8BYX--+Ip2{bV<fv?H<HaY=pC_QzTIFDyR$OVd=!0Ehm@j+X1CaX?6U%r?48m<KPJ5("
    b"R5@>}ZnRtGr<pvH`h&LJX-5e2qHnH^mAwSDudZHME{rYyUI$11m%RP+Ges=KAn0=<*^|Jcj^|ilNTeb7f+VC(FdS#D8yknPm-}zzd*q9Sq#-H2nB?!)H"
    b"?73=d5gSLI`OrD;zP4f=5XyUO>>o4qj=wyiC(FzO2!%bv!K1y7z8<3z1|2U9z9u`&=>>}l3ab6m0Wvk`GYb&lQ#k#V_t^1Ike0Vb0<8}YT0j;okUpoiI"
    b"tqX`y_a@j&n&$rPppL)+>@v#I_DoqaWh5~zNIK|>wAh3(MD_=feXI@mFqs~Bo+vPK`ZGXT&gHQXu&+jb6BwV0misJwu_PllfNLt4rk*Ba?Bqay!JdY+Z"
    b"sHX?78s5+G-1Xf^!OzS9EuR_(bjFtn7y$<<>n3{&`+-B^`k>WrfQ~GAY|H3$J=#x)r}$&x{PB^*%`+JjUF7DZ$-h`%MmgY||%Y2WN-%2m`W@D=D=FR{)"
    b"H9a@5fV2({+Q=*Ei5$vAR3ZpAq|D_*QhE5;%m@eIuV+NXD3si&7UECDrUFMX}-tF1#2z{fCX^dY_#{LMf=ae<qb=*JqiPu{q7qGp@qJ6w`5u^evf5Eml"
    b"!ve}6!K?hmIZgeQ!96s4>6laGuR_K)3=pkb+F|A+Ud2wS|SVn)|_p`^kr>I0un>g&MxYYsY*2xab7k0>1Ydb&58M7X#-JlMHZDCftHlt(Zc;T%_(en)f"
    b"5RZc~*<U#3wbmG?RFC4DBu08SPhy$ao3QI)Lb8m5t5&$QadU_bFpY6cJ}xjGMR|8LaUOhvjJ;OPR2V9VV-0cpi~{HE(~i<u<{N?3z%g*DWK&R(U?!7K!"
    b"@Yz2g$cTj*o5-wN=e7<kwb)8vrl8zA&!HK_h}plste&5AhSuxov&q=VU`rzZRM2l#bYj#^Bo7~Pz{npizW_&hnpNQMg4%CKQaE_%mFZLGPT_v{uu(Xmx"
    b"z3TMq~`6s%GCN5y9A%snXWaDuPr+{*&8#>qGflIpZO3wPI%+pX{9t$*~cBfPYqqdpGzx&fQj`(1aHNbjUYh*eTp}DvOQ!p1{>hTU^Mont&%<juOT>wQU"
    b"IDs#cK}gfJYd7`!9ThJGAA>}Q}lo6?X;{i`c8!Zm76{Wxyn=+8;|S)l?IIqleOLQ>#EBXNF|z(jw*QAf>EZ3-*4(9~&eQr=Oy;9c-PELl}(xZIzNpnQ_"
    b"P7wiLO!SF8=-Cg!dB00oVUzy?*wEDgg{B@u|?xReM|G-pV_kk2%K!qH;L@X~MF~Bz>eJc4IW<Ozg4pGUa2TF<j%$W#~3Gz^g!~CgewaEq*!Gpknk`9yb"
    b"QTi5g{K<a*rE%n1q5!;k9fX9Z6_F|Pm`!qwT@gk)N)P~tTg0T&hVxl$$1kJ@-usOL?7u?Q*0uRp_24r@nQaiYhK%ull>_k9+W(s7U!{SZ!f9~m_bWTJm"
    b"vh*{kL0cr1Y|_4Q*);2DibWc%_WQ$?N)%Q3G{k!4Kx}EVv-_?zlek=gFlCHNEmo4BF$3cP_+wo+>2vy2c4$9w(6V}_0~n>c9P<t2NXut9KR?;MdiC;N("
    b"N~01;eSL>?t#LNtIjtNWVeE@MRUB9P+3xg?V;l8sD*w<j;y+==vZiWZ21L-~NV6k;1p9#XuQE9nd!79@u1aKm>Fw?GMQZ)4~fJhZC_`#d80JYsjW^8LA"
    b"CdLt=myhvh@1PCj>=awn07GU%p+8X}W-laaGHJF6U1kCxe#NEm1XIXEWKHK4vMv)l#{LEKhL2DhS3<4M&pDFUsnr7E$rXA^rJVO?}6w)t<klhD}>K6W%"
    b"CC_m(4awi;MreGx1^4{&}B3KJVw*o?BRRgY(IC(CdM%C$(9M)y1PaqP*M_}tWNw!cmycl|<a0&pm45!6Oj)m`)G%|+8qe2CRZrr9}^45lN8-zW{h-7cl"
    b"{0IJeU3F$OZYsO-u+11J$ff{Tc}0QP5g7sP%Ev?|9RdUuoqI76b<sHHa?#(|y4c3t^~ts@2<JqaUZI%}QPKvI8*kK1)`Fk!$dSPdH?dFZs0M0=Dn<Lu-"
    b"gDV@LyF=3*e*vR>5G)lCh~$Lb|??>W4|>v^giDS+dkdu{jyX^!=p^-6Ea1-=q(hB!!>cZ1#A@QgXJWVD#eI9h_0!%$#pmf<uXH&p%W_o&M*q+=!`j(<J"
    b"7HG_)r~sI}E^y!3U&T^h^RE24FD@8|}|70|*fFv@oz|N33^KQTW{Q<|<|894E!Xd56{iD)6+WmWP!PV~Wmn>9ypufEKC-P)ff|X_-Bj%T{37l1kNI)0Z"
    b"OTWK(>|bjiS0z-(V;VG0fdjI1_6@=#UF57K7N@<`>XFjSM?`;f-F2x~PfB8|yPkGKEc;;qHsTEugRL*F8jvkbC)RM-Fp#YLX*;-9Hb5qU9=2PY&s+}_~"
    b">a#Dv-m~*M&yI588VyU5Jis|C8#cA;-$ZVk4iC-_IB3AK<8D9?Z1E@gQDO=w8d?S2l2xw2PzA3wR<&$pIw&FptTU6RKrbJ*I)tJsxMi14yb}7w81IEN}"
    b"Ik;I;#@PDDtkp)2YGekhA-L;XwI}6W%(v3NgL{xK5_Ikxss(f|>o=Ug9W{MbBTBIcr@_BUmdn5QSCngOyhS3UfDE(R%q9Jg8nEC}v6AjmDG;QZ`l(1ls"
    b"B9lun{a>%y@iN$z+Dw5P1So_2W$LrYgV~_Q^;&bUE$%p250J3Z4rks2v2FZGcuiAw<Wi8J@4)lfr)ME9}@dYZ}pvuw4|x?vGE|n$}w;*NIGlgT>2ZbyI"
    b"Rz6Fh@_Jd?Y8Kg@e$_g9u5)QZ^2Ju-)#%vA(J@VnHY8+THHzN25;AW?9y#Mzy8EjIxzQRmAD0ZwvX-GhG}$tvFO?Bio&p*-eukUc^-~Wnw~c>u*=}0m7"
    b"n3<USHofnNQp@MGGjyjGamrm5*3(!?44yS(?qiO<xOi|UQ06*^U=BzKRTn8;e>`h82f&nyBA6q~O1p-ZPibPBQzdh7u)KBkw3EYiDIhO8eVr;6g_U`}^"
    b"sf3hqAc*}=I%V7gjIG9+B20&2D@cWL}q&9W?>5B8&*}nV&okznL=eegK=oaBLT@fE9haJvka&O-lzza@6;GSSsb1eJma{erLReVUUIGTcEk_}-2dGzGd"
    b"MH+Bi4Dp^Sv}s-uAC8tQ61oCES(Vd3KBBBoH@F_^(-ZUcJZeP+!+EoT3CyuIx>4E5TaK^0sdu5gW((v^8W+dzhBk})9kDwzv{gllP;xVKG<nTAgxAX2i"
    b"7-*knNzH(_(4*}6_@i;{4WM7cg$(BR)HJ9ww9&gQMQH<_M_B)nm*D^hV?^Xn)(VQ(LUT{PIV(@%g&;c<(*UQ*CaAXj`L2by{#}6^_m7xY<meZb~MDc_A"
    b"<S&Egk^pPnDf}Hd4j5W4pIxp^D5oih8iYxLETdoW|wwLB7`%ZgsG&<*B0|)jz@bE`)c@P@s?C)EJFBzeDJfjcOi>I~vr|=%6!d*(y+saK&3>x}uZsakU"
    b"LHGA}L2x^9YaO+7t8&*IuGmm_V5>7&8`)P9ay4E2Zqh&~feFXpK;4X!0{`U!hvR8$r2znahNjg+XCUp~a5423zree}BMQQc7}@khb_cP)%%I@;tUe^FC"
    b"r;-Kn2nA6kT41&JjvgNZL1_pQgu~P+yGgoJ!IJMtz4*@gRb#gmQ=8v{-MK>S)zS9A|QhYR)CGRNa<YTG{*EKtsaXUCY^-!-aH^ZbFS3s6qrW&f;S82(N"
    b"ZChQ@CIRP$@6@Mj!w#v!@bsx8tm^2ubs;Co#Hq8BApiDm3h-o6%_q!W-U>Xq0@)CI_+BIDMgCN2Pj2?}<P9gux8Q5Gsfpp=fWnz(+DpS#RRHky8TSyIb"
    b"hJc;5i$KhjNv@^bM_p*M7`9do?t#iQu(SH{C&%CqH$d`PE?b;-uuXwBR7W{f-vVdMSn=%1kXaT^~|I~V+Vv~SPihd<kOu@*xzHwRrLu-#>*o<T@oJ9l_"
    b")b#e)~k*<GA>m=D5#E<&ax|uWEbSn%~5UNjYT5lr|$YKceGu#f_l~Ez}3;Wd=pWmXIXfwW6h0iAmtDWJMyWi&=Z?Zp;wMuv^pUfGK3OqR3GT+^K+aR2)"
    b"%J&}2GjJU_OTe0FFY3|6#CO_QPxC_8%$!%o%p98*j*j2u(RsN0Fg_R}m~-#z9V`>H0xB_p+_Ygch?45JfN2QDS=>W&=oZGLn(hOl<em3mA+t4X2q36ZI"
    b"d#-{hnd9E2%;yjAs3~L;zt_p;v3$j+klA6_$y#ID=%`YLbi=EkkxO9kFlr*Y#6XOE$;9#{n*{10x6~W6)K%`2Nx}e3DYgx41deO>@YHW_fJ%j(`<|%wp"
    b"ryfS3kEyWkQL-Ygk}D#^(etqG2GTesnaG9xE^4u9VI%vokOp^3xHiMMqaxRNHm*=j>sI6AcN)6wu*4rsBK(i0Df7c!yOOdS;f@xOk2z5KX*S?qhath}v"
    b"Vzm=8pRD=Ntw02<5s*A?9c?Cy$S<$AsrU1mSqmRRf%Lt>NwI0@C^1+OiNl#br>O^)xKvSe(w|tq2B7roy7(P>ner-lukWrY)&^3bQz?jNySRAX~5G-5G"
    b"<iiaqHcw9<;GWfQQn!307>671exjWNQMLO}#Bs{uFly)HMw3D%h}|(9IA|$#$+Fhy|V54Jh$VrM{z7zn5Gbs`|6WO>cN$W6cq}QDBv$)?97pQDBk$C)@"
    b"tJ-~jzmg>DjFmx$_;g3Xhcnm;PH3z;EVS1WWAr#f{`zU$(5J1HAJQFDiJ8F#9#Xi$PkbaH8hCaab!t}M-SA6V+!N#N``d<?q#a1$~MY0kqt@@JCy$d}z"
    b"BE+{1(g4%vH6RHh=YHt<fCm`=I+r7on-+sWsMWfj321Ev#QHW`aftq95gM4MnIpiXexA5|~X8}Coakwf(yH}LzMl+;PX6LYC&4G0{^9b`-AGr$6O)S^0"
    b"`GPsWx)DDhKLzqr3{8#Qol7c;L)l3e5e!Ed;|6ojt&ADBJ6oF{S&t^Mt@%dB^os_pG{!KD4E#)8GvM@8S@`A(I@BS&M4uW~8KJiAEE>njY-sE597JzNR"
    b"+mF{FSybu=FoMcaH$aa|4@{9?u>oQLk_oHe2%VOnnE2(Y=}<S-Yz7TurA>s7OkRGwVJz1K>Wco`fUlB>gT+}&zjYECuh1kr+b@P50Knu;Mn^SL8O6IZl"
    b"5!aJ$H3XHRNh=zAm}**rwp3%V!+@)V;&pqE$76jMYv3?^AD&w!t#(O)0=mbkEiYrY_g&;z#xjRj2P5+Fm|CYp@Mvxrc4pZM+7SbWUDa;kmA;-NK@+S@t"
    b"}UN)WBNb&+8>A_NXYox5apVip?q(xsd*X0Gap=?>s`JMC^*6))(98RmuH>V8yHNx|>}P5Z=D+sh$>s(LqgS9iBVw%mP+2`5^u@>U<EnR33A>zw=RcIv+"
    b"q=39(wii+pb#?j?flAoI{Q(;r3+m^dpQs6Kjr;Ms@A+p-i&}H@n4S{P6@*P|H*&l$Y8)60rG^8taZpSVwX?-+Z|1r~{C=@>Rjx)Z;s0^;Q(lOYKD?+VL"
    b"xQjvP{4zALY=+qouBUI^VscrtY2Iesf>EBmT8j3!@Ok6o{EV}osa&vZwrILYFm9zSLD~mrL|`=C)iv2#wG>?|o`wR|EA5-^YYsPnwQvxE`b^U_fJ&Zo3"
    b"2?r=K8~n~=Dl6@M_OKkU+e8~)~&HbUE0~x+V@@&g&w8^&pxIKjmP&XM7WoF|EbavYErbTqrzR5=P>vjSA`Ki=%%mBBm)_>N)yPZf@;~fynkvQUHs_ZGf"
    b"<>9jSL#fPj8;&kN*M-7qFi"
)
GAME_DATA = (
    b"c-ri}+pZ)zmRR{O`Rqg+@1%aEQ4cMs9|Q;kp)q=zpP#)J-8|j%L_}s*RzW?QsPf#$!;N<5WnUII|DRv>FaPCV|204U^_Tzozy9Oje~G{SYJKlIud!$CZ"
    b"PZc9)k^9AlJgk*8g1+`u3GBawe(zTAG_>d9={|Cv@5T9m9<A1y{?ga&b`d5{m$-x``h0hAJ<WH8@a4mN1g4ewOw)8w%T4f_RYJj6-SwQUU8Bg+u{Ou{H"
    b"wFu&UyDJ8)A;uW|UZQ6KnZ5?x>fR<4U<uuDsW>>nf|C^W<x{n%5fbU*hC_#@F3uj(aOtoinayx!>hok5>08bMH8OyRK1NTyNVYF1+;C+U8Va_Zfxaddt"
    b"4ze}C`AetAw_!@hRkbJu^#*Ykh()$OZY<(h9BUPt(kfBSF${onq_FaD!Fa(R^NQP!i5M{AFsAALW@e9Zn>^|A9~??=AoBVK2et&d!D{1?Bq_^rqOqdek"
    b"{;=lFCYdrF9alklej-%%FC}liKjo(`Q*5kJxzm529#&0Wr+wt3u(_iBe@BUFsdDMEvfAL$3-{Krm7avhG<G=VV&QaqWaeI$=Jn`Rpv@##9_PGA~XmJNo"
    b"lOHYap~X$KxQiCI5zqP2uN5~q9`Rrw@#-JFUGZQ1*5kL)AAQzGU-1N1l-=_&;+jTWQ@o4Eh-(^gO(X7m^!^y5#$(ElvEug?zwhyg>i(FyK4!`B-+s&*&"
    b"oS;{#y!lqho}beU;Mt}_Z<&7%15<+tat+}%C9KDTKpd6SCo$y75~NWQGP}Fc&YJ5%40|QXgrT-u8$qZ-%&mq-ebq{qdGixl;3eZ@$%yZMePj{mlT3`88"
    b"?xmeud!mMZM+yvNi4`1Y6lRHiwA2$(em~+<%DJ>YLA<t?U~$I|TdYcx+LpV{2jGlBr$s=%U(Oh}c@#x5VSlWw4cfOFZ!qY-L|6LZ&8UszP)W)Hn96@uq"
    b"TR-^#vqQW@E|vTwA-sFUp5*tbzt8~ZjZEBiL~ZS33Fx3O<y-^RY3eLMSh_U-K3*_RrUsUo?vZ|9n+C7EiHsVA9=lBp?~s*<TIAz~}FB~xAKB15n*H6~M"
    b"KqH~zEo!CmP$yA#>*?01ssX2MF@8mgCc`~&pS{hq<M^vCp4a$pssY97cl&M9TYLux*bj=7_=wfTsrM#~=X!JoLqB_yBhNw2+*ll;V4z`Xs=w{z-^R|7{"
    b"z^~Xh#HP8=5YYf*#9(V@>$nhXoorof-IacU&cWV+?jf^pX5V;IA=o#wZ#<$9?3>v)v#%YCJ<I7@*tf86Vc){Og?$VA7WOUdTe#-RzLk9|*Ie1RRy!xQ#"
    b"{HHW_Zxz(aleJGCTeXQAUgICbd`<Hvc+?bGsXd0yra@O-P@o@yrUSbC=&0ew0OVK=fwf2SA}|2s8@xKr%<m-?-Zdw>~x5IQ6##nxQz=DCmK1547$<5tq"
    b"yK=aI1sM9bE3<a>t_FrfZFAQK(YUzM|aZlrySh^tn-Pa>{8J9Q|XNoO13cx2`C+ctVRO6ystDo)EREP@Br)F4v^+qA;EJik>xk@hH5x(#@4_u9S*Ys7Q"
    b"s*sn9z`Pj7e69(MXMveXzQLzEsO28w#c4OZ$<^aMEs9sd>ezS1|<i`^KIYG$|0ZkgSvK9%ZI8Io!=sSt6tO1BiRJa&s(7$PpRGAdPSPK~!0f<Y!8Z-}_"
    b"J%D5DoL1rLgB+807N@bjMWUA4y(P2UiL_Ep(J&wZIRH-kuWdy?+{ZQ00M2vtjswv`ljRB3SQmHDnb6X5hwR3%)>+4)!=lbY<DnnGImed}vtd0v24KapD"
    b"1OsR2Vu(2W=!n7C&WWfXl|Bb8F9au=oM>{Q$%z=L>f}U|6Hzy6=oc~Saw2+~N>5W4ceJ>p#T~7oh_f+V)x{HEJaMW;-5C+>tukO$MyzO62p-+$(d~tZr"
    b"q&p;Lg8|NkC8hxzz~e<)QITc5fc&huU!o6G0KHd6)1`r{LxTi96*G=(dbJW8cJvjp%ySkMMDmSCwiF>1%duRWoXeRL&P&^=qRC(#mS>WhlX(>;u$nXrp"
    b"CzB;w__kAmSM`w3HBWUIrx;#865u1Zs+U3jIc--)M|S@ddpFMWrnSs!it^gpM47XMm~_eGEe7W*|6GUy6;wgT}*&1}7SvXrR#zPQ(Dz1}7Ta(O3xXXre"
    b"?-?ufCc(NVO}auFNt3BjWa-8Te}j$tP{IP|KF2u&(9tT@!-`WEkKaea(9QLz<q6e>g8QN2SIiv!R{H2R1}AJOO|8hu2gk3iK&UAqt{ZD?&*wAy~fZk=("
    b"aGtNZE8tNJ~qNBfb^p_CqvC;G5Y@I%$(?@jrh)y5T=_5KrOo%8<wdhof9z$KIhH-B_2BZ-2lH>Vj)Wr)C<)W7kF(?;LvQsyD^mw67MkNdp$E#dv<w`53"
    b"temoPN-9W*I7&3G5b?S@y+ucr?dY;0;sDf=jyj7G5rTc`GD5_@@j}p9*&1)K$Adw{Zk_XXZZ%FEqOqZ|forDo=%_B8N)rODm-`KyEJXAmA)+wjOdnkMh"
    b"!@)FMnW@=1E9Zj^p_C)wkXHdPp)9{j%G%MjvCuhVmjJy3~Cg?s+gT3YS|nGO(smEI0|D=i1_D<CK;NQN;v=IS{8cxs{At=XI~s@aj3-wQO!cci59Pdy4"
    b"KNd`sS*ra50!xMC`Fq`!|<{p3^r^DD1lsJmSqk_n<J(dGmfzru$xe(<I=2sgr|VDg@u+@FBtgpuZZZLYTRTFdnWrM~IG~aHmMuvY^PI$Y8@{!(_u^kHz"
    b"7!D(K-taDb@P1LbL;nTOz?@!mo-MC?odH!#u$RUR`sM5RdOx5{srFrg<SI24zLLO<v%vDy(7?i{pZ|8({k>@nDi-4l8(f_(@34vTPrNx8|9xueiwUxLD"
    b"u<8hZXx?8XtM$}W}Pf<Qa{hnz5IYj>y<5O_wyw#`Jx7ge{Z#vX)1b4JK9xtA53Eu!B3WxHIC<shbDnsbl2)0rq=)OX*fof5x7W8KL6cGG|Ia{a}g?fr{"
    b"Hc+BN@J}j3p&roTMW4VydEJGVTzIu;*8@c<1bcAxg)0qp4#79Bh3;@v4QQ$(ePVPk*wUPcjxhuqIDEyRM)w}{j$uKum7B(}8yI%cD`f<~MgKAy6}WMwj"
    b"f+I93Y&`!Tot3~h!G=14053~N0H8*W7rK8@E95q)Z)%=o!#gdhsJ-@>JSCNV`4OoaTLKGgFQ6<2d`)H0%k^Vj!D~}+~Cw#Kr@)!7Gr1_fwAwR-@s~%As"
    b"IIU%?}kjG_{6TAqp@25U5dOb7Z=&=yv0v44R?sN4ZV2!sZ|7)RS&$V((A-p^5T@$0<ZS;(1N{6pM24U?+Ohq~Dly6q8P2(g94G_@wDhs`8`~PE@8zm73"
    b"I{=;;yh5GPKZiP1H~oCv|;aq7f#Kx71aRQBM-PgLj0JD;e|6V*8^lsGSgVLZ9G7EG<lo1RTS3cF!yO-!wcsTG2)oUL(v=uMM19Z&s2;KqtxFSOd&BZf&"
    b"t6vo#x84N?j0XpuO7zrLTI&wt(6Jvg&Q-_E>7!gA)=AVtNI&`8>3=!vLSe&TX6V+<Q>q5i^^sC9(7{+@;#M$Cuh2UYw{fFR*PYybH?2M9=`Z7_x@Hryb"
    b"jU&&+H?EZNa$^36;2T~iYSUbWZ(K8K*~A+#(al2eEoxYZI4>%Dh>p-B#i6(b2GWU}AWp_^+{cbSCqzd?VTRO+u@^&kK~SVpgvYciMR?*2u5)wB-PyOZf"
    b"qKOVJ2y{_x;rrnC&O$AHgI12SL=%NF2>qLrCyA+3r%oQy%#3q!l$*c5<;+{v7zZ(V?$>{XTxB_V8dX;WW!{`V#8v?V#8)bG`cW^GomA61Fo>eFuU-FEk"
    b"@YI2pf;SAmVZvS3}^`Yi#Ij=xi8l7;G49m~5DASZr8qSZvsA;Lhpg7ajb<XbqbSFJWebzQV!=PF^@UUHC#t4Z#LZjx%K8X<K+i7WT}dg)S`I5NzP&g_F"
    b"}@7dFnq1-IzJL*N1C&MS9LKOVXm8@ThTyOPIFn_iefA=toU$D0y@4Lo*C<b`Pzq9NjJVMij^u-UNL5M9Qi16cI;i(Vi^N5nyK=`EDwg+0B{kQdIqh1+-"
    b"G;alj+3$tpWFfV+43#~coJ{x%5c>Nao^TPGFP@)&c_d=6iI02)LT!@B<eZvqyP=xc+p)AIaMX$0LL{{g#xCo<Zu`lQCR5Q%=#lW)g7=~b9?w9T+MC^+R"
    b"zvy!oS~!st#Kr-v7nmZvWCox`7ZidbJm;aKxKjjoF`d!EDIJ0$xQ^+O7GqR2bBb`QsO$^B<C@$meN%`ig7O}MBHSt+)WRNIsPPM<aM4RGTu5u`q2`phC"
    b"Kt}6MOU@xsuoVlh3g<h6vnr-(C-%xriJlHpd$pQq`z8d`b!r$j)f2u?iA)O<6(su6y}BEgIXy53rAE43iDvm{ueH(g|~b$axVI-MSr#EuNM8)+T0)}=-"
    b"S*Mc4!E8;|4JXh-D$zjT@w^TG*xwZ^gnuU04JQiy(T)idZ2s-{NfhinDEu)_uj<HkK=K8HC^14cGnE`8L>XaDd5flLIWiEe=2=2EY8q-LdJGHe>fj`zM"
    b"k_V8G}=8~}BHqv>zP^NoJL>5Mj=(MF9A!8hUsXy%)KXfx1n6w;0IxzRQ^UC^cr+9;J9w`)8@zC|tB^gbIkU=!Zic=vaS{(jT(Y}Ce$vAoM9V8My#b2d)"
    b"dP2gwanGHcGgA>u+Y<&M4ciXO<2(@w3(`+1X8+&>a3fOcqn@(mE9}2-Y9v$X2VLb%jHs5%3Eh^!rYuR)yA^2AK#yg@{3Bk9<Hv%g}lQtd7rbF2{YhqC2"
    b"8#jZechi?d#o-$vn$GLN=ey}fLhy}v4W{`<`P}p%8yE1#xwp|vLhy}qpqy;nJ0bYSIp{Yw{YHrRhHp3o-?$Hy)Qzq}@HGVYL2t3?EjBvq9^40t>&9uk="
    b"_ocG#YTmV(YPS^#<QZ2AhL?!TQ;&3Pn_-{1mAccL@B~d<{R$=-{Hn*v~eJY;M?RIAt^N9FsCm>d|TWCexyx*5F#!J&*H}D-?$eyUBO0m*{CiX-%<#^(N"
    b"gFILg(e%<XiMP8}mO5b-q!hP+0cn@SC?_)Qq;jY5N-=z($kas3{vCKnMe86%hyB9NvH$%E`tDuxarIRh1o?{hp1t8D^u&hpa_8jl=n!NYaH)f+QAq4Ua"
    b"bbK0TUIIP{T_+oKuDLmNSIv}{C=@Cm`as`Ps`+(+Q)!m<z9FQwmyM;IP$dW7lGmPat~hv|vr2*u!G@$N7tL!Ka_cUQc-;@uVRu6TFFyDQ$EF}{n&kMs!"
    b"3BP@@w-HRC5g=-bb5sdv^bO0d>dl3&tvKN{L(!F|7x|eax>XSsvAkOJtKFR8ntey)618EqPxZBk{S1at*JQvDENYB+gSMyx0pWvx`d9LQUn&)cXSMyxW"
    b"b9K+vJ(sb?knGjHukN{eJ+W9zdamv>?4HY*<JEnJ-Dha*@xo{c=`%!+$k*_F5i$zt`x?Hl;rklCui^V5goL!@2?CExX-VtGux<?N##olL=1*%r0R*DPS"
    b"xL!hJ)G9VX+1=7Kw7d}vRm>*oQEZSdef&jeR|WUH+_1`TCse3%cn=A97#z!38W>xqvahL_PmyNw7jF`9WC!@c}L4TG7freTh{iDwk>PhvbObM8#CY5hi"
    b"!e>z9R#q*X}1=Zb{z}T0+R>aePPHHieRqvpoh)S80@;fH6%1$#bJ>Do+gFl03H)sn7Nm*}j5@qO|1pIMf7oM$&R~_ADoaPpp-YepPZDdx@MqOZF@$rjM"
    b"Bta(WzN`?4K5dzS23>>slIL$-g&_7Ayumf~3q`sd<Vif1XFrFfR&y%f(<Jc~U;wr9x2vsBMgJxldo!~$~liB+Fi^@&x_QawxcEcOZ6J|S11n7lwnE#Lv"
    b"T)%VhTFU|MTsLux=$haRuR<|~{N<Y{eWP5`{6lAmlBv;s$TbEmDH5siSAH*Qzpg^(}5+$T;h5bObA2`fGChQk-xOKQy*rHFjF1K#CN^D?CAlWL7kO%E0"
    b"+XG~KfILJvMssU-Yj^8#tM7gIM&uOo@Qn=L$ncF!-^lchOy9`#jo9|HZ9h++)%00mF(7%8`2X`k88Shokjt&2BWMOxx2$CAl0U&v2wB`(-CEt++}hmgT"
    b"}V6R<y|cAVjVKYyI9`E@-DV_vAv7!U2N|{4kB;w!uFnR?+1v;+q>A_#r7_?cd@;TeE=BlBJB69Tu4cni+54f4T`!!5yg?2fS7TsXpAjgcp~KVXfiU_lC"
    b"9ZprQVi&KpX0<I7LWmRFT#xI3>Vviqfs!t;4N@qv5AVdbH)ywnvlWDfGY+7sw&cQ<NMHt}A47YjbP2JWr|MFs3ueN{_bOD(Zu;I16PUIhx~ss1>q8J|("
    b"n%B;{@0#nxSH-Nn`|t`TxtetERz(P(#ZX_u1nj`hW{J`@&?CLbio5z@ENd<%j?aYIG9#FpIZTWG$8=38jKh3;FhT^HMRv0WG2b+KI+oCQeBcgv%XmF`>"
    b"U9v@vFY5DEZsH<go{NY=M1_?>;6q2KjdT^?uw7hTGF})0rKYYu>w>*5y!?$dUmKO=>Ted|PNAog0K6C(`bXIb->G7w>#{m#hkV`tLOpot4UL41Z<G5rA"
    b"lJd)1w5&zT<1dfDJpQs4If55QaFG+F<>~jL5*=!c@}f)y*CbRW<!#Hwwp?t>#kO2*%Q7iQ%X|Fo@ui%~_W0Z5??a?<{E7=Q3#)__O>@*1T49*VO3Qc4c"
    b"gqjUPs>lsFUxPsd;IM2v&VP5uG!<O)mP$n0C8Dqd5>=^uIlqueZI<IR$Fnk6<1qvwG~%eakUj!TX9IvSUi65`0{z;Fd;pD@%Tm9u1w2&{NnK)qpM@Im<"
    b"*EgRZ_Hi{Oa**6XuiQs~*34e9ZQc9>02goPrR4miPG0<2yQ6N9XG3T-DVpCVNPa-<qHx?W+<HLRx-$gk^b;Z~Lvb-)j4ft|cp_3~9gB_8XET*nX?+w+a"
    b"K+PX7?n@*ZE!ysDYk?(wnIkwS~~4;9y5Ncx{TWE&lkt0QuCM6TmNj>97i%TLQMkFYGiWgr=4DrR~}`nNjiKgD_=B#V;r;5{fomhYB76y>!1wEXf2;*^f"
    b"XVn4_wYDsxP!;l<-2t!Ev|BAaVWVd{`{O}0V^3(FxeB5+M%G+|QEw^H%hqPwea;q)3+H$Kcx7u>+w&vJ!t1Y+gc@R*KV9nfz2c_mTE%b&<E=v_5!9EGm"
    b"hot5-ZSznAyA)|wT7G(j<q?+Uw@0AnG{@hjJ>DFDo8xbjk`6h=Q7Nw_-m(a)%yc7Qj<V?yWKp%j8_u^Fv#B|az-~z1Y)Hy$eK)P|kd#-uZfe&}?OJ##<"
    b"n##B^2;L#yB6MTbL4G~yv>of;oL`Z1V`ScUfqb-p#oc;KCKbA3pp)6J;L$`+w$}|u<%HqJdU=IyxFEk-PEX?8g)BtE|I;E!}31)1L+dt1K;%s+avg9ZL"
    b"`fb+q!SoHrs5o%`vyxW}9uc*=Cz<w%KNz)^xMYHrs6LK6%@0v&}{qQk5LRHrv#qn{Bq)X4~+|51+hkHZI>I_~f;qn-+8%KKbdBpFa7S+ut77A4KyZMjk"
    b"}Yh%-Enr{>|Pp-x~g`*57#j=SXXL;a3>Tw=U1xuCYdvoNtxuE49{s8FWBqcEYMo)DZcnV^;r`Ntyk2+#<p2!jY!2r>8&e%ye0*F)k>vaW;4LBBz^L9IR"
    b"H-6p^oxEG8UbQhEscL*z$!J+`2K$jkZO8`S)OKUy3d`TAY2B3o{mrvln5v@O5K3s`0@teyp1hC(@{Qkz}U&L15xcvIY<*zp`zrJz#>y68=-{A858<&6m"
    b"bGZESJubh!xcvOd<&PJaukx%utIDg^s;a2=rUIr;bg2fZy*!QuUL73m`|X;~nCPJ7C}Ov7KW)cq&w08!`zE^-`v9A+?an6hIOa1B_3ZGh_Y60B)@w!#?"
    b"pVp4hNqWIC0g&8MzQS}A9>ar=8&rwOjTL$7ZoL|A=_A~E8ju#+v8Za#KJQCbjHse9X4FPO^e4gc}zIAGcoyNx2ojAMrMadoY<LARwjxS<|#$ERR_eyt?"
    b"Go*8rAs(Et_>ZJ!$-M)A-!#lg6hAbUL-ET=o_PBp*7R+Ema+3qxAL&s<PKwImCX?t-tV;7~5i?a^>7#Ig%rNMXDxuwUAVg<+}?sJ=n``~va!3&bCQ`0("
    b"~H-*zTge+9L%5MnMkdkcYOjlF`FSiootBTb<qY1<VlQlTOhDpH{$6@oWRh(ge1aY|Ib0s>S(fV9}Y!{F1wahFd9pSeifWp_qWycF%QXaJOB$^b(_fsHK"
    b"Gp@JVpbF0wT6d;g-mR6u@3;vRVa;8;PaFG^ZphDE75Kk?HQVV^K##6xu%B(QDTKiiH^FF9P+DHX=M-1CQ_YnVRRt2=S(EAiP>v*K>!42ZQEGSR~uVt7#"
    b"K=;hJg1#u|ONDtHS~!K8Q|N~(?#POFqM{a6yb=|4sN#35OyQ__Av9bn-iJyTROx~$fyYYpp;BooUWSSzQM;s~+-Q$fsJ9B!P(jryp27;hQ1K8}LI=zTd"
    b"}wY|Mjy?LN`0x+m+H*0%5FphDlWh32!u*f0SqdtNX6e@!LGF$n9%poTB!6nwK;Az;CvW&T=*3#pkmZleD)P5U4^C92&i;7D*sG}gu(AG2ETnW`1!@)L*"
    b"5q#Mdk=#j92u6iep_JzG8f<yNA*aThAN;I+;o*!;D85e8py1Wo(@Q`#eOru}aKLRlL%_sDfAemkQd$#7h|b>jmPk7l;pe5AnZwh;%KLu0@TyGDxXOSK`"
    b"~1(00XP-LQF?+6j$6A1cg^;I)c!qgQE=G>t%Y!v)QZ#hb>@;P(YppduRNJ;*z1NyE3?2t74Alm^h)fEOEpOT#i%y={z4s<jPEv=K&XFe^8bUtUN)41NW"
    b"_hyBOUZ1g3KzNFEYsH8T$zRk&l%;#x@e;amW10_)xZK^4a-JV>2Lwf<lXE#*NMnpFRDh(HjvZ99Bh~73TNTY%@DoCS(G~zN};e3$%4vinxu@QKQVUWTo"
    b"M)+nLrd`7))8NJ$-ql9PwPDFMTriD5YeRjx34OSHW)R>!ZFpMR;s$}J<6ah+J`g`wijOq9Ns2f}66FnKqCrdCm_CF)r(_gr^d*hHq~ZB&%n569(Ktyuq"
    b"fp1u*%^g8!OxCP)6r=<I?a>SpU%ca^#ekuL+R)=oj^rLr|DFhPNnJSG@ZCaN2lq;BRZy1N2mD!_F?temzvYjYCCFeXDI3nMV+pt7hr#^ppJ6e(QZ5HZA"
    b"ZWDD7ZJZpFgR6n0_#GqKTcrL8p`HAW9vNM8~1no7yWEjvt~kD0QL(o!LGeOQsVP_=@iH8??LAQlI)SI6rreiqlbXI>S@PyU;OII^O<HxUb_A?92e_^gf"
    b"-+)tM*OaRhe!fSrM=Gf;I5l8$cN>4!SLKju55YC8`WB%k{reAn^dcj{UQn0}5jnI{Y6)2VPBM?nWg><nHVs;2|Cb|#Q@MzD?o)Tw%%0RD~ck56<TE}ui"
    b";66g$Q9fv^2AJFNvKB#?JeQ<szWYB$e#<wT1&pX;03-G^BRv(TYqv0LXhq7<*_Hlg!2mHYPADI6)m%nZ#A5dEwpKdP1crp0m_vHoM*B5GEUu?ZZ{eIE&"
    b"`-R5u7e2mU;P-y<-RlK(^9{QHNpQnn!$9M@dve>{0`r#!F8F~TU;zCMpuZd0rZ8kN-hhFLH}K*Oy3(852G0hzhTI)!X@jOQP}QCUH}{51@5Z><gByIZ+"
    b"~o$kxl5dT11M(@ej9Yd11J5>clQ_MU0<a4b>rSV*eCNX{f(u^oim;@10MvOe{vak@1HO@*gDRHL3D0lTnrS$L61K0DGUtIn-ZrS&^^lHpj{47;z8X0Ns"
    b"hyTV}uM8$bo7wuv7;u&rOrF;mi(a18)J%a?pNn!ki6U0o?Imgc#VggJI&P&NG7f<<wYbpEGI<TK9kk9C#oGrp&<Se>3U%1*Y?ji6vUWI3WgO${>(8&`$"
    b"@=e&9JAj4lJqco4)Nc>M=qyumm#=l}*f>tL`M*ga!vUh_DgJUgH}M`jk!K!qKQJp*U|peq;*Km#j!;OHOt`3G+PL7aXpT^c+bSe~)YY<hO%eJ~!8JOcQ"
    b"ge=?B)(`caJ4#2%ZS1>TN2lml`+ZjwL9E9Kp5xKE-0bF44(C+vF$tiL3@!-mgQ4_cQMCqMic$3K6M6sEeOOt_WW<3ee>3I7lPM1kzCrJciLeEnKuL4bc"
    b"g85GLoXISYN$7ksWX+;O0wNrj-b5RowB(zprwB(ONIvo6O`Le7kwC!Fb1e*BH((D(4_8j(oW#o}8uFw`-l#qQ#L)p2GiiPkU3n7zenR&gil#Oh%Wm=>-"
    b"X40Mz}RF!o3yBjSAC*CPhw)T$?pTE<D8o)N|T{&(q<;wQVb*z`aG*{UIec1iR4p+Tcv$WygidZ*km&F#OX7MZcm20iSLJW88~nB;P4I3pQ*2tfp6kSpE"
    b"QU`gSat$zVRe!5R(QmX%IK750cLe2e6ij&NWTsfG_<6*ykHpPpg<r(4UNr6PLg|uB2~L`!M}HY`jYoJ8$A+3c)u{1lBT9)g~=v;#Us=m){`tshxP%CoZ"
    b"T-o0&M*Cu8WO;Y=osOa{^k1UFIqC%&nP_CN7ZO-z7jsv!B)mmg636z2KStR@lfiSJ=DFK#l-PGa73>oR)-_JQdki=V(g=ssjI_T^&KU7)ZFLt+8Cd}Z}"
    b"1jE{}+ccCmU8sfqWwitxJV)`)ikj1pig)d`adMq3oH=&O|4<{b3jSv)uEJm|jjLBc&d<w(*!o4h-?qXnG49tso+6R|Eq46`KL*wH$tYGy};>@c0K=LUJ"
    b"6_2NFVel>p7&6J=Y^*ODzkJg8kn*6@49p94bulons(%u6`W?ilFgIAaLEN;9oEZx}b}<|;hT{(gpWSeM;;&l-+!ju|MbLcFDJ<OgANW0#J#P^I%fh|8u"
    b"&fu}yoGuF9rB*tc%0C(3zK^>)-Dv`#hmA_&^_Nc8y=h0^}}*+&@qb<_U7%^CvVSgIB4lX7K7_za9s?pVJ2UQ_6^h?7jNZT1D9`b`Mfv!l0{##aQQ4;{9"
    b"h@1zELqT-4=@V!p*-JVHYFp!qi`MC|?14=y`674rO8flNAWTH*O0PZxN!q+4}Ng>tW%UL9l26jJk^sWznH5I+R6+vglBje(Wz;J>Q0jW&rGUZF3_02aA"
    b"z-;bmHA=8L{$(U*LOsOK9mifR4}_tRqX&q7gObR&yyWHCf9=KVZjdLG?7Ob-<g3{DTSNiwn-u{T!bX132pZ{N&q+eGd*oyVs0_~7XI1|58n$_R6F<D=O"
    b"08=HP(<Nn-)?=~9zMuXo_avPu4rpx$>(DMzaK7P?nZ?WkuHWO4g&aMq4x3Nt(UX4u*Zx_P@oP)s2kLY>6aSjIm5Pai4h{<fa2Qpw0W#HQegD3bv9B(sE"
    b"XQK;z1?P!LG_ZQ+9H6LgI)zQAu+h;s$n3_0wyUuvKyCViO@FY_4@hVA`^>z7kAg5Y5#P84dV!7oyUEA2@yu@2g-!Tp(*bNcfK3!=qi6pJm(K{Y9)YsM#"
    b"ccvan`Xah_9WDTl&^>dDPIwM<M6cjO^e?c%NxaEqd0trl!uDv@J~{nLvi)A^AM2jTs`jI%>?*OkZEH@Z<_d~iEng<4Lh@$54wrJZ(P6|P5J|pZ=aAn7("
    b"DY8XxJM~VWUoO)ai}uF9hFswI~VEme`GH1h{uL`oTs&*!Xxh@v2R8-lzuKuoZ@O*vjq2$M^5?@f4<kLA!1|K$}LqX~Y{h(B5VXlia=Jo~7TeOUC+=d%k"
    b"39FS+MSrdDp|I&rT{##-9-I`OYdO4u0uh0o|$GX8oa<I5WvU*E|16J(Qy_guzCuk5+9=Q2uq$-G`Nub0g0CG&bo(p-`>SN2@Ra~1E)sQhJA{wng^=DE6"
    b"xJhwc}B~SBW;@2N$;@2A!Z){MWTQ=^Jjk~Hmca?sw($B`>F4>w(w&pS(cU9@<D*bF+?lNK4B_VeipSw()bxGJ<#_28zo6BhZWxVcc^4!g*XWZ^;KE2<g"
    b";maEhFW2rJb?>NqN8LN>-cdIUYUKVha(_w7T?YCtDcDO2_A=miNx@!Hu$O_qYZw(D)(7MF*RVc}a>A;T?!F_Lxyu|~*YF(;=PfY8L%`=Z4&IUmVZX(}m"
    b"oFT=S@W!Ql5>~j+%>Ir)0!ZEbIIRa@;8^E#LM(v*EGIwNby?EGg-c!<yn?zG2hoEKX*ytTv9lf6wW1ub1lze0<g=N<F!1?@+`}HS)OHk7Bhlf+p}!X@_"
    b"PilTYX~RBH#^M%RoD4h9)ihF0C#DZJ&_s6S723mdMExIVTv->r}ecz_u)1mZi(~23(5lyDYo(@QIRV>0$YZESHnza<W`bmX&yh&7C2W<zlnkM3#%q_5;"
    b"~|;Kb3hL>&<B-^ISmyUUA9=bT78V58K#M7z(*RCr*3N_lsmRXs6(pOswQ$&Ht7``NaCV)5CwpJjBij82x($uc@wM&|_QL6hX&W!$}s=3SUR4?IWS-L2k"
    b"*tv=i8|04A+wcxw3y=U9|3G8R-*xY>=-FMM_7t*m=I`%~R^N{2olH4ZY%R`cTNOBKJZd-b`rDt1uwxu5iAluTjyiOiIr6F%2uao6<4iu1O?DF&}O`no<"
    b"K$fw~GIm+U?qu%Ew()EmKe)h2;g_dRY5A1?81HU*sr_&9?v_8qhcg@`3$m>{+q$#!TMlB7o!^qTZ^6WWdHWW&Z(;iuWDfH7Eo^!EEl+PMz`T76&TJ{pY"
    b"%wPwQr1Mo#CBb5*Tr^SY}dthT_o*_q+Pj$P8{Wnq+M}Ni<|<adwV0@CD%Q^<GTq2{~pra@*dyWEHBbsTHWKz$eLsj#$EQ^<IBjJZ4haBk1r!@+Cdn1%X"
    b"@qo*;2j!>hbGAa6G<kx!9JAZMoQ%%}9u}yvKJ|o2d!2Tm(`=-RJKJUL3)T^Vy1wte^ypyF|MTx{Pd*k^K$hesG}ihZ%P%b{YCl#$AeChF;#T$lDcpyCS"
    b"C}WRcBuh?HWN(U-R?@^(c=R_cO|)ABO<<G@PJ0g#a`@^)evNXt7DLq@j9$QIjgvHcbq*<$-OJ7Sj4fNqy%?~?H+OQ~}hoUdZKM7Va3;2Z`S*|Mb1msxU"
    b"UWM6c<w7QVh2i-1x{w=z_f1%su(XE+|%f)fII4&1kuB-=Ae%&`~%PqFtV#_u4BGU4{*?qV!>10Rb>WFMEM!0qfb?Im4s8r{uROhHv^>gVE$S{AAP8L+F"
    b"j>Xln*kp}aT!f)aW?gz%TCqA0t*Vooy%8zJE<K#3hi|UkBS;T_aP88=zsI$&H?G}Z<iej^yIi;$c(u*eL%dbFaL3>3_*-xE&78D8nd+0NKADr8)_Ez_c"
    b"`4O-Db;x?)p;qk`ed3<#yP0fe6_XtWE^>GJ8Yd?wfc5-zF8HNtIa3V<er;Pruk%?cWNR@h<15&iTv)9F{y3sJ{cLh>P)lRPgY%tdB@y8MYPv1M0<H7+W"
    b"kf1d_3_$8Fz_uN89RXTODnyqiuDxt<!fpCBkL!s<X??R0+#2#V!%<T$JiulsbK<QhC)mrPVp5b^1=#rR8U`nJkfV>g527a_YWQ$5}I5BK^g8suo?<qN`"
    b"f8nJ!`3<<7nG?K{0$c1d*K>CLiVf0AV{Z!EiPy2P{Xw5d5aN7!aNHB%-OyT3?0+fJM9wAoH&b&wuGBH4D@vP81&v^ih2*-o3Y%3GENx1BcUpR_Et>HL!"
    b">Y}y=Kn`3KpY;BIM&9POw2Pp+wPL5^?b+5d5<;5#EL3DGDXmgIJ*bn@=)Vo)HQ|$RqQtb7OV)qxX+?glMx#I0$t0$kdGf$eMYCHU@qpHMEHkBv*x}3UK"
    b"eo{=U8#i_1c92$e<EC!hnpfVva%YA&XNI@#l?%DH?lbRRxpTssv}<!NXwwRATER`NxTzIO8zE)Wtu4+O6FY)mmsWRXf+XyVUzb)t$*~W=?v>yCdif#0?"
    b"k`@sEmT4&q!hX>wAn&Mm5?0M7TTOG)@-587TRo~W)~$ncTsXoTWGU|wk3IQ3vEk!*cRHfb4@#n6eE_rw}m!mn>1T!bGAvdg*IoKG-sQbj}*g2e%?6=+b"
    b"ee@ZH}bPk+j7~`eSMz=JG+FSNNX?;X0yo58aXvXL}tz`Eh1=SwkMSD$d2zr+564O&^RFIu_m)j1}M%E)~cWVif!nj1zVf{1So^b`svPfHppfeON*$!uk"
    b"zjzkP?;Z{HyH`!|UF@dt_h`5R(ij^H7ru!*}9Fel7z@S7kuacH8*4}+~HM<ecO=<;EDA+vN5T_fgYuBeBBj*}mW7z-hh$2y672n{?;45G6<<L|~ZjZ68"
    b"Vj}xyi&ds%MYF~F?{iOC!a)=kTuLtL(GkBb-`PcD&99P8S>5kBLJk!dxZO_E*$8+MnmZIkRv4E^B+ASIy&V*GpSGzuwM%9BKXEyzrX#1SO_ziSl)!}-j"
    b")ORHAA1U=6k>674_uo&cUp`an&(D<l<uj%J{L?A*^DCu3m_GYHQ|i-dmdyr;pKI1DXV;`R&S`LFqacITvCN<RetYrz`Ni+A7r)>CK7N0{`2BBW(?9(Fe"
    b")0R`#qU>II)py6a-dSQl${b@NL;6ZTo}CzlSiEaUKq5shr<wNVh_CdmqhxM1N<gBRmdr-wOeptJD<Ba5eR>k#%;k*<@D|1Djn1&ZP`NCQs`R>oy$iKeO"
    b"P_ScG#~1kFBN3axV`pR3~8<`WOw<LNB91TJS0rSgpc{Sx{-6V_nGU_@ngsQ2R_!_&s!=Ecx6Z)yEmq8jl4gq!7X_L~jcLox<2w=y<ddodEr#%=wV~?1l"
    b"+g@Xwazj4gI!pwi+i3{YBn1s9F;mkX7qFdnfC4Aee^epP_!b2gF@IX$@$XK`AxcAL|Ywbv^BP^G?9>Pw}*RDz%tkBVklC0<hLf}CYsafv#+xZ(<}Xmu4"
    b"AXhoZ=^gflbr!x3ds>)66yD|&FKCnMV)jPF6oEye)1E>Cl+6UN&Q~yHkU*Dtl$2X{bfPFaicWR$R`Ws-MJoE3={&;21@1L3T83%#=pVU6UJ~P{f)9ir#"
    b"aS}QMx8fYEAhVh&l^htFCzT4~MB6$Y=YjpHAWp2URFFyqsZ@|VeSZB+pAVtWD}%?@#;Eiv+7=ZTK*clf^w^5ePE(>XN@+q=d~}s)TtzRbxZLj?`XKovs"
    b";7c9I+TVX-+*lzoK2&GIJs4Opiw~@6{Jx?oXe{E-=MJXMEYn4r~+vFPFZaXPrr-qL+!(w)0cc?(+Ajxiic=vz$}eub;G1qQ*VGPjqr41P-+ZHPA_ecqI"
    b"XJtFntj9v-S^}<f$bMr&fcwcJioNcVj$ij7KWlA9?k``8zm2&xO9E(U+)FJ0r9Ko~cPUCU`XT7ZvD_<ofOR`F+rRbSqN6Hdv334Eq$}lsJVO9ZI7^Y50"
    b"O0uB3)-+Q2s&<VM5w+X(R9Y4$0?UE=9&M0C||8<nQftEkjAw3|k_rjgyOZI!yWT>Aj~D0bME9YC@Zq3zV1PGq(dgy}?NJ5)tyDC!JFJ-fQnNw`n0eX`I"
    b"KaqaXko$Ax6KAi|_hnDF0aymp+hmq(-g%XYOOV)ize$+}h=8n6jV+D44nvR#I!#;FuKbG_Y;%5WuHx^%~yXkmjK2q-k?8D#_0O{1G&dAi8D?_<76emZ;"
    b">8LmzfVfkoI>S@Pj_XVb>G)YXz0cSD`~1cMp85CrjRSx-b}Cn=AL_8ao!CXkNb4v&H^lGCRP_b%^V{s75I;!%h0e`HhJOIWPjY=;1*pLd@$*j>1b{N=P"
    b"zIg)*NHrIMzy|NH;Y3pv*a^3;XVI8I6qglxvI^*p&9kfqyXw<XAaVP>U~}^&dQDt<SWS!jSmh?KAk}iH&Dd~A%?*?c<0)uFbMcF&Axf{*=_Ytod3G>>H"
    b"{tV5#HJKHC*@x5>0nFFxCcr;+-nr?DyqPh7WdqGTonq_P>Jtrgb+{dwwNu-!Hn~OzruVq<z2gv;T_tvw`zs`VCse&G}P~lM_`ObhIC^KmP<Xe<o@FmH0"
    b"PPJ2XBV_%mI5d*y7uKG}c%$pxYC4UnRH0s#CzSH*mpdlmqDfOg{y9e7&qsQ~OT`zy=)uk!)egX;rJ7{n(BhUxpH0G<_-wg%?N07|@P2K3j=0RG8~YEB8"
    b"~sWC1LTJk{A959N5#9ep7`2Lz6z>#@x&*=f2m#cbC4`4T*8ZCY>k_?*tU^p4H{eg}1Wo7_~I<u7r>gvFWb7!0{uSo&rm3y9Vobovz0K}iO!7>b#*^j9J"
    b"Ob_5zVV4HZ)_WEJg?a3_aR$A`Jpq6XR6?+&!6fIK{RihS68~`iR5*<78~bM~O=vo;p7-`lV=wW~G<%)~q051G^8x$wTQ{{mh(8aTV8_k*Q;z0`o-<H{2"
    b"cgLUPB?Iw-kI*<{JU%HQJ9GW%u~GSesF$(b4;i^@jVbf82l6LH~T$q7#uN}<}4ox(+{f;SAO!~<88n+pP1$oJ8Ckeb)p<kTK7cvxp98o6Zj{fs~Nl|gV"
    b"$v6nix|P1&FmEZ<3#rKNIAG^FxHw1}7HP#6F+s$~VNnU#ar>4GJ54cM?*V_--cp(4?i@{Jxp<$%qd~j)659#wJwWojIR>avxvNeS9li3u{nKD)mPWec*"
    b"g9=nJ(^Ic^J;X)>W@V!}^IoI9I7ls%V5-F*W4yq+hp|7%Kpif~YLsY%_P)ZNM4{I9IONgGI-pIufFZxGKOALK;InkeN{mk~z)G}Qy@)}$&=sM<e~T)%x"
    b"Ux&Hc0uFtp5H{KQ&-?s^U-rJMV2fF7(gbnVz`s<ZfAGV&#fG1(%nVh7Rm^6rqbMj89UtcNp`8L^&c`FQ`6Dn_Rvs!#JoBnU${PKeHUy1bbq0xjEqv;}`"
    b"u;B6*AkIe)eRjjSc6l~P`RodpFwpPm^8xH3hA}}GP3<FdKD#j$fN^y(t}a^MVqE=5n&1Bnmp@)yet&WKzoyEsFD{?mI2*G?KeFVr8;~-?=VJI=@Og{S!"
    b"y-cXksu$Up0hERbkUL*VZx8x`0U2n@Ww8N#YMwjjED>U^dl|)ej)kmh2+ogA^G`6@_BFXNdB+M@HqhfXk5CB4qy>HTsU0rJox>U2j6c{_CWFk5Lqr4v0"
    b"f?g=PLz1-+<%^Q7rV`Mc9Ag3w~z5=OI3`--F9@Td=tc_wb^RSUCI^v!w6D_w$wb9tIzz9HVQY5`WP6?eC-UO?O{jG(KEDCt~z_()gSRkKvkTe)(;td%k"
    b"f;^c&0MF(}cC5pmIPd?(30-*|NN8;gEpnOsI+HT}k--}uOH&o|x?+V#TDTeut-UhIVnX`x~-{74_E?fWaWJ%Bxx0sr=b;aw=(3y0*w!Su&Kd|-MA<i7^"
    b"u^9>9+n>`0Sn?7O#?{3(huet2`#yMbnHe>Q;+Rnzoxv?rY0mzNU{hc)SeB(X{rEFr5n@(ZVDQwKmjf%bTsBb3VZM<6>=fy_`d$QWYJEKl-@>p(0@r}o8"
    b"qeO4If=!y*jq1Gdw{I-cjl#UiU4197htTISF|uzw9h*qxMkU@j#Wo$lrUTe?05^jVjSsDj=KG_(^?#JX-(MO0-=?g0m0@^$*Bd?zKH)45j~=`6ud&!Q_"
    b"&wh^Jnekb&NuCR<8Ir`Ro^&LzGkb3vghHT3v6_OjUKzv1vagF)4De)G&UZVO{8dp_iQ}=ccOaOdY=84MD>JpfaGb@n>M|1)$Qr3$w2ai0yaq$SW_DTTh"
    b"E1~25i)TjemC&8Mt%QkIx+Su=QLx;mFODnoZbguM<aNH!2N{c;o%u2B8@DH{<?>$=jxoqWx~#?{<Y}CenOOPv2hY=_$-3c?POPpf3^VlV(a_;1bEZPT="
    b"as@2@xfKEL7j<sXCJi(7vmzh7_oy`a8G{Egp_H~e0ZUV!|@?*-`v$Zz~Ue<vk<drL`gNzrcM+e@h65-PZaZ!cqJm+;Reuy+|dyG%TNnRxmVEx1fgdzqT"
    b"{GBxcb0(4cMUiIl2RJ#NWev^!Td`U*%-jdOqfZjW5C&uU<8Fjl%mUo#f?-B>Pns?NM)tivNVYo{W_Y%at498s}e3vQnE}@`HDCp|-1Tn?zPZ~1c(YMmj"
    b"k1uKHJ&w;!@Zb{1y~J@Z19+D>?j??U4Qrj5xGn*qOPuc#Ke)sXE>m7!M)t1ZSxiEG8R5H3S$mnX_A+JdB_{MrKrcM++Y##fW&(P*dY0)~re_gFxTa@ue"
    b"eKJ{wU;r$%fz*pXx}B;_XF@=MBlTB=3b(?muT)~(C{A!-n-Se|GxvgH#NMNv=C7iBFX{|@a`h_ZZ%Kc_mj>G+lw)u#C2JW*+nU`i&C7G<+CW!iH4s{c3"
    b"I>vi~MDgzq8bQcIr*G?Vr?kXU%yyPLX?2eDA`9)Y-I{S)k}FLZ6*<lbv*PBIl5NBKPetr<)g;_g#n;WwD|xteb7`C(52}@7eaAO^$h1u+JvPJPGr%_}_"
    b"`UXD8ZZC)#B3zY~BDDSj^!FI<#u>DiW^yHBb6l)6ZK7m4p8@rLG4ZoNO4XkNhHcWoQbw(*m7FWbhmh*1_XI_dYalWVe*YqH30Hmz-*QWH}o-h6!7w6=N"
    b"r7N$tNiTUyriJym~@GaQ7v#mQjt>#4f^Rh(<8f8JFld|szDdzhRQ_O!4xzB$Wa=*TV+}H0Q_d@j|*`LV0P`yaD$!%ZAz2${POfdOE?*Djld7*lb?<AVy"
    b"B${G!+akwOoJ?07&4mxL*#nV6@*>|wq`Y{1vA}ZDQaX+ovA}W|7qLL|3L-s%NVyZ}O7ZxP;Kk`P#pyGp=9B4C%>Ieah|P<X+lv2GT6wYgE5D_c7n>L6G"
    b"P|W{15(Uhq+EQrxLib$mN82q(j%;c*?R<$auZ(`+plR0f$hcSMapfzLJ&wndXaM5ZxIeGA~nS+a#9g=f%z?=ydb?u`5#LtFN$x?xf9BJ1mCPnM95Dd1?"
    b"heAPKz@KBAxC@D=J9uo3-T@TdrV5HYp;~BlzTHbBdE?iV3NUi$fG4onk_2i3_A?y-$Am<Q<VsoA@hi?-6|RzmrP-3ERJ?l0UG0{{q{$e<*CfzQFeLSJ+"
    b"<s_=fHMMf~`N?S<#XkF)r(5bq1N7oHdT`bZ)#QvR7le!nG=_ZO3}3-MM*-s;F}7Dq69;d#MnTWc*QgtfI+TdRNwu)RRO;I#U7wY63u-g+Q4$K2|eTZMS"
    b"*Ni?gbU4?ihNRa*_w<g3}o#s}Z=2q3QtJB<G>Eo|InLgfMgyEZ4F5Omzc&mD~86%P6@%aGu{$l#|?v)F?nL-lGUgX{@cbu(`v(<K5oysbmf)vX0%5A6B"
    b"c3N$x)k&<?c3N$x)y15u?X<d-OLZxiSK|2mClkl}i&yRfPSr^<W~BtPmlgDxPp{l1AF2>tRdcRt&Q;C1I%TywWmWP8DMH^)`gjp~Yl~xRRcEg2<Pm;i_"
    b"UjF^&u^H0`-0imH_U$girIVRe+{$GZ<u|1!|dm;n7#P%joJH)Fr*rCvxUAe`~HU6uQ$xzUj(O}!q&t>n^V}DQ`nm0Y12BEz(EShi)uQazLLfFA0~@mZ^"
    b"`2QWs2gP%w4Uxxjb8QD!Q-^Qf&UfpeA#7@>+B9T5}S*^bTsQznIureOQbK=`SW*cO-3&q|K4EIg&Of!Zb(H=0uq0L>K`dqyVZg`2kPwH1Yk1Y2w#gns|"
    b"TlZJJG51_<ddzD=!NVW4a_Po%KDZ&MxEw4MO=!uG=C+PQ5AlRNFSIfk0&6SUr6e4CD;%`voT;Wo$6ruN$$Lz`{0sr@$FW|L-Zw#{bSY_?5VA^>}Ve4mM"
    b"JQ>X|-K_K5}V%wB1LJH6OOl+HCMgaE0^F9;XX49T+w#^q{U)})w{s!2uH^4r>0ru?;u%AB$?3Mm<GJ*3<x}#?o!R{uM=q{%ur-bwuYIrx5M8^*eh3qfX"
    b"@UHdR!+QPO|Dmk@_y(&#|01iuzQgLz@38vgAIR$Gzk}7E|C?C-`aM>^eUH`ee}>iH-(dC2-^c3Le;TV_{~4_Q_y@E4<@Z_r@>f~?_Ri|Vm;F;&{qY@Ep"
    b"T6h^tbYA{R=@uRR{xb||DVn3BiQY)vHI&D%<8xQ(^!3S%72^H@Ba{1zkQF@zrM%nj~}x7`FpJX{2{9krq6CaVD-WD9hbk)>VxUC8x`b_vHD>8K=)J-7o"
    b"_@6%j$#alfj<8q|ui&`VuG8{)p8F(<hxgQ)U}Zv9GK?<u>>|6#F}?52nu?hOVmf#_Cg!8zcyIv-;roTq#xMX7#_7YoBs!zgT^gr`%txKA1kr)sxky2&a"
    b"6q`V`@m=ravV_h$9M^m#Z;Qf-8UZ&sfo+$FAJr=&L6uSWP+MY&OF8gR7wal;|pP;VOgO@n!C02*zp)-eYYETa?F?bxTCaBipObcP}|-wu7zA+$Q-nhtZ"
    b"(vpOM4A*4m8f9douo$AwBrJ<96p<{4%Vlf?{qT>nbn3=t}ToZu!d%}Gne%Nq;<ljrU&msZDQacr?<A?2ZH-9nVe)~qkeF_8nzbD)u9|`w4z%$`Kzj1(P"
    b"!u|P5xL;lg_erGB?PKqCG~`YV>&&L^L^?XTg*ro4N8{;KvyStnqb_&Gtxkf2PT;bm_H+iXj$gE+Id`I!oeI~n=Q`$G2RQ1?mhRNLPS&7K1fzo)b;hzz)"
    b"$3?MouFg~N$AwSPDa2^r`1XD*{Ot`o~yGWZYLRFrzUpBw@wJMqiA=Wo*m7o<MQluWF3?3J6ZSHgIWS?I6x2vRdmp~4Lm7>dOA?W2Ww^yD(gTWACL!MQ}"
    b"44ITr_IbVD*_nbYf6}2mRkbp&E>mANlwBMv8O-6a#<C067>W{2hcS2AbBLgr5Vz6ElzwCZ!BU(*am`XW|E(=WJlUgT8aX`VLIIk97Qy_uLk3VW93mbMg"
    b"az6NVh9YJ)-ePRuW`pI^ZK`pnM%E3n_c0qn2;9Kb$%@KT@|?kxUr^w^L;0QTEAfc^Oi?9aad>{E`X_6697%ja6Yr1Gao9WP+NzkvPrnZ=*uQD5-bekAb"
    b"c8)rkA{m9+VHzp{c)(%{@1Fz5kbQ;X;8T1wd{pHTs&jyan$Ta9O?qvOt_Z$>`cVKEi^YnAg=rjY$d0=x72C6$nKZUtSA}9mxW?+5~?C*i+XAtlls5pb5"
    b"$)L*^Ak2d(=fHXzD8d74d|-|b?D2v3br2pIj9Y_oYv6PJNXJiM?g))%;LDlx3=^jC&cv?^0YV>=8mH<+?U_Ia6Fcgegdb{}wm(VsJsG?vgV$v6n&>`v{"
    b"(UxpL_-Wu!Wk1|YN8=eTJoe3->LT@^dZsl(oF30iG4n?s3z@l(j+J7??={sGUvm`R~;T4fVMU9+e{kMWbWdfa37K%6uX)rpW8<%nzV`u!#hc{Iot7@{3"
    b"h2v|HLCjsBlupCz|v`N1BBBCzS4FK${rucba_{Hw5QrF#&4vBz4FnI5;ukClz?2H%)S9PJEgl8TQSqkMoAP1X%QwL2eGN54&s*7f*ygr|wR?LLbTXDNJ"
    b"5?=BG`4L{#93Lv!jXLdlvg$4D)nm~KyCpWFX-UVXkT7i;7j7fz-A4zSNR&Vh;d0qpaQTX+Zdzm-xye**jc4+8t;_ksQPSAqTV|50Ecy!Z+1uNSaCU%>w"
    b"OMk4(`0PK$!u-{+6e)}G<KVQK9cmezUd%*sB0sHe4*v~Iu|N0)VUthp}`2_aIpU$CQUpe&4D~JBC!2b0K?6*%~e|-Y`<rCN+pTPe03GBB|U?1l!xAhL}"
    b"&re_<IG@{k2llT|U>`Ui^!y#z=TIb@e+TwmXmx%9`}rH`^YhpA`M(1DCw+eV2C&b308aD;*ayVtj!>t+0{ejY%nTqZvKS@50{bM_r$(4*hJNEmz&@xwl"
    b"PZXgEF1<4H{|aE`wLdTBKXG5U=(iL37fpzo8Ds6Tl}X0_W8y+7??L|_eSmBxH>n}={5_xZG04)p5X_;K5#U8_NG(VbP5|4dqeqt2iWHugft<|jXJ#ngg"
    b"$_MzLC|QAk3~t7=8=v^9=x-Uf=`R=Nq>`TyrzVzXSW+0)fp9*Lwr|p!@LMwEYiYpKqj{CysLi`=I-P>FBl}N%NuXc?<7J^V=Uxnm<32=Kl)p|C%%(-kz"
    b"&JN%Ie|-(N}djl1Mm(tLsa`2zMi01xL0>~jESGdzKP$a_{4z&E!sf^T3S@}9{OPhh{kfPEr7%=e&8@9A>N2iVUqV4vMsbAjf(Y0ghzpXc%f_OBPP4};H"
    b"zqXBF*fK7OFqwhX}eV1!K!2b0D_VWwaFE3!fzJUGq0`~h0*k?ED3$DM-XuoN?8wc^mSl-(x;|=VOH(-Ch0sCV3_2kYM!#9d`1N-9**mp0H^Apt))O`W_"
    b"2E{yA_FS%9{{r^wTfThZebMF{*v~)8moMJ_*Yf3;FZuHKmwfr-EnmJR#i;Lm`DVTs*1q%Q3)+|Y2JBn1S+ZNw?DFQ>z09-w0`@KG(=)>M0`>*%o$k=Qq"
    b"Z`;4$@h*#ieA9}2|8NRJGy~=OL|9U2fPG}E_3c)=G?u67cSw27qBmqZ+#F0yu<)sz`iAYM<NVY7e6=i?$w=C(G7E&Dew{oyo8Kiz`oGE&u#eJhR@At-X"
    b"+X?nJ@4%s&|PRU7|*pIKw5*aESz7!<yid+ShdIhIu_N!+n=o123~^zkq$=ecz5?;3d*~%@e8hEXDyZvwL3V4!n#9UemKI&tfj#%Urydxp*(}z{>#PB_4"
    b"P!@5Ky)ml*^v;iF5i_Y&;A)^p``(SD!U@`;&|_cDTb2?<_8f|r=XCFXF6AYCFzm&<owyPqZ8+gql5;eG3~A;wGC;Sv=*A?z%Ol<f_&y}^lPXQ%IESI?j"
    b"t3GBO7h+E|0EFaG!6WDjF5cfYKQ@%LA0dRYOER>YxAWqi0EH;?M2D5p!vpIURIeOuB1@_%4ie5y~i{W)+<loGcFV62>m;p2k51y!b7WK`dzFE{ao2fUO"
    b"sW-by#tEZmTYVN#$^uGoZle0a{@#UoKu=&jix6fJLRc(;eF1#mMLTeS@51(;ZSQAc`)qs90>9aOz1e)dS>QJd{GOHWv)MpT5IzeMo+a<IAmNF|=PpohO"
    b"V76SY)j9=N?BMbcY*pYP;ZXyY}VfFni$!vz1gh2*{r=MV4uwin#~ECZR00$pKasWHlA(cCxo9xma@oF7W>W98au7AV!wF`yibAmDeyj>)?jcyPv626cs"
    b"F-%HZy3pb!S_5b~;WLT*`t=S#T)}E@h#@>^d0Pbudo+KQE_EET>H@Sq(F7=jHL2(<aQcorQn1?K<184;hec*V%TRg@3c~Zx&z5;!9b4DVxDJixy_l!ov"
    b"(?(ZakvzD$bn0ECFRy>Rg*Tx^Rjw&-GuF1F}bj(p1tj5r17l_THs`v52NEl0k%y~ocU|1(E^{!Whk@t1StkMHEj&%e!)FC1;Y?ce0c?_YA{i|0Gx;Led"
    b"Rp6`SMTd^4jksd+#`p%K>5u|dQc2neIiqme2({98YK=p<3#nPKty4ie-#7r@pue<}mzU9Tz9j}WZa50;25d<!Rz{U1k1c3!1kmC7H2(bN1L;&o2glTyv"
    b"1PB`z`I;hZScDCW6K;xQw5SBqUj&StR99T%qPWIIag7Vv34nc%Aof0dvyRTi(YZLCt~i~pxQ<Pc#xVgR!2U@rDva-&wdEFDZn5PS$K_(nEl#zOwm^#B`"
    b"{bQ!Q=Dp3BzB5ZZNx7C_J#3%@{Y(w<gkbw78#x*a#%zTi^yRS2QDIqMI5+@92TjbA`V;}i;H7%5$`GDz{SaP#Wq{EPi8wIU_WUr(R)E=+ibPXR!8A#o2"
    b"^c=sZN`d=m6Lk=QoqOlWeM!Z0aR~eVIw!Nj5bLkE@4^dLTvboe<!Jx$1<u>V&zf242;`Yc`X5c0z#sVa-kmxU=Jnk2xXW&W_*Tvg3>1J0alCjz8bB<6p"
    b"ncjxQ+vkI0Tcf0!MAzh%cSU$W!px9s@sEjzxyh<H0at_lUevg3>Mi+BqKSE1mlUR~9z1yKO@Mel{vg@UVVSyZ9mD*aX+XR8`@b)1z@L3#wQ+_k5w?X(K"
    b"SRoiJ*m#((cYCAQ}BqX0Wzi_(kwAxPV@XBqcvMfkJd#~IPwmQOAN7(Abn(D-wI=yoB=c@i(omf+ySW}%?Qw8bj^qD)cM(PDAXm4#%bFOO6)v2!4sjk&k"
    b"EUK$mRL53v7=ZngBVTym+M>=}oeWo<3@0Ch6yCR<Z?AlN<??rRd*$2Ovb}P(Wx*NLF@N#Oo$TIRYpz{_*q895qiWM?ZjP$WQB|Y{U|)D&=vaHXX)iaY!"
    b"8I|^W(#djgKPOvm16a_&}Iv5w$Nq^ZMM*63vEtnZ?@3p`W4L<Dun~8FT5{S?{xO&c-qvBo8zfi4hp8fh}Ao#rWLVzr_{6}R)6Qk&u@A0+go0I;r)D2ec"
    b"^o(@@HOr$<RA5etFA_-{11$ueZGT`Ja{-f4}9$FK>DA`&(Z8^_CYuzvabmZ+Y?kWgb-DUwoTRPj607Z?dXw_%_vnn>uiF(rR<%3Rxl4c2Rxbrub@eov7"
    b"x@6>a!7<yf0zXw$-Nj-h7!1lac%pNV5=vu!rD-)7rv+P2NM*_^K0Y@5wVZ_TzTVT2Ukcanr{Q`87x-(Q?0VcV2B0@e2yCrPYB{5na(w%Kf(&9-UAP=I~"
    b"meJ4rSHccIx<&gmP1@nC-woSn#*kMt9pNVbLY@$fP{OiE`g8A8BioX<pss7SL^_#zRQT^dBLsWnEzr8Z;|JQ&2zy9xE;%{M24#vX26lMnazh53Hio~h?"
    b"fARk{{@?t6_x~gQKmGsm|NDU};Qr+MQ~cEX)9z3AGw#p4Kg-X4e!xS|C*Pmqr{14-fBO9y_h<T9_h&ypVxxZY{VDgS`f2y4-=A@R=KWdsXFosY1oo5fP"
    b"q{z!{<ODGzdz&t%=@$M&;Ip8a?kV0_ouvl>iubNpMHPF+h@Lg*4t-4KOhgUPk#H9w@>~2w6{-x`;5=e{QRuX&;IzBUGVLbzkJG<PyO;~-}?0Le8%@b^A"
    b"CL1pa1NC{^!qL((m5p_a4zVAL-YJ|MeaH<|V$r;?FwpQA6Hq&U>YLuWzq<_+CF>mG)JcUp4%$_OG_^YwI}e<<*E@E$cM2SL-{C@zp|Yu+JuZTJ)=ppC*"
    b"5LfYTwIF5>hUrvtG+dG;`;w>h29>5ER+bb6|K_h6?(vwxGu_j7u}arcm?!>o5-divGt?seDQ6_2}@Zg=lp?q2<h&Yn(xIt;`eI6TDW#})sN!6TJNs(#u"
    b"d^+y_yH2thc+EIW)`T1WIjf1B+O^UOf|Dt?cLW+w?aZM?%E|vWJFUrTor?`g{ca!42QrupO8%<@O|KjdbJcm@d46Y-}#=}bS*it;e6pu2+Lrw8`Q#|Mt"
    b"k32OlwmtugvhjLSyr>j!Eyepw@g`He(-bc_#j8&7_ES`a6!juS4M|a5Qq-Lk6)8onN>Rm9)VDOa{U{feGeu=hQF&8T<`nfiMfFe7C{i?)G<ilmq$m>&H"
    b"-*xbLVZc02&7PuQYelo)Qz-wim^RZgA{6H3gsh(QkFtlO`#~HP@vN0G5ef(z!y*W;t^jw<BJD;@pLa9??t)uLMZ2}@Ll*4d<(t?-UEPq!V#8;a3z%Y1k"
    b"I8_MH9ZU1U{eecqgLQiRf3tU6$~FCsh0dV3u&6C03bCpf3rnKM@{F_|p;&@`MeLn9!35dMDiF37$G(79?hFBqk0fJm?7{Apu$^+;0hgdSVJt!fr^+$4_"
    b"|I6BK{Kibw>^6TbEYm7TEq6OOus=RFZbPcSx#AY8(Cm!NGD>|4U<NK6%us!84C5o3ZRri~;poJ6E9VUQ#kxkSh=;X6o}Cy68-saUU1rDm(u+4^i{=1G#"
    b"kBays1LGL7T10<-}grh%U(IjxY#AM`z^C4m1B<Q<@|3Bf1NX$k^1OgI~z=Rty0hTA?`w0(4!U#&l2NGF*61-j_P>`6&oN!zuY@<ZjAb|iR!iI_XL4vJK"
    b"_%jkFQzHFO!VQ^V0}^?F5)s7&C6M546QRX~zas(NCZK_Y<0D~PC9;DhJRk`pD}lDBYMVX{nhiE(+c6IUxFF#nNf==X*eKyDNmyeEE;o@*ERiNK0p})Mo"
    b"eBFa5vojhQ4%OpB4(MubQ1~g6Ubr0uaXF0CgK?hIw29sOt?f7o|Z&@goJN25!OstbqObF!uOI0cO+t*2~sg(=Ou!j35+RW@FiHL1j(E5p(ZAZC88mT{M"
    b")J7RoPG3IoUJurkVPYAe|D1VIoeF;2sjw6B90+1o)H)nk49_gt?fAo+K71O@NRI$4<fvn+T;OBBu!>GU4S(U{MK3BH`{ySd<AsD&e0^n3f6OPr^}~K!F"
    b"qK4ik1}Vzx;l>XLwh6XaCF=uCKp62aEg?OyF$xsPs-%6%|<Ad%c5VU8yJx(Sms5rs`)mx<|<2`6vDK211!6BC^h!J5RB%0$2>;q^^S$4z*Y5=&4dqBn`"
    b"WY6<H#fnFsn*o2EI0cRvawh2Nb5w=Yvh)9^U37=CUw3F~VCBi#tI0V@DpH80>@z~)v5<q9d8I?%VlyFETIIV>9IFU*sVf-eTj)Vc6m_(BZ^CqyZM5s66"
    b"sY--<6W*#s$TwjXC&Io7uT_F!PFTl@IqeAxIWd7a;b~4xg-Cdt697me5}c-Ekps~gfj9uQ9q)634NZ8U6N|JaW=kZ3!wFAxB0!v=y%MuW6O2d#`3k{58"
    b"4}>W60}GnUYrOkC6JLszKR4lk|4kmvrH4A<AkN1a8@U*?S#WREeAzMLx(}Gis^)DIqGp$%o|HkC5gaO!iSxhf|2lJC-|^LTsdKkCt^?ugFG=KBSD%ZNU"
    b"?-lJAs=d!chsoS%Nu9q=ri{V+jv;BG{aWOr`C3>_E)5m?aMBkb6d2HJ!_G^>R4997Qh&&&z@Ha=g48CND?F%aQSNK)f6WFNeR&p%2CkX?X{^Yo4Lqt;_"
    b"NbWgsib3E4;ob9DmTaVb9s|1<EP@!nznjP7SpKV$hB!q3Qk2JACVpWzvIddg=+J_GR?e+h&kk0#+(N7*yD!l|Wv##4t;;&W;mm$E6BYKL2ox}lcgkm%y"
    b"@DLV?9sV=!hJo0EKmQ*`%j5BK;(vn_}!<nJ*<f8FN^%SqiQHzLzQcXr($N?%lI61dG85~FBv81|;V~~r<Bi+llR=twymEgKh=C?z7eBW2~N*q#LULL7x"
    b"q@Lyw;v(}%^(LQ*Lxxk;QLNOgd`Hc9)YP1s3RAP@G_S!i!FlY-9C*o)I`Vv18&iAi*U`-U?t8JrHy<8)+R@fHa#y+QzL9=Zxud*UL%Ld8x8B;F=dLQ&J"
    b"$v`;-Lu<&yEHxWD1CnSEezknu$B&$O?zsC??}J*qZ|7D=!r)?v}O+Vz@hp#tOIt&2I50W^t|@ME?J+<pO*~BBmM4qr{|rX*G|`<d`N4cy{*gFCv)i~L-"
    b"Wbdd~zZ_QpHoH-OkmFddUENNbCPn(_Xg6r8d2+`SzuT>66p-(PGtQJ>&9>>*%>hz4eUi=&{!GZSC6j1N&HB-sAQj?JhInKjcskRxh^IZ)?={scxU@wih"
    b"A@h@R|TTh*AmE7#GGvud-d@TCT9PiXi)q#7>ybkV9U+1*RUl|^WhxdD<{_mWxnl0p1r5Fh1Rott-8v}sB{mZUm1K?kI2x;nJInYs5+(pB13jqSnAC4k="
    b"Uakj@%(LKulQTOey%2TgDn!IN@Dm#R2Dn~azDmeiNq+7k0;=L5_<*3y5MJ{@uOhSNUYdx0mF%_y?o5q4x0H{5ZJ5tRxI|0)2-i7^4sosS>OldwVb<|?t"
    b"Qq)LG^Z4!99KI3zlcKs=+Bn9C#)!wa4=K%e(R>&79!0IO0N^DP8z41Tss>6s28+M=7SsS;^gg-heR9!z<gsNq=CDQ$Ym_~M0ez&uc;&+@S7|Hu1_gjVn"
    b"Sn2vfiIbX59u!+SyjyC?vu;iC(|P!{lz0spE;rYko_1<{&MUoubD6ea%)IwI$3Abor-!>Sw4-W&9}7jmbC?}4$0AM(Jpb1bYJU<YEV%HDylz*?~~zsq@"
    b"EGml&Vfq%_*ulMfIj^4Zp3ar%F@yG3U14lw-HiGt{dblTPbSpUTyaeP>BpXl0eCkXloqv)FtdL2D^%6y{?FQqxS#5b}6!^v~!Ma1r}tiUur1f1mzN9jN"
    b"LL2I!L+^^zI&kXsYd-?bG9%_no|C3ERvR{HzY&eX!wnl+0arlw}5HY)H8b|=?)o1gx!i3v8748(`@eviF)%tS|UL-5I*dC8o4$s7;KrRlL*vy#2E;Hrk"
    b"3VR!6U_tM^M-l^@Vc1>sPEmJ>)^j&CFRYzNM<6-r>ReM%D$vhCqttG7OtNHCn>az36z&cWE*{gEgG^8HVt8%QY+AIdsliBY=mSaU<N{*l%;_~vz06Lbn"
    b"Wqei|8P&1RTzARU9g{(Gr1tmm+IbwuIG2$R>2cPv(S1r<1BS>$dOh3Pwd*n0DG73h)ow}e%Q35N&HQ}~`(w)Ud>Y}lki4~~mfo!MX01b7QX?BcG?`l>n"
    b"Oq{7T_PkkvpM=SHEM(1$?SBv1oR1LushZ?rcdJ_&^JkYX^t;0`Hs&(SAos}$CL)<oeXCu^UvW(aIdA0Ve3`!UK~4`^|?7}wAzlRK_94|12U8(7jjQ#m`"
    b"jGLley(WdIamRDJYWR>0~~+kY2;_HXQ%L@hGT68jKF<U083MJ%8&uHSF_S_c>_in=3B47<+2=^DZ8lTs<;mJyMs4&JaS(I6aiU3;XlNQb)<G6v?y{A-#"
    b"V4@TShzW<Smm<#Ckw7N%#n$2QYjGGv@wL_HZSPG)yYhKZBODUt!=WJb4SXgIl8dNL@S%;J^|2PfB(#Mz?s%I$~E*%p%a<zkW{v$80wvMKeLXbE;}U<Zy"
    b"0>Aw1UyOv$oPuuNdyLHdSBts5eI(k&}e43vEhmP_%cc`~rYpdIrcAbfxG&sqXBt!D9yKX;oQzRFX#Q&pg`p%CBUEhw*HWO1MSCLFz$5{te3aJ-Ki>9~Z"
    b"DbnMv<<gsXYTww8n@ZcHGkqr{b)$pyhdjO|&&X7rke;!7MlFjz^kV7$={kJ6+CsNRxmqMnD4kN?BlF0U>qLg6hv|A?Oge#oN(Ys$D=;CPReG?zPRD)oO"
    b"yIiGf#s7~{rIssf*N~YPp209s-L_3V@U6A>qpx@PsefBdkjhc)AdD+OLy0$gX_|zrEg)VQM;aF$a(x?me*yb&g`;{c**pY>G}e5#brkMtV7G%GIWIxZT"
    b"3-)A5G7hZfTcS45>fN(bjAXc-V}S@UDkF($Io7qe3!=LP#BG))3b-Os-&<Oo4zuPOqGIWdAc9J<Vkh(reRuX~KeJo`U3hf+3F!uUlqXM#r35<rtoYIhn"
    b"}?0+YE0(m3wEr-N_0l{Ri(0la;B`n(sNaYIXRs1uHP{D6A?rq9`$;8K4fePYWeroK1qNya+v!s8(Hs_a9CUaUdZ^N`fHp_giqye}lZ)&#jsCI<*vj687"
    b"{F5{O>3y@sH4>u#fJ6cUcKa(klAuX?mXZqf!y@YG_C367aj-<Rni>a<P9gm#(pIoLdq~*0@T%Rwb*JGdH!h9iz-b~$(_6DxT7gDFEZt<y4W0If|_a;XG"
    b"e8S7AbCcRWyZ%uCr;xm5XY40u>*D~m<UW2-9ih5Xht5-dx|6wg$vOBT^?x3Z?DWdD`seh@k5l#OMqT<*y^`gX_-5zwN|sl$biFQ}t?TJt<rg(}r@bd<y"
    b"C)~P<8t*Ek4%;;{I5g+NpXc6)?a8Z3k)wLZFw=xG%dY+OC5Wubu3%)GKjW7UPJ0p)&I6^zl*t{AsL&Np0s6@XxVaC(dDX7Y#FRsY7x%w#>q>0qbCatH9"
    b"2=XIb}OJQ#&MYaOsI!YPrtBPENi~&bdxbwNB2kPEM>&&ZkaJqfXAAP7Cl1cd@Qw`uU}0=Y;6wJZN0VoY!7@*(#S_nx!tfd~3^5ejVSo<NI2cJkDyh&9y"
    b"9POI-HGYg=+#Qm=?JjFS_Klk<r~8jID-vGw$BTi*uF!cVQsS_d+CWZL;StaVZAk#M3fE^LlK=8d%VHf&qmHaNJM?30|Xo1CSaoSd6BP;toOciz#iy0=N"
    b"Ekz5=rxh7U}W-VTDzgNHO12=Hw5?9HIvS}Oe*}k2vt+DMtch@U!^u_6}A+z5-ue#aRf^ZsZa`r0zbgs?!vW;4}o>X!fDSYhQm)@|g2W%TiaCxZYB-4<`"
    b"5pVok{c0aCzi(vQD{gJuz1Pz-ucO=^5fA-w(H{@HgW*}7DV-UfI_~wIpD6cr0@l}YbzjG`eH};kRZetW=g*mn$)Emo^Sgt=)3Yj4Ix{PE`@6$&7`xt4I"
    b"&&uZbA0ygT*UG7IvbKd`f{%}Pm$x}@7D<soalnlHl{J2xc@vw&XX7i3m7LFaa^ZPNaW8rMb70ON2pT``BP7*p`EzHd1l9#c^wDlWjKfk#0f+gDR538f6"
    b"k4qXE5T#MeOznP@Esf30KS$yEp-Y>&Yqj2wYt!<!2y-tMHF8`urpsp5cr0#`2*B@`?WE6U{fdEPtMXj#ILnl4U-l9|wv!CF?o67E^vY^q>BF7o|yOVjF"
    b"+T36*$9xt*YhzOnpts^@-qi+%zuMncaFH2(NJO$nRw)8FmfGX7Xw^LU0>jPtn63x7`h<~XGD)I;k6E-61f&Dqc$6TRGFosiDzCn94oAg^a+#?aN%3+!w"
    b"y{+ydWFDLI4Eji(><GsztWlI?6Y&#(qd$==~ia+(lbxxq>#EHz)n$FZHqdh0wqsQ6Ytm&*$!XKaY@rLH(0%ao8i42|78nQpLl?V&@T*?WK9N*<xID|hZ"
    b"?$fUmIyy{CKjEYkt0;Y*A}30vslZeri;Qy*<J`kI_n<%I%>3bxkFHD~U77Plp=>Lzyulv>Cr;T(XPyp!&cXIM*m)1fg~x;&OCC476Ksf7o$%CkpqmpiJ"
    b"bt*dz(qQ%TJWcwpjJEatP_;d>%cr0!%yWI<vKwvb@;RJ1b=)1&R9ujnhJjmLDXk#tF99aJJGXtf@OLN&Vmr>tOAkF(huoOA4zA<NIDZm_;b$JPb|!ceL"
    b"g-a=6bmMuv<IsD5iBhBWoUIo+#W2zL=Pl7@IAio_I>t^kU-0iND$KoM@5G><a!osU_=RJypN%6B;{@yq!nht`lXu=J~Tvq|VmS4iwe0uehmwF_XdI-06"
    b"v$Dl}6R&Yu&Y(=$nQ?*#dtvA%;!>DfQC3euTMkk0%8gMa6b@3uLLGaKOiDd*4Oulk7xYW|#T{OP3N=g%oJo*}~%A=KC*ba?(8lq;0!zdf!mfH@O(SgB<"
    b"H%Zo4n37G!`%zpyrKLPWffca0r{3l@k6EOb?nEwRKe*)$|0rQ`L`A@+7Ct&^)F#idd{{+l`0_Hyf^PhnEPr&>qVEz*@{|T7?1k8T|=05@RpMd#K!2Bm*"
    b"{u40&37G!`%zpyrKLPWffca0r{3l@k6EOb?nEwRKe*)$|0rQ`L`Tt)4bMWzB{^$StkAH_S@2mzF`UcCRg`OXF9Zfu1^uN%Fg++sRCT!DavZ1YXmd_ZW!"
    b"u<01<%<98>EbD~N@^%qtoIVHs=Hv+)qdv?=2QPAU%&j9fBn~g%q9KR%Q^7<fBf5j`|tnuKYsBaEW;w=zMwkeodJ$+SXNf2WtGr}OXRr#*2AR>&q5L;&4"
    b"0MC5lQ4pPR|ksq`Z&Df|`grkLw0^A&zhcID$`rV3=kEoJzcN)J0r`)G&;30!t_*;8oN!j5E{{+=A#OIJZ$uaBMT&VV*JG(Yw;XS>cnw5N;Zl5u)l53c>"
    b"}5fyNTvEJH%D7zYh2cXz?s{=n@=hzC`Y?iMrL<>gs?owe6ldYuK}y9>=fTu46JEF=w1KEkywyj>u~S&p2=#KDtY=9>k%Swx$KuUVp+b);GGnYEc&JNe="
    b"Iw=A*CdbGoJd09M{1#elOmX%~5u8CP(V3kEtS;LgYM;|VKIa#NZ6*XA})8#5%HPR&?UCnX3*rKZ=x}2eF4nEEbcGq(mK3C6kiMz*h!MbwResjq-S66#H"
    b"*QawyG}q#CDKXcJJ4<k#HLxCM6}oa3mO3jtxfIjmEIL=_S*hr8)|xA4DIizsagm&}=8X&1xWbGJ!?>!8%dohHic6n7&H{4ntRd1KXWcj#oN889mn3l|2"
    b"$xeh>omBygDW$*1Om*l(?eW4fqh*|iW(w4kX=FwJ3doOvMWbXPqM3BxDX9hB~w=<0kX@_P+biDXIGtZ=|-wdc0mi*nxWQYS88+_3s-2Q=A5<LTv&$6lc"
    b"_z~H7gjw&q{4B_vA_yF3?6L$}YR;x@<1DNJYxa7Rt&<F6jiXlu?26mcM4<57tx9E<xe?O`FAAuqm_4Hf@`??VARU-c>Fq%0PG%k1Ie!#>-t!%{Y0%DeN"
    b"k0g%DiHb`JIqbPqU%T{F!vcp>WMQfURRZ~@$Lg|q^yW3=0a(aPys*q2B|0l+DkI|WnJn05iODbO{Az*@oIr_xp+XbQ`fy4G2N+%#fca3B<5Oas-0uBO0"
    b"O8lQGSv*^VxL=<856~oa50Mg~lRO$+W2UjgK_*|eC3-!vFbD>@pI-WwkD)5E{9Hn5zx+Ga4Mpgh%3dBjl4OoWrin!Imt+Enu^rDpGa-m4n{tDfY%ZwGO"
    b"RKYo1Fq#Uk2P4IyM1kbn1xNo_CZ{CKP_TBRF)|wPgq8q5Pl(!7s7)>vW(>H1a}+qZg1X|$U<KSQG{xA1fN!B9xe!>Pb1L*s1^-|HSu5L4KSmbU`>F)E)"
    b"Ez5pW~)BByjR6jQ89}veNzP?s|-jLZQfP9Dhhq2`WUpW3`rI8y3#Efs;xv6DglK`6w3f@rRG$e#IDIzVUmr?G9xWSyoE|I!B}ji(o~fF>c|A=z{nb6Am"
    b"T|@xCX<nmHJX4ZYzjwr5`fZT3M#Y6|^eu!-`F2fVEOpDpo*cfT}ELXH>NkoT}K+mENZ^L>Wr0#HA|gQpJzx0$7!f$M9*z>*0b|mFPjGf>bJqAyagZ5S)"
    b"lr-lHdtbFj9%VbY3OU2zvz>PCgWbloaLqeez6frHBW&K0A<^{Fa$gVE5630GO`u~IEmWGhy->rYiiEaRV*#T+ZEvsQuzDz%LvtHCNZpd2Hf|1W#*wj)`"
    b"NEZF@^KL^p9HzTQE8Jvd^G!Fs<K^RE?FRn%3p6(SHSyf%tn4?j2c{4oSx9=-2c3EcD=n;(`(I{EdsLt5X>>76ChD*O?MS)_o7k?y_22o>~sK#8<kWd<G"
    b"o@JpLq@U%W^l0kPY;*?8KQ)%8hK$lMn>198Ed<kKV(JRbz6TBJWs4p(`yS}L)OXofl=NISz`3TFqMX9K(U>=^*3`gPnt}@0N~6wU!_D5Xb}1@1L=~mw)"
    b")j7oh6ACfH&!8wE;ZodhDoJCpCDN7##kS&2$j77n^;q+QBZV?(tD@yy-L%KiK1Z(vvg8JWo+p04KlYOwKSHUJ;5PYWtuHXHGBsRO{Rg<Hk29tkPUrCFJ"
    b"z-LG*tRV!OzAV(U>Ewchs088goQrj%e7MEpOD8LK{*WHnWcXrL)d-)|rmJV-cf{{L+zMI*Mjzj?nYinIk%LL}!lZ%n>~sB}Jqas=t26PPgdL939c66ED"
    b"#bT{>3Ijv1h%7j-NF9r3l(H#&WzW2MpS*fG>}n2nC2)UkVZ%r$x)I~}B>pLW>(j@s0jEjprXN0#kS`JG;(-?5`abr}23l+m$>cAQI{uF~P;I~6f?J$C%"
    b"s9RorKc<*5D9h#}L#B?SP-H)A4(?OUzH81<t6n3*`kdD!`v(9wvaUI>OGmZ2x`ivbQzvzhURG#jDO8O!@if_k8*ReWugqV)>t4Fe93hKj1Hl=L#f+W+i"
    b"3U$_=PW{RbcG$7sbrzrw#NDw?bgbc>Rj5NG^=VujCqy^f4bh}L3i?_{y6N~eIvuXVVRWXTjtxWSWk=4@f!U!kbYk{p9BQyJ_ZeqqN0{zlgng+JaJ}@&V"
    b"3rE3f&rKmP=vvJ6^KG8Uo=~Jz~mlOkq;21pvMLd^Pt-XF0epG3Uu~BPzvU?pqhNJ+yygSU=0pBbs#(il6hcC36%T5a36Tsb(scATF~VKTfPp|fS?Y9tU"
    b"!Vf3eM|O4NNeBKp#w&=#n&S+}UYI|LOd~cw8eD(R-jpbi@W^R4}~;gDKDi1C1asPY1-*-LUase_SPl?r!)QO4Ost?@f7c>Q_zs&(ZYvCf*yaoTvI|*4-"
    b"?woF|QKI1qIMJvs>Y3Z|vVK7G0#2C_g94s4add=<oe1!kOpLJOv^Alxeub}%n|=ok--&4JV$sARgy17AU)oCQL3;Lr&Oi@=Q<On6a@z~*s-TM)BP!xua"
    b"ha8Z5gLF`pf6ERTY0tO?P4x_3-(;b-;1Bfk9?t_Ujh>Hr0N&4FZ**lmWgVNxE5mmQ)px6aqsGj#=Aq@hObiM~>ZfqZD=zPIhv6==}r@-DFxMl-3BT(!D"
    b"0bCb+z^MgAfdl_UFfr<b58$+5P7GGlU^NYpv<Sm}`Gv|qWkUl_I{>tU`7f|c1+gzNv=uN6aK8s@=vD#=LTBDUYYRx8U~&sY?7&4ERL%|@et{Sjz!$;v6"
    b"<A?|MKb`%0-Io<^9M5ZU|JgJ`-6FCAUx@EA5^O!xGM%z%fKi;kedec#$citObYtj2Sa=?bO&8|&<O`3)1XTY`q02QJ6IM6MxBAurN4bpB6DEW8N}NSV("
    b"SL_)_|}WJotg=Jb2~<(Rm;`>vbP2hJ%Wi166DAq({?^!p~5(2CCLT)f!Zu9mvlEK5-y74W9G>P8={^10i}~P#+YT9X#%Vtw(?Sz_z{@CbnDHXm;NnV2J"
    b"}|ejrm1YCjKF!~ugb(C9~K(Ajh1z*#j|76&5sK(x|lKePuSUk%pA0l_=y8v~EyK++o2s??D`@MjGWu)!)h=r4Np2c2eUGQxa3pm_Jcc*ny-{U1;qgGF="
    b"Dn+7QFKy@34Wdm!#KsJ*A81%3~ywgBrA27WGxm_k;OvCUeKjW5AyK;au4(Q&2Ct%>`94x5=Wp98t4y3t3$J|Y$VH55+i|c^YA2>q?-kU*>9jvf}g3yD$"
    b"J5UM-%j|CWg5zSpn#3|q*4jy@o~*SKNl*Y`qB2fwS`#f{0;NqB+{uDFS#T!{?qtCgP?(H>$$~psa3>4yWWk-7CnmDv#6~gUkS6iVleKo@)SH;XCd=%^9"
    b"yVEFCoAj(<=@RdUDnkJJv@mco(P)a4wL0`GNL9+<z#`JEQXUcZ?beumW0XlKN)J1S$;CXPn6cJb73XSe4(wd@C65l@SjZK6Crg1WKM?U#27NMv`s7`6M"
    b"befLMIyTB)E1$&FzLSI5;}a!~{2)!Y3a5i9|c8Y&)69Cp_H*mYP*_CAXb1JyC;p!x!9ktSOU1)G`?p6?vi>O$x_PCisbqY+_-V1OiM1;fcC5nE)p9{bU"
    b"xHgab_E;)zLbA{>iyOeExqac^SwomluLvhqZ&nh4AjTi--#7WJ5{3lpo~M1G!_{w6~7MERab(i0=#Bu+pSWa1T?xU(m7$;5UunNTL{$7EKSEF!aWTug)"
    b"$)@LGYPbyeX)b+{2GO-v==$}b=(PX+2C7G!3lR0N1g=5dBSr~w|0<#GZnFVMv1x;c=Cz83$$pjLdxJV|G(Zndd8#cjo%#1Wyqb3EeWl|<0`^4@zfgmPx"
    b"(<HWYBD_z$SCa{9GC@uB!HF0@Q3@xs)Wn1|hZbrMiD`0TOqxtplc{QAq@0)zCa~GWwltCNCkCd8@;DLlC-c>0zM4q-QxiCbg$Zvxu`Wo#Ou~vLYoj>K#"
    b"0E7H{3nK}392};MopyuiAic=EuXBMllf{gUrpw#$$T{d*d{8d0L?@XorES#*42qJfQN;KpK*aqRTJHGVy&1cs1uD~q7f_tE*GlmVwPIWQj0K4*_(Ckqb"
    b")SoMPSilf?7;ai-mbX5-bey3y^zZ-&o8|i#W;!8oAH|7IyiCxnnUcE!J+aokf0xm5bhiy#vJkg`~e&&lmFjVlrAxMhh{1k*8o`BU?!3i+O0V&@Tkih48"
    b"tMHWyRSVhUOal?$`$B45Bl0$9vG3o&5f-dR}p7u42b;#r7|3uSo`+Akiom~$3JSvjGFWp+WNEa1GwbhEJiFU)PLav;RU#Z0p>ye;(Ug)3k&$t)(Bg@0("
    b"l?=6BF7wYw5ep$GI7gFRR&S()FznEGUQ_F%SU&xaSwq-G^?1p!ZcQ{t?CM_nE#e}jj*6c-%cU%mX-o;$90ALnq#loMwu=y^gkwtv^LK<19<_qC-F@r2j"
    b"zzgHvLM~a*=Znc>A)GACI}7*oLS0|X8;f~k5tX>G4KL!!7gNSUNL|P(xCD2@bue2jW{ZW)y6{#n1lNVpcrj5dCW?g!yTCXW*1^Rbv6v$kqRS%sXki~(O"
    b"b?6cVK=<vdElj3#Ck96$_v}!!e+EEATDZcFXWfSq_B{D7t!1c&(|W5dtpaf%m<4wq=jX1q4Y1zi;JmXA-V`%Eo@7>;T<D|Szr;MErzw_hDL+$i!Q|kun"
    b"<@l!PvXu9Z!L=zZm-q8^A)6UWh3R8^FTJzOVr-B$P#9#?qmNaI&xgEJi#e*JayjO*>}U?d!PN81nF4#dhe2^F5xV3z>u#UmTbUt?!3>(+h_@0(Iox^yD"
    b"Fp(6YCzM-TT2&b?~u`>MMS$J2#o4=Z-r`aax4xVPaRhI^atLB}7eCoOv@IuDCihcXFWrW4VtD_&jk>WWuayt?Am6|YVo-^Jjkbq~`$O!u(-6+W;F(<&`"
    b"{(D!#S0qm9n=|XC>{0d2f)?f8v>#y`<R_`QI27XR|<(;hF$?CBXFlcpy;&;26$AVngt;a&RfOX5Z{>o#uew?TN%40Q;)jU@7x|+vo9;<t-?y>YOUfpAL"
    b"ud92kUXL%<Ej?EE9(IqV&ry1g)?axKQCdLI{1yJoD|}wKi~#G{GJIa)^9r9=_`Gl-(Yobv0#n3Z@{X8(x3q7BeFM4$5|1s1Js$@GUgK=bmcxEH?1#gCh"
    b"~Pl$mfbD8TON;dxTSY*c=v{PZ+Q2HcW>G&rgv|8_wba{vL%xQty_9U(<{>Lc}=fqdPUPKnqJZLil$ejAM{#|tmPFgN7iy=E&IdLXTIzY%l@!@Mmk8Z)s"
    b"MT}Eqz8v3FJ9&KR%=7m_kSZB*blgnaRo-!&D5kIM#80ffru3#|Q70+_&SY&(0MlTgcoLTen>9hn~QXY0ZV0J<4(6<7>^PQ=nx(&JxgowtnkTP*VUF-H*"
    b"O~*$&x7TE2CDFjWFA`*D7NlcV)0I{jhZXgx~tD8-``ucdgD;!&I#<Q}tW5Wo)jwtAH6wTK0n`hZLETklx)DAl7>kK&w=ofC5Pj>!vT#Dc?2W>Xww*eP0"
    b"{3%FiB071t5kWFg<PU*MO56%WAG{}c2086sv3<(OL^;<?wMk>e$F%Z4XrY`{8@mtvn=K&KJ<ii|f+<s7*ej9!(Y(erFFipQ*ek-woDnZM)(g>MQHCn%|"
    b"ek;O3f&%hn_-*&w@LQjI_(bFsa`;5TClWr9;S(7?k>L{=J`u;h^d}uB+j6ha7-+eZ*#GlE88S{Kz)-&x9YHe4rXZl@+bMs7q5w4Nx7BZ}-!{K(e(P08J"
    b"LKtAOs`@dGR3QyUd8k(mRGU7ise--uR;zYFR#M!o*nN8h!8;Ctyi(Uise--uVNhlhO02u0PUoegdupD7WhTkporqgOhC-|t!RuRU3g-*!@bGK5LlO`C="
    b"Sxf;1jel*{SkCK??wJy=+4ar`Y;!_uKH>U~kyzY2Dj&Z_B;O@epE@B`#>=<B+km><zB#K(e%c+ufeKR4^Db8Dv}cHvLxA2U~F#%AjR$uKT5Wm#TLOsh^"
    b"hZ9o@yzT^!xT(JijA+u`=py-oMVxZ9_8*|NQBeQ~WX1ouJYW?R4YDKwvgpiqGmrJZ6+e(O_cK85B}Xg-DRQ*c}t$8~XB7ss{f1rF1jO)rp5FL3Z)T8Sw"
    b"4kE~DY_RGD|S4+76@F_!s?3UT75E{l*dT^>@>-Iin*L0H%?AE6oKIQN!hfmoNEibZLpRyxbc9@p!p#u&^Ov~Pe`ycKf0{~cYv2}a*?>b&w$BXN@WJxyR"
    b"z;5kD(_S>)|8)P;{ZD(5D|m4Q7dfGId*;0|*P+JPUX-a|n%u4XcPyKHV7K;C$8vEj%cRh{z58G8U&^U0_rKi#Iz$@#ub3dSunM_(iY-K%t9HfkNbC09?"
    b"YrBD+Yh%NZa>|AxxM?(?mxSK*K3m!(6T*#JAk-s>-O&7QCyYhtMYu6!K{wr>L{*`;_4`_j^gSlu8!hLP;C~2$)+iwb^9)T=l+ZPFT!>NVX^SKz592KuC"
    b"CEyGPG=8B}J?IukN2vyIc>$SKWVg|ETTcE^>SKk5Lff&+XlRbN{Z+CNY5MW_xAzipmb$U2Fvf8DABL5Utw}_b}bw{X2fE<F`6~Yj^*S-|G0Sj$fJZY;p"
    b"ryw--VLT&8t<_pfALmCS2*|7hy8LW?G&#<aIv=ARm}jjqVm6}h@1oAh9};U2>6hucs0Fx`I1K(fkI)bwlu1laS-HY6mAE!%_lAOyL6cl$$84!0j}Kiz{"
    b"krE9U+5A77SWP3rwN+O`$RuN3*f72t7LCWpB+lPA?Za>`Ko{yO>n<{}^Q`J_06B*Kk3AF6Nky{<PrcHo?cYAw|Beyzo>lz0Ebr1H;b$C#EPE$i~nB=ll"
    b"5iQs!F8XXb1zNYK=QMl;v~EA#!*mbR?U#F?=QP*fras<Wf1B&CxIOI<M`e38@s>qUWu_YrbA(OzAd9LF-Y~vp6ED!Rhhp|}LL#!T62fV*WqYOTrgYtuu"
    b"7#Hf0&)+-?WcPXb}c;F=E~b#d7CS5!?;h&9$a~wa<#O7Hbnz1d%$nE+u`=ZJxuqo+@3k7fxsa$U$*Q46pmILmpP#+QMbe9;@Kl!!0o;B2hzpG2fphbmV"
    b"5BYI%b<=)|3v2<m|yQYhni?45}@AaLgKPK<gg7^N!i(m~GuV@0e|l*%sb;$82-VHl^t1m~D>P7T)>r&O2sXc;~}AuLj-Jpj&w7hj)H>=SOa@dGUXZ<`*"
    b"+W<7NE7n5L!X!&O6>z*+Xgb%HDIlE)v)cU<EX<AuouwFRDqiG^|nUIj;mG6f!m2?h0p;DpHpwfvBOEJBX}jc|%Eh){(PgCD|=3owtw(K2_SbYODOZ;)+"
    b"JYajA%17Hl?3&sn&3rdSCgq6x*QGiaMOCN$u07GC)b3V9yNfz)1po0gOkK?}Ktv_5oT!}vMo69G|_w~Z%_ZKez!ngXu<<}Q3f4*?}^@YoyFI;~8376kr"
    b"xcuwi!{wK+xcv6y^7A{FA5Sh{;aPcBkyoizQBmnl0Zf_bQVddh`8XPQb#Zj=cWORsqKlHNh||9Fv=gf{=b7r9o19Xd101@JJBP@}QJ*oWXP0NKXPD8mR"
    b"x^BXM@#MuJgsC3(OSn;iXF$;$W7UoU2?U8DJpCIqNA9UFFRQ2D_<b_?c->+_`*!Em$7s22^%iop~Y<?f;(f_&iLey-l~ub8)>e*j1fEI$}&0LR!`Z4OL"
    b"ajcfH-S}QXAFy1TAaUyPL)@H;vDwK4^S4fljA4na-|UCR2w_r#BU((ZZ5uIAlQxRg)}ux(l|Vf<d_u+oR%WTDrm%QdqAF?3a3CVVN@h+zsOACy2kEAbt"
    b"Si!`s7rJDH&U6~xAZi@9LzEjX4{_DZ#m26Q?rO`#*H+Z8%ep(7PKQlTRioHvE_q`=Y^9Ki+AuYdp<RjJ1I1%uB7$5lQUd}5Kf%5Fr`ekkf;djPN<Ap<N"
    b"01vawKhYEHS)vdx@V=lLXlvbc>P2pA$&eW>R+*W{r3SJWvwiR5dg*iv%sbB*wm_Z7*PqVWX(z6u0k2+Gp+)+s0P%v{8B&z~iTbO;!z*a~)r3zHAUKRu>"
    b"12wnG19VTs74(JSnuRzHHJn1vDa=C^b7aLjQ4xzORtYnzRqT$H5RQr!LdB(GeW*-9l_{v=c&vCIYBu*jKf{oyUQ!Wm)JH1Rn~BmYs9MERSm76Hv2XxCL"
    b"v~T!sH{G!8I}H0=`YpDFv8VMgjTC12Uvj+Nh*MW+0QEW{t9-j)=*LU)fOsqPHnDR4LBdh9TUE3&Wr=C*z64jt+2Ez0j4%n_$NpY2ERWU{Pxb^=O=>?c~"
    b"6-adWjj#Dsn-^u&xYWQNESkD>*%s*(;MwWs<3w%y+l9SuCrptpi}6n+P{n@tG-#SLPQ*aHB{oXpe!Ul@4-)`11+kL*7IDlQp6;wN$1SCF;r|r6gVPZ<~"
    b"b79Apihmw-cP{PCf{+;CniC^u#m!%Z8GY9me?GRcF+&*1k3QJ~ULcmnyiA(k|3%MI64V?t>FjSYCQ0k||YQ^i}uQ59<&nrOp~)L>R_B)>e7d>H%+eh>S"
    b"PqS=^B8gofwE>TErSbdwpgT(VR+`kPyvVoE)i#Ej+l9%6HJ|!~v8S9ZEXTzi02%c|bIcNwgN|+7rZKH#jJ<Q}`<_>H4Wj@3CAo(2{e|N`*<HaD?20_-a"
    b"%`{ZIhE2wtVWtdgxLg~WT*Cy@aI`kWmz&Us%O`>W<7vav(#Y)CfT;JiPzr=IMLlcSNE?|&+B8NI;SFS>K}+12K7>ApWEE=6C5^enL}87XuqGFck)*Q<b"
    b"qt-IRmePH9hs&h({yB-2dh7f#zgc3LT5th$TS^CMMtLTbQ;ryb!3{3U!o(^bo>$K3G2u-Z@@mRKEI{sbfnsjSld~OI!jS!YU#u@ceJ36aBHftj(FRVZ#"
    b"x3+P3`A*Y9FQ_%p7lG$8pe^WIBja$0E@&DE6lG%856Nv~X~|1D$A}jwaJ_3VcTQ`3&0Ku+)eA3(n7#BjR*KoX+xO^01Dg(y{iNKdfUD>_h-{W}i;y>co"
    b"k441paxU}vG~EL0tZq$3-5=An-5ud`Zpx>?6?(2;mL?z@f!zth)t1Jlo5NH^4hd^#PjV<<4SSZDF-P(2;6wG%+rS;0C2P^as49QZf7AMfZsTt2(PB+yy"
    b"VItGD`J)kpby;1wJ`r!NoWH5bo*0%?+&of#o3-G@WRv(TYrQsFRhq7<*_MQ4WT_m4PAbcNO{=AWVKy7J!rn$(*2OkDs{JuP)`}#!f>yxdQs9#Tdem&9n"
    b"^~A^56Z~FJzI#4_Zr(xnKL~EvYZz!ucMooxOCWwJFu@0Q05hKj(BF-0voT~b)__383#@qNL%X?c@N8gf$lX9n3x-A@syzs9t__pkjdAk}F7Ux}mmBEjD"
    b"lzT_P)^`}3#Q?~NPqL){Rw&3C+U6NxHmWU!F)@9qv>(wtmnZ{3oL&DtrJ-9A22xBI>rQ3vIWXTAQ%QSdSFus6wsRzXFH&KgvDT71}Jghw||i1aNsB*CU"
    b"FZygFsU?o7+v3^Tmk{=L?<!l4US{Z^E1}I0LxjV1)>D+F+Tusq;)jd^tVV=yO($U~~sGU|@j=RGGl$e>3U%38wST8dMw&BSf&K1dhBwJ`IMwDdU3GCD4"
    b"omCw^e{58QacIulF)fy^2#Hi6y~L-pFaSBGZ@bZ5^*@dP4lu=WJT{$MHy7N9_j4h;Q)oj)-12Y&jPnlvoPMlYEsnx3EWJXnuRI~O2)fqosRMuC7EfP2A"
    b"I5GdM#eiX}MZroyA@PS7zmL`A;3?AAYJK(rVyZLx<W!9*H*?u7O4luld=WQU^4AiB;LN&6M1n6|EeFLM*V6YF+-@$4%80P~E-(ZLjFyDckGl=pSxXuSl"
    b")+ibzAi^=}4Wwc7*WE-to3Iz0<O3_-z=$_c$Om$<>FfrJ*A3Xi(ZiK9I0yc+frLC5k~eD4KQVMb#SDhuKvp)>-2=L3R}3{X-reLqygl?hj<LalHW*Q(S"
    b"ypYb9hQ?OzYmy>ac&?e4VJdSm>Eb*ro|hqZ=;(Rf%AJH`E0_acB{8RgyRSs1VayuJ_GOeV7VLEeg;N4ljjX2?m=wyAoO*x@R><(Fdzm4;>PrOXT><qnE"
    b"^2v5I3t2l23#KSc}Q_hKU@orN06DyyNT{6{g@Dtc?Scz&NI)pHllU{oHJ<O9MS`U}G9&7c*7g0BaeDYJ-t7u&WR9a1T7(1LM=cvOX|D4aUsCxIS1z2Lo"
    b"piFfv$32N2vq@E_Qw2Gak)LN!nU2C2CRdcd!!eKzL)F{}n2?}6=M5EnO=^#kdSOOx3Pun$ZRS^NO@LH8kx(Jv>f?gWLMC=wIU<uj|##@N_ce<#ACSp_F"
    b"nu*o9)8PkWEhb(4Xns9KUdQ1!&H=&O`4<jC?jY*}iiG5=tSx(mE&u~5)!}`L#Oor}cVV*3^6Mxzpmp`EKGfjua$7)!?>Y>Dms(M56*%&GwOWQ=@oe(f)"
    b"IGhaeo5nBiG(My}=rjxSL|mOL%(H5r1f6~b@!6OQBt`hdOgqV$F_B{@%kgA6eq-?Y8KzI{brXl%#Ar8hnolN$iTVBwzlXBt31WYln0F_d^~9PtQLn!s@"
    b"A(<G6I#}^i<7l>A_z}no<BqPyyIwCY-ZOE%e6trOjg*Nx1aC4JwL-h%M3DETqld`WO3bU@<r2rg4$!^t-NdC@(nJZ=f+$znM)=npNWb8GiA>^Iwq>yM6"
    b"jNi`6nyvWQCom`jZLeGhh!r&t);8Ow|90gKnbTO$?0_6>s9AyV?5kWb0w!i69_@<Yd*IOem8HWip{mCX~s9GPPrW!s>Y!CYk}T*R;)nupdlTV)IT;B=g"
    b"B!GMP)hAnJL?gCfj-Vt$$g|4an+$uu&VMkY)2B<|+{({t-yVS1=|U~p!TMUs)lioMV(7tuZoxqT7aw(#67CXdDB@y5~f4m$WEl@aRZ!bY)}Hx~28!u+{"
    b"#-z_Bgg#^E#<Q6uq#gy?Gq30b&ee9xU$6U-7ivU&AWG*1Ng>GuT%!Lnc72N|I1INp+=y~383>N=I7OsUge&Lf@Ob?6cVPXAP$n6UqcHzfc#OW+#fzRMP"
    b"K8XfaPs{;=`eITr8|OksUm&v!3)-ssmH@Sx4;J&mLOxgs<-g0!>-Z=%rY7PYm%uEr(0@(nxv<PG#04{ZE+&A*1hDV|E#&N9;qsY=tVf{iaB&L<(PG#yh"
    b"W%pLFI40OKeI67E(C|gh&MUtV#F_$<%Qs|5FEZB<)Px){ezTeSDZcLe36`T;aysodlv!l3n!ClMHfSSF~k=#!-Abz#DgyU?+X*~LXv)i<l8$W4+c-X0t"
    b"4GTqziF+Ax<w$e~T(S3n5`4BrH-XE@bM3d1oOXEaZcQjc4JnGGFOJG+4T=P_!5Me{Vj%f5peMF#`<RbzuQo4C2KgHo@syW($+tz2u&y->yr>`jUITWNI"
    b"(D=S!wmZst0EuS>>S+VwjAuS-f;AH1nie~|Il3mIQt$oTp~#vdn}G`z>sH+p4{l|7bT(o5#`l6k#kUN4!~OOoc2q`9)kDjutNU3%p&z4BL)=Qhuk$ycG"
    b"_b?nIs-%R}c!%X~qVdC`-%5%%cU9xdkmFKR~&sF+aKinl-bII0R`s1!D{amG=^~+r*%rd<zu(9O2^s|J`rJwGSu(|ZsU;68=CePixd;0CJ=H2@}8os>H"
    b"@N(^5QTK|vSJb_t?iF?2pnC2vJ@=Qi+@+)Ml7hXYU@skhmlW(J1$*iEyF#yc*dO%Yn`Rac{<u{o-F-$fbC)@~uJ9R!aSN>Q5b*hhgLg}vus`GA%O?)rt"
    b"a<i2$vIQjf^EB{Jwg8FlE1m+Z!TSlm+8H(p?_bO;x&yknLeHAQKm;R-`6EScS+$~QaG0s&LxF&O^;#%uuGrgH9gAoDAQ}19%XqHGlE^qqb!f|dj!1Sdd"
    b"Gf7!0Wb_fi`A_AuanZtu6!YoRFOpvP6yvcC)1i^KpjrIBoq_$F?k8mZh`AAgzvZ>EV;H@Oa6y^sszHmdmk}And!}N)I2mxe+p1F4n?<w0=ANcKPj+U%&"
    b"Lf%U=9>_FdjxUR*loc-jFQrQRjly;r8f0|T^`clTb^<Ma1k$<>|Qc$WHuclTTGm1954=wulk%lpwvv3nId=RuR?-DTXpisn_AJ`X%c-raA#3P*i*)c-~"
    b"5U24H+;dsxE_v6^l(y_VwEV|F4`z)kmvvln7^yiS|4oPm4@a2%?4oU8i<aVTIN4f?1P9EcY7=Y|Zw-g_wyL*$jkk`rbItL2KGIn`*mxgyqIv~r~nfRF2"
    b"Z%>9qpS5HB-~uOwUmo72>0SC`yt~^=?f;B-cl$$p7~vpUkR9FG(VdNNIf#L&l_A|F;O$Gxr?7kq%cmf7ke5$k$<r@+dQ$=B<x?=Sr5M>_PC!~&6A=@~b"
    b"#Yu5$8~XB7sqvxv@4Q!<q|q^mA9N8!^`bul#OY5lJ1i0?%(y@1cLtx>F)OK-)NR6=`OAA{$*rMG6>@?`|kc_WX(26>-O$nM%J{0*%Er$5_;JZdH^@_>+"
    b"ZiE1jqe5mWyM#IF^fJ*^Gp=Ztwn$YBM!qmW!a3Q1|}3f}3y}#$9IJ`!6F~WMqqsY>|;IGP1v6+z$>Ef0%KXVwa(RXWXUOW$5MYETNYzp-1cXGWzm%Mc%"
    b"HsUKe@0B5zk@WTh^cINe@GKMt&941kPmk+&1WpmlpAF=S*dq?awE2iGpSZj6EB*X)Q{J_EX4mc2{HpDd-uFc`05x<t5k_h1ZzjI8DKpxb5HOMao-rPYP"
    b"3-spDe^Pkb}{S)0Tk8aO&T`sQ6#dWzja%DYe<=1_(j@;tNEsk7MFVecbPj(%yOFG#Vxw;~oixI9}LS6dV7?o;_N;O8MDxXV-K!*8=bh4mYbuF&0#U^Xa"
    b";vy_%GV9XA(u&nMw5m*Q_C{JMcIn|PJ$!TR?m>F^jcb=4{ynaJzHse+A{YMP+U3HPz^h}n9^$Rag}eS%*WY@hZ|0=+&Q$MA_0F8+w8o`W<5H?|Db=`?Y"
    b"FtXK-kIi|F$T4oueLVtj4Q9j`C!@o#5-fWSrwG4%{$ZNo||{3d1s6}HIZbtP#-M2{JM9>q_(wtXJqKAk!H1@thy5OuDO4TXs@4$_VPls`-#MPJn%pncZ"
    b"qXX+v;jtU2UtYZFRM+!)H1q!e#KP(Pd_;gk_gvmk2i&r5cM;htE_huNqTYjVZ0eXR0hMKa<U5Nh_yb4zMVv?lX0rHM1qHpZH9bqN`GLRf;y#B`mw#xo5"
    b"t7rZ>wjiS9GKS@!Esvh3xBWtUBtcy^pNCFkY}+Z?B6%FLDqq?J~eNOqhy$EmCit$UD2cAT~>k?c5a#)~$`X)~(4Wm#~?X*2$$WwA};Pnxi4b8T&|t<AN"
    b"yxwbafR_UH>5kV;SlcQNe-7_zqdGX9m5Z#OsZN`X-{lKqFy?f?2#h(8p#a>@1c0cjVjXW`vJp!+vc;-f)G*{Jj_*GX`iJ@#N&)g2kYUEfuDW;W;o3e2`"
    b"NUO4OQ#NkRGw+_ck>SnA@YX$ZA=lQu=iM_mCcH_zHe*4XT5wYfZc4>XsaV>GRyN(<V$7J>5&XKex{(QzuupznTKy!)KK#08e)H?)m;Ab)c;=2!38j;jp"
    b"O&LILPeEm*{37487<Zvp_VzM<r7C}bA&cWXmf;G@{ra~Jo70%><De@xuzYZ6(g3scZ4>hO`0RrQi!|t%#Aj&AYwKjDT<5yyfF#OGj}CzuB6SCwC$Dj*V"
    b"I1D<p+6Q;eS4G*WsP}&@B03wAYc7KTd>~J><ht#j&{i%#NS3>4VWi$HKdUu>zdJr2?5kjDmlHal&qbUqVpAPQp7D(8dR`4@(F|Sbsw7w=anO_7h^i|Ag"
    b"3&KS=D4-w^w91Rp{Q3%@%KbKLAYzj0#YhsKNip|jQGX!t#KU4EEe$ShrW*YJ6nE9yf>$H|X`j|G>=$2^I9a1DHz7(`=v#@>x(8k6#eHcqU*7&qs<seR3"
    b"X^_|*3$swN9z80L5&fw#O=3mG9aZC{(4|9aN;|VKQw>^Q|ACJI$HAU6+qXF4j)LT?EjD%G*SGqnyqsqY_Cz}2Q+CCx}e}e8SI$Y0``mV(NEv3FI@=Hqn"
    b"{`)EQ%X>=w@t#t@yr<M3e>$apex}q1)91I3l=_UC>97If=bW|5IW=jGGYrmb6lAbEn)!p@Z%=+dKl%On<oEl(#_z8uzyFhL`iI|NPkuk1{C;JmL+BHg1"
    b"C^qtY)E(^ah(csVfD7oyb<7qMO%H?y7HDb`kY9g?Et^=P8D*Bs_hmG*v4}g1A(wtsoYxc$nb5;!W*`&E?byd3Uf<ga(T<4533K^4*O-bcQsXtkbJ128i"
    b"ZY#V^mBFvy2L9!KzeXwF)byHQbG{F64ClRr-9WeF7AI58WqAJ{L&$F+y79vA~2BT(|}AZNZ^aSlbE{k2<0O(7(!@56REZPyq|}*)omT;%6*WYJ7zSN=>"
    b"g|qA`Bis_BLGs9<m{_+AR8n8GZiB3DR8WO#DH&th1zdYj?M>T8vGsM235{iV`hDo)UfMMbr&;xDO8K}H!@Ork~?S4^Q5sjgxIwa|HG_NlBrmBpvhRc>n"
    b"E$}9l;!2T#zuhf1R8^&@2r~ZlB2iS*G|3vLyUs3z<6KWq|A5Q(1+9#3z0@x?d{42E|&&>J#J##+mAh7>~+6UMtvMmg=1NO&AXasJ>I9NeuRZ}WCFjP+}"
    b"9mGJ}I$Y<0{plbE)>b-5rGr@V=}w<t-_z$q=<~?nvDGmuvx>S!#RO2X%o`qCvDv9gR8}cfh>DG_;*G1wC02#HbLfNQlc=5!(wI;hihKjMX>c};4q|Yt`"
    b"hfMqEf;RJaAR2&{~Hwcok$<)08s#G-;mYD^7OmtKGZ&}IdjQdHhqA7sCbB$2F%j%RyR~?CG`fl(r`~V7Ny3bWO!+V6undGgXx2)pV~iUlBbt6j9Lxi+T"
    b"c;8?#6o5SdSF8-}35%^LKE5?hA8CV=hsoHX_uTR7%oT{%*)G3ea!K_1o|B`=I;CR-}AwupVz2_Su9(VidOExAndow%~>-siB)T@Qnt!(J=is9K3g$eKz"
    b"4LvGg`Px=Oc=PScoG6lxpNO~YN&$Zpn_LfuQQeSm!gJ9NtqAldQIc6yGbzB^8sjz_jbRdkl3&QjE~)s;@deRA!Sg&vP<XMVBNcc=SwJggmBqGQYH5LF#"
    b"Uq89~9B+5@&_aXTaE8&=}_TA9}J2OqkO4DH<Ece|psCGJ1XHn{Ce4Xj0W084Fy$`StgO3BG)0;XgQ*Ty=vNRM2N5tufI30kv)1^AgQ%8^MgoJeLES=fs"
    b"bN+okV+W7?`+UX@KpQ)qt1}OESl^ECqNAjBgq<7Ww=z|ILi~I-`a8rAl7As{6Ugv4K>Q@v=TU$f+z>ziq#yv4L5DKv^uLbh!D``sS~rVbO|#?^oA8={A"
    b"Do}FTAUR%?K+ZCUjzlvCp$4nuc`NW$QUa-HjvLGKQul#F!^+X87>gT0~bTE4&J%;*%$=;k!Ih#`uuG6cbxya^XdaG0}<ZY^i^DV2NKP67$|GOoOq|oH~"
    b"W3Lli`D1pG@~Bq5TiA-?Z*#YR}Ka?dwVRo2flNleDjAe)b=TKVNWMR6h%w-<&_&ad5nf!9@E8`}0pQ^GA~QAH=_z+M)5`z#r+_+cRhT_0InDPfiGdFF="
    b"a!008)X&Wd=MI|_hbfOcaH4J<8pC;-10{h8(cM?3((;QYW60{>*7n7#%DaIXm33e*v6u-}mZ{TUg+KY38ikZ|rA>q0P+13@!j6obTFcf$Do3=d$>Jhw-"
    b"90LSI59^nD}jJw8&4_1<3*ayo=F!lo-=Tl?=h&s{Afw&qNaqf)s<rx%Ep1J3F#~~l_03iMx4VEDgX5T^q2oK;=VV449>m3Ea#@u$yIKgaj2LSK|oe*p("
    b"2y(vJe{lXH@ek)uheO%Ev46g02o1yPd2Ww1_7eYu*>g8=U0O{34ff}=ZfbiFe{MF;j+^smJBA-}P9O+dT|U4G1B2<E=^oC%TVs!n2^1hs@uvI1`2o&Rq"
    b"3*=@K>T3v53t|t_n2WY#GslFRP%w@GvJ3FdGN6|pqdX<^MM{U2x%P%$Ai&5kbQ2PU-Ja^3FvATufgIqSiA<x)Ib0lI2|4&KL>v#$Oq?#2xklqG%D-T4`"
    b"k&V;$P2H`FsY24Zb^YDGY2k19@mLQf_|V%=u)*2P8+q8Z2W2D(}vm&p)}2Pv}0j70!hkRD(|amO~#npA-5-?Xw-1g~&7rXc?&R0}|)XrVnM$snK^Iz&?"
    b"-X0qp-ssm~_t6j^G}cL#lU5S#y*)i-GaN%OO16|n|!@3BD+gsg#3J~SDj^bb=#AZ`u1@_?%S6Up`4SIPC~dvbl=b>8u`(D;5%==0njgg($c2f}S|=hdI"
    b"jy!x>9bOtO51Iy$ft;AqJ42+X^O8xpwsn5H?&xl)L`5aJrW0}?Br`hy>1Lv0~oc~Ouj}46>G+9k24uuJqHvw_pa_I9jjBA%igOtx!xP*azO`i{74>61i"
    b"IvHwjne+J>p#ZF_lXZ16@+Rx*ThjdgXSn=$a{2wq<^M>PU!Pn)KjUabi@s&a=Vw65ET5C*bHe9MTn`fu;ah@yh<c7jEa_w<PuzrWx$*fKN5dLBSr#V)d"
    b"$J-<<kPpb`0I(}&nJ>UzC!ZzjpXy(UXlDC$?(|$_GnDHlL=trJe(L@?mYPYnFrr@Q1(FbI1nfE!35O1Q{azh3VhxH$>XA!$h#A_|HKyj$bQdFd}O}|m*"
    b"=uzb0_BE$s92;_)Vgu@5J}xnfM+CAEX?mYa$ZA(fI9Oqw!65U!F8RTs{Y4^?T6x90-fy9A<v`ZKiwPaYf7<)8sJ-(UTQ%GH-m5<eqojI_8bZyfIBKqpg"
    b"~GV=`~N<+tY@&j{&yqUTLajuR{P#Dp{vu_tz<x77Cinc5z}p3Z=Md&2Negzbqza$;cmV<0{-Jp}S!1MztWhMdiw1D?$sv4D3MY|rOh_Ppa5usw@4c@eg"
    b"=FmNuk%7p`RA#s0^#-4Xv2d<Qb4{|XnEGC78y15Xs7Z&wJ0N%p7wJ=`1Ww0l!J-jpG^dgVtVijLlycR<AVk%gqsa=T93w!%QBV7p0i`><B@_Gn;ZWAl}"
    b"!qTzuL@q?)g;8uV0W2nf#RPCO_|W*!+DN{?%3J?O8T|E`!T)W_daDe>+goq=F!;E$*gbOW!oId(au;I2!t=8j=ZkT^80QOf+agwdVMzI$tscsrn}aN{k"
    b"OdZU>_Qe;jPAwgUZl`iSXdUGq6OZwu=wAJ>S61-_n#8g<I(|=XG|}~^ukoPhE<b+<Z%Tok|->Uc8h4eg&4390~TVy!oIuk4BR>D<2^?`Y&|EAJ8}_Hvv"
    b"51DdHhKHj84NKURZyZPAJy>#k#*>@|G#27{810yR7g`AkF9W^zE6Ro{hOB4@Z><^d$m)(o6{qTq1ebaa`T_{q=(1=NJ6G{5|-+xb@fg{d~di1@%SZZ~Q"
    b")9@Owde0rDHa7o-;;zw!J0MN0bil9JvnMZ1M>FQI}<sNfR5z4Vz~!atY5-lgyCGV%0f;^|AY;4(GsWop{X)U=lf&{e&A)w`!t?GiBfO)~oUl#IT;B%?P"
    b"0y;szZkI^gA>vowe?=o55B@T2ouc!&DHz9xBaF-zNC5U_Jj=MzoE>q@RLP3{M(ADd4Vv5<HG-N)bpQWLXPig4gkM~XR;1b8Z#Bnbjc$YZtC60TAz0OQr"
    b"mw?bE&Uc9)T;d0pDK9TQdslcAlTcrJ_%2h{UZ$+QOj&!02|W|g3(xy>g!+D(fZlIC%J3+|qlhA0!=qSV`!aFurBCoOaqT7AcZv4>0=yT|_b8&dmuT)Kn"
    b"tSOq{2Rf0zxC<=j{xsY4KF4wM3jYyvVa4;yU4xYny2pTr1Qe|V$3ITT^3`uC`Gm?#i=ZxMTw3#{A9ArB7a%rFN^%0QuEo+o9x&>sqIe9c{omydr^F^!i"
    b"3b>w3u0-=oF#P2Hj+XZjR?1l27Em{pED?0`oo#v7#(il!bM(<NbKqv*SHG-m}RuPX+sIa?F!3FN^;jzk4>&CL3sz#s7{2ez)THBJsjS*^!<d>A8ECx_7"
    b"CI#CMVSE)uV6{^ZvCgNfz^?0wdb@$48sS@*JIJc}4*5u=lSFB@Ew4X()|yV<n1c}PtRk$Cg*Wz*W`;ZqnQ@h0ZWLnMA2j>4zl=+2JrY*@|l^yle_5H!k"
    b"yMki(8FH+3+U#6J<3c1h!5^_JkK<?`o$h}a#NcKB&FH|p*ZF1Wua_{!SA|{x8BKLnhxx7%l`!|TD7(`P{Zd>G7iotZn)m-=>n>~<LNM7W-h?E!iFBVu%"
    b"T1waPA{JN<<02MlUO`&-AX07sT`BJ06}%WeQw*OeHJ?nEV)hSoMr>ZB+)@0e(#ng?U->1iyx6=jm)R{v8)(JsMaso@i{&DUw2WB_Y2Cv-n7w-tDL3(Da"
    b"r~OL5ZGR9UZmXdD+EC+NH0?E_$|VLMWm(}A}1BW6qsKU$_vtql>f1W@}l_moI9bsd+^CxB0_$GR*>F1Z&;i;5SesOT2VoIpR6OdIC2FmvPltX-Gg^tHm"
    b"4XYQ%p!*EDlkGbczY7B`#=1>%H^SJMW5Y+Qc8Qy?gM^|4u6T2W<bEO8&t1{S$28{#Mw2euC}C57=J(_=fHMMEv-M?S<#XkF)r(5bqPV7oHdTdP^cNQvR"
    b"Mqe!V1-_Y;$_3-MN0-s;M07Dq69;d#MnM{6x6gmtu5N2`Dcu)RRO;I#5~b+lF?-g+Q4*WBuwTZMS*Ni?gZU4?ihNND{;ZcT`{8s=6FbF0eO)iAeb`uOW"
    b"lrjPd%Vff~mOSe@a-l|+}#z<Q6_<R6+KQaA!_sj*}Od$zoFLLjhyUteE+3Gm0hO$bh&<f>w=8n_qIIWJ;Y7lF6oL0wawU|?NoK{P@R7<%$6UXO2nK<50"
    b"JaY>;RfA&8N(p8!E9gBRp1CC-st{dOa;{3wRmr&;vRVyUm3*NUp>HRBya>I$#kI96GuL_Y2tP3U`GVQ!7tFqW!tCn{W*<K=d(Zr@VfOh2vu`h${rG{|i"
    b"yz;Zy`Km}Dj_#V=o7Q=FPQy&!R-A+aM}>ICKlQZVQYr4HP_Rob}WHID<m(f>3aH17T<rFEPlQui}#Zuif=M^rQ&9Jwq_{0unw)*{DDDD=5Fv>GkC2Tgf"
    b"6{<80#k{c2*u1<DvBvldZdwHdoT-O4?jWn}IORm9!ZM(+q?W@Sznz6(&F6>76FN|1wSdd`T1UCq7NHNy`Ay`iW0dZC4m5o6VC}*xsk93~X9Y0DED3VRH"
    b"4{7Q*C)oi^7{^L&EV`-xA}HMF^gHZ|Pl8rqb8n`>xuY&NCe=Gbh~tj)369GlItDN6)kFOcs&acl||p(qICdrusj(nYkw^WGE3rkD|cz3{yE#If1bXPaa"
    b"53D}nxz`nl#_VWd>&o6*|djagnuK{~oKRKDexhLJ#vx{JN6H0W;Dak3(`UyR}n@XZ%hlWD-6MA@8d+l3${g3}iS^fA4t3UoCt3SVB^~V>ie*BHBe*PC&"
    b"{qaAD)vsT%`t2)LzyBFlfBl5jFaH{=U;k~ae*Jf_`tdij`sMdo{qk2?{r1Z0!<YSAS^fBe)n_jH1*>0wpVjYwfz^Me+5dO5`ZWCPud({`Z)Ww||7@&2I"
    b"pu%O>i55e)o)+1`qx*ie*BWv&tI|n<Cm;Hm_9%I1*;FH@4Eaos}H8n&*&h3jMWFz2fC+&Sdi*JEvpZvPX>GDlEz%pm`e<%{S~VZrcXL~LS`FAvCphN+b"
    b"!^WDE3!YA55PZhOVgd!s@df7l;$;X7$1EIa9jI&FcRw*FM|L^<?!Co^pS(`e6D9R}WU7O*rI()n^k9i9FNLbZ=H4OrM)WkZQvve6#v&!c}4_HYBydel^"
    b"^`3d)U6(}1Iuj~fQzhIrGEZyL;F1JGzov5pu_u#Apdx1*nS+_{~e(^-m?d^_|-htTS{YdXwD&&q@dg^(7V`K2?zbh=NcN<$|BLr3B4_+mOhMaL4<Q8Rn"
    b"7ToZu!Yr=gXe%Nq;<ljrUPmut8shy70vBP$zo4=TFzx^cPJ{tr3zb4#|w}kub;E`~j&)C5u;r@6g+%M0B`y|rm^3nG?5^|@9b)u;|o{mm#q0W-kk$5`Y"
    b"tYduXh|8UItCQfM<GAdIJ)Om?V;Aj6&K+-Mr^9vhxsE#50ggJ+(w$z{$r{x0V018}&RW*#dL1dK<CN?m37!7e$q3k)v^ohsJDspIb9E}>c9H>hdSYjN>"
    b"$o60f_BH~*^!JoCeO}9)=}BM$hyxj=q1300fG>8(O_~5EGa=h4Mg#vW@gY?19?0k4?d^f=Vx%yh*3fHnZP>{bl_nA3k0fQm3+&;&pT42<DdxaDFJd2B>"
    b"W9r6oI65C*fxY@Wd>nK~PGtng(FuorxcCo}+>J26Jb?`UWcATRMKodoGKy5QzJaocw^_xFG{kEm(x_#QXyL`3daL_w4*Xfc^dxV1NGS0QUI>4+Wax&f*"
    b"V8j}G|@V88tY*dOn}{`d>PKHG8EJ^}l1`JBtARQ_yI;|c8dC$Qh%v-q<=`U@7@w*>yY<7f!8Z@K$<M}PuiZD6tutU>|k6h!s}vqd1k+!_1%f<3b`1yjb"
    b"ItRM28og(iBs`evKKj(~06Hv~9&K)dNcZz;C<|Of;1kz2Qeh2z@VEG9go`HxHI8A~nBS4q~FK3`V1%hy(jR)#@ppOUE*T6jztXsjl71&(g(($t~SA@h9"
    b"*m4Fl!+<HgGx2LefY67e#;7_Fdj`<KK#zJP;fI=L><^NC4;HV%;x$;j2C~ncf1fWvq9KL{?u>ylHIR@8BY7~0@6`Jc`jF^YX$JcFKtCU7RD*Fj7?K0@_"
    b"bux_ne*Y}s|F8tz}OntZ3csB5W9FM+=t``#jYmE=kgJX2BTuY@D9>!j&|%Ozsa@FKe0&RDjf9jfh0YUkp^!50i`=w&<2Y8oo3(ShT!}Z6QCClQilwjg9"
    b"8<Q(18bX(;#=|z^3_@Vc)#^7;lIrK%*Zlaw9lD^s*5aPlP|G?+&a&Z^`x9n7r`BrwwgHbl`zOb7(3;$QqVoq!$lVw+FD#<^MddKJTW*8hOWw)2Y7z_Ib"
    b"xKQ1RY?eco{iufYD#QtIb-V88!CV88r6u;2bFuwVW^3haXyKY;!D1op=h*pHti(*Fa%emsHw{si{hSHS*w0{ig<_WM`B{(J)a;~m(~PhkK03fQktV86T"
    b"r`|+o9=+|cs{qoGA{{z^+-huu04(!i&V86Tr`|%F!U+=(vdk6M0&T?6=!2Wm#_JQ-ctXE+FdI$D_^FhyFfqiyGviVnF-$JY79oWx5NuQrTr_cWZ?4R`c"
    b"?I*xK@c<m?6R;16&lMp~e+Kpe@rew;D>7LnKLh(D*QZCAX@+^@SHM1~JwX+CM<xb?i5c>Df&B@qUuk&9#h?@}%n6IU+l$#^F<bnn0QPyuF<6)vV)sJqU"
    b"YI%;;dG0FZVMa5VrKXSun!!KoV}P77L&q4#9mOoUjX~OgOJ9hxe%upfY2MT&pWc(<AhmN55sSPecl0JGYh-{`@G{4@M|vC_*Y<`OTe+Y;CgRhA9NqSo3"
    b"Z}}?DLMa^Z0RYU>|fJFdf<UEonZKJx}2^X@2{IN%O~h()=I5{*R>j@b;YjNt%Cv{r*gvuiqs<ljaNTk0-Ft4!AiFV4ocj&F}#BA@8XufNgG}1mD0u<UP"
    b"R>4`9DOfqgtY#CtHN*RY)O0rv9~*ym@|TwpjahVuj1=e|6E{p$(r!{Bq`NB|27VBy|e$h!|<-*U|d*uS2@etrV`<q7Q9C$Qh1z<z%M`}~alg6VIu+AoI"
    b"g!a%%Gme<nDcmw<K0_=|$U|$Tsp4|Cj_<FH!U_V}feSal#e!N<Ox=&zVr<lje9?Q!0Phh{k<jWV{7j3?Q{rszZ`Qq(=Enj~5lrMjM%9kH6`SRUTjQY-("
    b"Z{~Yp?K@w-pnVxHz`k2Hx9o0dc6sycUgp_-0{d?1-P6PN1oj2(4R>f>(GBd2<a<RTMNeS=I33;6E4qPwxAcn44tNO`UFO`q%(;6BFI>V4Phejp-~J#5c"
    b"!>c%fql318Hq4lUHsh4yH_`;qU+`~Q{W{GcnKLjfqkKS?^}4^!uzH-?-J&{%olj+)w@KEE>WXPoZ%8@xI_Z4uqRkj`x=IBnAh{t-FKNa@G^_`6WABt_v"
    b"r`*ULw8MIG$RMq95=wyXR%@z)OGNH9X4nDCXk5%*A_|i}w-_ymSy=;(^!nTFfALnL+RpKDq>ZFTvhxJ}R$^_It;scg&2ummb7RNbnL8yu=(XF^5Y8=@L"
    b"P@EZ=>teoDBvmrVJ>`}SvDjF+&(B`SDa*jW%MI~!zYgX7E2hVNvnXV8rV_Wf3fTjb%CkLQ*N?E9?{_ur8zUz}eDxHCW&O3HE&Cu?068_Z&Z*}U4>9KG2"
    b"bz3{pM`+h5mUPRH0?sa|SKh2ac&hJ&20W=E_9<O;8_06KbS=2Y1sW+RcH(Mp+xY4ttJ_{&i0VOy$QGH>5ufjZ_$FZJ82(t(wESA8&0KU(n9XP;e;dsxE"
    b"_fyzDJKnRvZ#G|VHeYWR_{{>pr_y~k8|ZPuXF<YK@;(a^9&dc^0`-pc>`2d!^en8Dg_Uv_sP6*x=Ge|=?akK2$Y$-$X6?;p?L7|rY);T@PSETaKc4&S7"
    b"|)LJ>=-{T{4BDRMV7MIZyxs8VUHF2%|qaQ2)qx0_hDFr&iy=m3Pa%C+`ZY%pxM!#9o^Y*oGiGM1(&kmQWjjwLWS8n7}+`)$N!(FVH4A^i7BgLrtLi4|1"
    b"@mEOxs!bH#@Gg<NA;R*>Rm6*ID>C3;$;Er7XUb#h0=fe6wg_7A-u?Ko%{`%l*rw2oFGrh}#PnU&6(X=;DYjj_Bfue&)z`dw~%{aGp8x-F_Y5WW40a7q@"
    b"r++5Nxg$j@Ko$dA9ABR{^#k)MB?BVRb$eA~atk>5Y%$QREy;NZ@YFP?9}fuq=rgS75J`1;O~?;fOb47(}vF~zW(V%Uv%1E{_*zF2w_OE;Tuk(eoF^Obi"
    b"1*mrxebl2-52wcqOTLgiNAaHT~7C~S^2wL%c0|Fes5)lCV?qRsS0Rh5>MZTs88x~>1V!%ytjTV)l^%DUjgX)SkE{ZiSiZw1|Cjj={gV=lcWL=$$t8+1&"
    b"t{6^NtYcH8aZG>+uzwPZ3gi1^9l6DkTO7H?b-6fli=j5s7PO-G-g!f9ilH_|Vy75tBYpv}FO2V<cSSBDhehPD$nX@A!y<B6L=KBMa1l8y;=o1Zut@b3a"
    b"p2-wTwIHbcux@rE(XsP$81^NnPou0deB&+_kzrh+3J|BuENzZTMe?QhRsQI0PKtNn@Qaun`)3vy+p7tGpQS7Q?u~6a=54mt?0c00S3%f1Lmp$b5#kvDu"
    b"LH*CiQGUfc#<21_a#M@x{js2)MK3_m}MWqW1;_+}ZKROLqM0x7qOprT>oX_~Vz^@z+as{PHO~etyZ0-(Irg`-zCR;c-<c_?aDFoL|ISD7Xp*SLN!eTrG"
    b"$KurGQqoGuhxtz}V#f~)jfb)BtB)YWxXLWR~nc;?ogs*ckt5LX?iRav?^POIb8G?S2g;{3wtj??Nmt>KwFPGwnW1?@d^SJ>(bTU}wRfi=~@nmRml<>#v"
    b"WTn((L2G&#qYpNh!9o};TYouOi1?}xEO3qcuxf<$P4Rx(nv8YzDsIINzFaY}}N51gBy+xV18VpwrhLew>72da>FVB2==JI!SdFIRBvOII8Wx*N5F+cIl"
    b"4R&wVnroLJ_9gu2s@l|=o2zPbRTZfL*caXxI#yq9>dVbAxF!bL9HGrHxRwu9DOT?YZI0092yKqg<_K+$&}LA3bA&eQS2Rbc6b`7q@V;2R;q1-zv?&`m*"
    b"Hf_^1WZ2>t2d;k6|s6lYFZJizw_efm%RAxB`?14em<za@V*H7BQL&W=$#k8yyV62FM09jOJ4l^Z_A6nUh?9Xm%RA>B`^Mb$%~&~^5VCby!d`H4yx}bK2"
    b"5{Zo8jqAR<(ssQyI7^12=<Ko0ThMg%I0C^?jP+tIax5&B_%me428s%{8>C;WpP$GkyZ>`-%6&HMBW4o6>J{Y&Lb<=Gbh8t2W1GGw7{3HYJQ`h4&4TaBP"
    b"Yi0qpyUK@yHlnIlkrKQTyR9^%&^3CCu0Y&OTH8AAc~h4&4TaBP}7G|M9a><i|5PaK<qNwCAB`rZ@ArrAVk1@o^1?+fN<KPi4v{G|Fx6V-2i(na;dPeN3"
    b"G^#6Ef+W%kw+yD80|6~6x#N?nX{Id`l;Q#*dk@hD0(EeBaukQbv|8@V1{onAv>3{13Q^5Vo_pA7-_p9Bn?kn!sxL?!Pdc43x&nw@r;;Y`TcE9@liu*Nu"
    b"&HJ?;FR@Wy`F@rAReiPl)$do_uW`TT{aTNgIe~rU`&I5&y<hF+)$do_uW`TT{aQa>B=<b8e80-etKP5n^6K|1US8wnHD6xq@d9~xzVgefyu9lBtG&GX%"
    b"PZbr<NY<?U+e8<cEOid{`4xJUiH(f{p{7hc*WPR@dsY>&%f5c|Mh22>31*lt6TKbTl)Fte||>4d5Eu%_`MIj^^n(|^V+Fi``fc0zV^>&r+s$jXAi%-{c"
    b"|k*7#(N4JO|NpWSxQb9DQdnK1Zkn_A!Ldh<=XoGvv<<a3+K^MVuMqOd!rDj~V97HfQoVbJ3Za&P-MB8SG4G&TrEAzRpY-_Y8R^%zDqIXI{PTS$E!3aon"
    b"?XyJzom&+6Bn?3wh3%fP+@mxulJ$F=|4i$^LSsrqUkseh#SNW<6sNNaDvM)~poz3JY0+J{N|Xy^ZX`+W*&pG?~4l=j)Bk{|!y+wYT4`x?@|nzXMg?aNF"
    b"1LQ`4i|NH9Gz7MH#8l1=8cHgYDZ(G_oFzs8J_DxOu_NINK)4t`YakB04|Gn*gJZV3uw4Ykq&oAvKnf5bH`vIr@sMCJ>X?KOR`$gJ4B<=2!cHc?6Bc<J|"
    b"((Ynu_qP;W{@!kP&a^vg+MPG;&YX7tPP_Z3Jt)#1Drs<!xJi4PJ#f<&y3!V3(iQ~L7Ld{w9Mcvz(&R4g@3&}>wiubV@R7DqmbS2(wxE!<0F@TE+55~5z"
    b"PQ5|xA@{7U)<n}yL)kaFSa`mgzbD3J_{d$Pr=8)a{!P}7{U@Bu7vQOpji^AXu>v@z~>Vd?}Ya{;r&XO%M$kQgovL2%o4`4M3u<|`jU|P6YjBuJuP7%Pv"
    b"`)NfS!cYJ7F$Q@YD&lAQ8Ed2pmjU&=X2R0<=z;-xBupL<mqqZ%D-BC#>rUia()6Bpl`mTYG}aPH6oJLtVo1o^YZk7@LF>E@8V%&^8J7EunNILWOtNq;G"
    b"PIQ9%-6BMA&A;i*d~Bnd_?;j&BE4if4~B1uOo_UqHB`PS}if3`DoCrRLuNM4<wcM`b)5>#x$(4Wv~61ZI=7&&2lNa!~S`YvJrPnaSS(Fh4gK*AH4Fe4_"
    b"w@`QgsVWCJUK?(mrBCAh=*Go7G5`oMK!$m?jO1KRY2tdMZnD8GY*xH0WBcU=S(*GpPkO?**kq0Q@QA|(*3Enp0T1?nG63}e|8b}yE61r6)J6OU3l2Eb|"
    b"XnU%T=`*1D!lCRq=0*S)BrGHeB`g6OB}^p=Z7jj%Cen!|(gY^p+=Qt!p`RsOl?f|K0!2#rEEAY+BEfwEIZW795)RCSKO;dWBs`f3lW4-ylE{ycu#G0%n"
    b"hC8gVI)o1UJ~w(gpV^pDkk*2gtIe&F(nkf1k02lc@s9&M4(v08<NPsotjgX^OTd5GZRmm(2oS^lu!&4ev$<DkO)sqm~ax{Q^IMIpq~=zV#0fpC{UUJAr"
    b"pq3gcUa7N=bN56G~*l%9FsN5|Bi~+>_8K6M$60KATW26Skj(p*Dd6C(<1z^vp!GNy6)rfPxd`R6^-YScMYK*3_L|om;t%?u^QH5IvAc?vPMN6L#H%N}B"
    b"M(Ca}vy_+-M!o6t`ahTcS=Q^Hx32&qgsY!X)AL^y83qLe5>k?`Im@~S1Y*93Z%&|niLrUaakaM>mZjfC4aksu<W(k5(93D-`-?v!xvq;Lsv?mv@02jaH"
    b"FZzO=ugfS|Sq$y#LN^n{U<8dODL_+yZFdYd6I1xmXaPuaxt%R#LVW~>EdlS~Ggv&Rf6(`)j39D6tVNPhriJ10;hMWi>PFR`~p%4jca{>TKc!JY#Epj0`"
    b"D-b)Nw_|-yu%QVHbfQRWB3dHh98OrG6At18?UjfgO)w$}<ZCzllO+M}D?y7S{KW~kQUV!C<f}+<BMAa55oMZi9VayHgt0oIZ6^%YX}T!78oCT}R)iC#>"
    b"8i(B5jU2gN)nEzgbh0pf|0OeC-|_0Upb+SCwx!|g**|FkswVHq*%hNoxn{J?x=*_EWw;4Qo|*fv4n*?;cQNLrqXgfb|L0m%o0cIl6zKKC7sK4^>R7ATt"
    b"zPz&&!4La=pA<CNEdV%a!qRLA+cCFPFc|r4Po8*6m&7u5p%jznyOHQU<b;49KQ+F;^zQ9GCKA@jnayS?^uu&+2{_^|O|rCH$=1XTd(}^jV%Ur>A^Y<g*"
    b"Z;^%qAN?U5w>)>ZZ_u5fB8pY_yb6#tx(#%0@Vr(%cS9&tk{!zIz;@F}|rnyD^XBA)h0CvK^9;2LMvI$F2%d|b|Sg(r)~(<-NUKCW7L6l|4bl!aWNvWt_"
    b"k<w@r_5|3Ld%eV$vOrF+X`P8asQauw)_sRTrwC>;MRXr1z6wAxgDjF%LxrA6`o>sZZd*YH|s5*j`l9kV>`HY&9Q&V7S_MGN9xF#6Kp3H%lbg9#x_ex_*"
    b"kNrB5neTlrPWa}-Lry!=8hh>vcikt_k0^J9H+x7|O6&Gpr}Nwu#kxoD9=&^X=Wk2X(;lJE_dbR2DTKW=6gHiyb-vU3z8~4p_eV}V;-Nh=lmkQYFYE(O#"
    b"yaA+kmzxpg)Ld1%%7KZ$J6@W;|`BIJg$?jPWj#11D$OxU!TmSmvqf1UGvF6d|Cxhg?1-bGwLNB^t-kHPbKZ?c$`Yp)1L2Ks+&F;u8$O}Eb9@cN1R8_J>"
    b"soLoJWqepD%mYavoSm^YR*(*XVSaasSbVa<Fo-qkh?=mUne|SC_L8PC(>jf3*~ixw>*42{|h^D+*sqz|Mra?{}+&OFmtsYPanEO2L&PG|Aim$*g<Htb0"
    b"i(e$t7L@U6_vvn%Q}B_B;v85^eqtzx<|w6mGH_Yl$*+7*qR!OSIq-0pss`%%z6!v7KXov+G6u0N8zM>!%pgl#HEHa{Xc4hUMm^;(M8QoNQUQacw}^gfw"
    b"{fR=CT(S(nxQ2n;4ET{#5+S77Hin(Sdpmlq%!g;1tufiFoH1Cx%YH@BUN~EQ^|8{f^pNR8GQQRyoj`E>0;{KgOO7mGXpM|qWQEDszc*(>Dw5lsr1*IK@"
    b"#ZP<+N`Mx<PZqsT7QLrEx(xdadsNt?oEdcJ)B1^L9-g^ETX8lh0QAWWe8~)a$qan7e&U`L#VmK9EO(zwk3j1u?s<66apmu}AEn7pjy~l%<A$JJDpIOW_"
    b"8DcTqTE!bcVnvaO|`sfZvm^LWp9pXOWf1?Tl<M(P*DUbia)yVlkR(3EhCO8MV+FUQxtKE;!Rm9eoIwPk*2Jp&MmDeM{i?hs8=~Eo!Xr?m8%{7&Mg_Cl`"
    b"2uYRht5xMdx!5YD-zAFdsFLo@Qc(-5#rr_8Dyg7O_vJXh1{s^Wo?8fvWtVgFcy2FPTw~cBw-8xw;~*`D8A=WG+3_N<Sa!nQC}yvu4pl)l|(?M+Kfi@8m"
    b"ph_0!K)F~Me%j`-bry+>a>YN9K+F8E~5ykyS2WR8bqX?k?lY|F3I;Hrw7Zg=!pf2F?Jyi&(e?W)e|Tc&>4t<OTGs=C^m8xO75Z`EhjlgtA_yVQi$eO13"
    b"*Ni92{bga{=Eqhk3o4V9@>sh&0R&^Gg>B;POyDdkHzHHfpdWhxalMZw=Yq#-Usbo~wK6BkAt2-v0=CtbH$7<((T;nVwzgzb+kB;tLQX9}kzFW^{*}GOf"
    b">N;D3oT0V5rPt+}RhMf1I*R>K<+(o%ciV1xYE3D<+2_q#N9&d<*#M%++!D#;63OfmyQOC~SD&Utt+P9soeq<LHUSlO*P2H7GzJ1~lZ=<<`eMm<YzCSNG"
    b"!D3?G%)X^J3E<w4nu;!n%WqaRt2xcwWHaeo2y2v?N}PLfoeG*LrJobdosgZ(p8<zEw@|uU>`OGMbbT;%qO>7&*4}bj(y=+6qF%#M(@_Eu-`Uk{?;{WIO"
    b"n(SeNfLgS6s3fduq<}7LQC;kKAoNttJnRA-I?^df56boX;Djj*?j^l4&V+>-jr}H)Xaq`Z12!9z%&wVR&?BY%{$jUB<~G>PcsDGP_&SO`J?lk#rCzGrA"
    b">R!^vXlNvCi!i(AqioUA2@vBlOicOEup+in?O7L(j<wk@{Rw%KYiQ4{R;zz!U>TYsyqx2xH8?X=xFw%hkCCb`?tq@zVe%cuD%FzDDG;|~3{t8I1X(ylS"
    b"FlLjYQNpiP5>#o_)+!V<|lGuN2o3`^~LD#mUvCYI3$tsemYdGtmO1ssHq(;-*u@q@>S99sjD|K${$4sSe(h1+$Eq$Yd^zZiAmOLV%I=l6V-6N`5^w5f>"
    b"`KN2}=}HUT9%Z#ij8Gb-yhh^4lXW6@%M8=Cz?gIb`;-PMO;=z-7^}2kd7iHO=9$2Br2)%3GyAb)u?HpgJ|9Lceye<L`N!RQbxS+i@_xFGTkmnV%s*XQL"
    b"|mG?E)86lCM|6Xp+s#x$K8%&7jt_}X3ET#ZNy5ZtxVGwm@6hTw$B>0>@A@wJk;5v96OqpGtJVLSKO`kFjrf%F<@cSPr|bfXQWVrHlso^hr(_(pxHyLXP"
    b"B&Dm`s6yJx;5fSLFN?uAb&H*sbTL_0og|$vg$gdV;$>CcN%8!)-LoDOE;z6k;-y1p<?~22vbz-^0K+{FX6pUIDCqTKc>ejd7tS7|Mh(jvY|T-|#-$6D;"
    b"+&TkqKPjw$bjGfB*2E<6T8&&oL@v|<HW&v#3I3$0W^^1j_NYYmXgWO9Jr7Clc~g=PGbX#tWo{4g`}xvSOC^)m=T+^ySd;Tb;n;VfazzGMyn%#m!b(_$!"
    b"V4c8+h|C43<cI)<PG1lkXt>@#MU}3)9hSp5YkIn{G<J+x9PtD>(o5mnPBj!!^0QiKJQ{yJReRS=k08YE*DI2k$jMm2h>Xz%+K{bSGN)3&t+H?o8cgYz1"
    b"-D>|l7TMvMtM!lJnIEI-!;Ct$qk1OOGx5oe>6uK=WNLby8e8YXyvip^?1sH3qurB1?wDNt#66Sc3i~S_KvG;`hV>K1%LK#QEn|5SW}2o}zNw5ol{%)Qc"
    b"<Mx(Ag{aCqN@FEI({dyp}S>mnp)DPUZUy9okf$YHnFL*W-3J(-;I%%?e(5aFw|u1b~0o;8L7Qnp5W9HHI;IW!cGQXCu6RYq1MR=>ttYcGM+jaMxBhFP8"
    b"0A9bFrpk=J}~+XFzl^4jL0O$90yTj>@T(W-5zLpW1YlpU1ZC`aY*y9%HrA=A3TnNSw~bbGhYmORXYC7$*aZlkvp6)fcOkV`=GKj=lw&g`HZHwFYGH$h7"
    b"h?SZkuzB4MB}CT#XV=8d$pHY`Wn(mA*Y_DP28CZlwd!MSMx74NqAo@cbG=55kxB#UDuYhooMYq5g+zWQDpxQ-)BTqOf#)6(Iyd^$^AV>y4Wu2o#`i{Y-"
    b"j&A#`z%4SOq!Z6lk^eXmr&dukt^jcU?Dp^Jf8#~vfHEd}CTRIXf50wlu-R&{N>;G21TF1)o6IsrROWk&@`LN7uD0fE0LVry3$HMMnc&am{6XB`hUfcQc"
    b"a$m<`eH~Nxbu8Q0F=Sumc-J-loKQ^u^oN<>ALu+iRguz(tkmr9501gudPnKRO!DX0?AtksW9Ky*l0VvVuQtvm$Hw2U;~+TR1-)&AF&@AFIGdb15eEy1<"
    b"Bd3`Qv(wD6K9iiy2lV|s3CvqaW%B#cR2U#*fOtUz`S$^;ej}g2t5VH1oG!x*nBu6j$g!S4+q8hFpj%o9N)!p5L^#V!CPQ;os=Jr5YECs`snk6Xn43U&J"
    b")Xr7Rbl@pN}`+<g)yEI6BUj<!o8T!~1cdh_huqM^|IY4}<>0es58lbOPJ>Q;w^|E6VLSMYN6OhfzKE!&~&@V9^tLBGCBb{WK+P$`5<Dv1R<Rx8``bSoH"
    b"H)=7m4Ue{&4dd1#@vfJ@2`OLNwBN1&HKn8&3v`|-%=49N50nbCFiumT&c#h-K0=i%gayd}rIb*#7fm~3(5obQf{#To9zQt_uAzs_;g96ynHTGI)Q(%W;"
    b"~JzAX2&6-Y?68?Cvk2N$O6DWa9$1`*etIPgGE8!OMzLet}IkwAFID|jP@6)g2Iyy{CKklUCt0;Y(O^%mJRe?|;H;Ho%ajqfGHE0hxkw5(L)|KI{D`Oll"
    b"lw-xp8~o96V#rQ9aXS1tJ6mUG=Q$h`9sxIQdCcqv*x;!;?y2iQH^*go>~N>RMLJb2_*0Hks~vyVaY|`*AkIbiQ+ar~j#En+{uG|zj}O3zm2|>X_@fJ=K"
    b"73ns9%tC`p0(pF(^7B>LZnj#BAwC?>4cA@6El)dpa_4?@%r(F>9NnpMn$ZLKM$w1V~!%M<KbCzFXMROj`PLDr1;nz0rmJ(s;U=(7svnRz%$Syo#+bwJg"
    b"6o6U_D*GuHzazx4fNO-mc?iyT<vmj;GGi(GC>VvX8haeG$o^bMDMUO%a+9h4be)=(J4Y-8)Xchp+FTQd;&;R6#nS1nI;N==?i>e74P1oM?dar<^~Bzv{"
    b";ysQPoV@u!o5pFd}lc(@FYhfrk)*WvkdP_8XZ|HsGm2{0#Mhe{>upHII08!-O{%)bHiZ@~N;F#iV3zX9`a!2BC9{|3yz0rPLb{2MU;2F$+!^KZcX8!-O"
    b"{%)bHiZ@~N;F#iV3zX9`a!2BC9{|3yz0rPLb{2MU;2F$+!^KZcX8!-O{%)bHiZ@~N;F#iV3zX9`a!2BC9{|3yz0rPLb{2MU;{}W*TfBirI{l5X2Z~dhP"
    b"b?+$-J}C-an3)1O5Se?wxzNt`bEo!O?7q)=ZJ`_=z?O9W$y3=^xRrnV!xluh=D1bzfjCGpU&`a`wG}VR)^{&-mQQ>6$HzY~R5cWoEl+K!`y#VC_AunqE"
    b"ihDkr(68l-FS;3gHn$_a<1S1``b?D;)E>Awr8wG8LE=05dQgqOp{yu-DgPc2MS$msdHdL-74muk|O`((@oFV8@9Aru&`WP{M*7Nm1TBkYRu1DAm4*;QK"
    b"bTngldY7%Bz*StZ1A}O#duxFU%7MVB7NIMb)=GJz^-pCDW)q$=IiU>fV8?av)6oc1K()H6X8j<F;UgMdWJN_4!h%1IUl|>Fztc<#vk9>_q~Z6+6KmozH"
    b"tm&85A3ZSj$#ZAFygLzq(6KA}B2E0uSsghBaAsufe=X8q)-f7?}lehTHHzWBc9i;l1-&kNsO-~U?wEEMYEp*Kokx4lg66%2=6-M!#(k>^79@YrL73h7k"
    b"YTNFLW6p+O({X4tyl+x=tb!szmom(~9-95IvxjV$Zng2wjSbNcqEvfIj$+c18i8?T4J$oz;^b4<Y**AddOS}7Y%eP(acXnZQgMCx}@xS~RZ_|JOum9Ws"
    b"{$Kx(e|XO*MkI&4Ae@_IHI>RKNB%+CQ)^dJYmXXW)I_3E47D^quub5tMT)Tg2vr~UdV!{dM$0-@0H7=EbNxUhM_a-k1>p$&!Fom|5#&5LL}uA4TU|b2I"
    b"1u%)PN3Ohi=txQ?!g}r8Q8;_a`ES2iNcqIeFCp2!a4Q{q;oVV#B+E#=3mG-DrI4z=yK)l0}BPRAO20G4Tv=sJv^FNp|DX<hZaqjDVenoet{~K=u}pp&%"
    b"pERgC%f3;twm$ckA6#t)4RTRE7VrF7!opbSjloV%&=0A69?v7RCOs;4@{Ism4u>XUhFj7dBI5nEJoe52oBNC3UToOLbey(o$6R!`c{@cf1}oQ9n*qN6g"
    b"px)OPI_)3om8DRpUWN=r&w{n2ubACHoaRtY>s2(1NZ!9FYaS%lBZcb2NNdfX`(XPq~Tv{_rtVrbSd`#9AXOPr!#AE)SIdDO)EIJFk5rLa!Dr&FxSN=ue"
    b"TvZ9gYh^!@K@t==VNU@z-Iu@<52F)ocV+|M!xLAF~(ka$Du|$dWMJx#Naf%~a1(l9+Y9d+)#u`nQQlqzI9OBsuYIK-v)fWpgv4Ed~ht@PjZ8&ufE%5^T"
    b"a>^T8*~Owu_(!rOOReWZf#Qr_eu@|lt`|uvTLI1DEmkD8@R>DRaAjxfomqg?3Wb(AgGkxqlEKL{nmi-4_H0oz>kuyE4|u+-I)L{kmM~k4ZHup1ZP4<e^"
    b"ec-D7W$RN1q;^gLeb!YK3_oPm^ybe*krQFBGO@>Zb1x24*3uUQ6CWkDRe0d1*(+@eW;iexNmin0?Ms=Qozs(9udm`s-zT*WwIQF-Xz0Om|6;ROJQ;;)!"
    b"ArY<({fL^Ah10!FGe~_Sj+S+|7O{1*cnKjw#K^jY`zpzOjWu+J#bJR_qhJC{)faIEo9TZlMp!SrqzE!5bo8VLiTrYq(I~t6&n9rYID>FId)uC<-37LiZ"
    b"_jpF-hltL$yjlu*0LFZN?(VcX3frd#E?J}jnJu(SzA6nf5{X^F|>XG}iU%oBqs*xU;0C{c(XmdGpEcr1-qn1Kq;kV2;sbtv#k1=B&HvV2(vyKpq7p@Nu"
    b"RC{kIdI%}c3vYg*9C;2_2GY{3vFd1TN=r5JR@D(3g#hg&F%dy_><$#}oN6IPGY>W+oIp9Ll3CNHiR;Q~hK9#Ogi3F(dKoz*Z76Wt|(T1I7KevkKtYRLQ"
    b"KG;gtZV>Y;mLY4*)oM&)qv-@F?y*pD&sKVgrQ|BTq|!?&y`*9!s?E@##sb!fXxyDkqCl0avKmz!vK4!|ikB2Y?Zy=~B8xgr5CpkLkM-XK2dw*6DWP1k@"
    b"Kwq()-Wik(R5;yf{@8Q0xAY1tGZP>h}GOG9i$G|c_W&*_jHg-2dQ)r^|VR{QB@NMkOrvWF?AXa#n0#<m06`St5nLIRt!rO5ZDTA6$Hl0Yjqh*#UsPjTC"
    b"uCE%2m8&6+;Hn^#}UNhjrD^2zFx>7E3xE#4>7)4x*D^AHObstEM%;S>#Nb{R=`_8n(hlOiIJ}WNowt^xBY58puk+WN0b0hSj|Ru{QMW#$3{vOB!=YV=l"
    b"4aS;O*y*0P)Z02*#HRl)|4(lCKE7Ny3b)L4`nhLEPXf-R)cOB%gIHBsMv!%Eet*4-#4*zle;)}zLH)R;@u8yk?PmB|`K0~>RR1<4w7Nn<W)%q1$4`s;P"
    b"qH{_Q_S7~AN8)wQ=)PPFVEG;tDSc)3Zm9@oC*mi?#g~O#$?XO`;X~;4SVW#0x+oz1E#UYtc&~A{th`QsD7$F<B{DvJ8)#3wff`(1FO3W+`H%x;Vu_Rby"
    b"R?$J<kZu}fG#ji)TMBhbb&KHKeYzb}z}9cJ6t`vH-83Qq4c#Sn5NBJ5SL_t1?kq)}rKqzMb?jnW72Mx~T6er|o%u!oJi7C4_$?-y4t>~hxppFrdQqT6q"
    b"QoK4v6yw%Bea;^AXY*;>7wt{&g;xH9sfY5WS&0yjytZ?kvfY~uSPTmUj$zazL<Qmh%(-tu;Vu9^rp_rv{mPQ3=qMNh@-2%BjR-IY@IHJO1GOu=;VG-9U"
    b"8DR`*f^sohXq`ze4xhje(Zz07@8*d^eNN_LJ_+LmeErLoan)cpYJ<Q`oN4!#b|o4(F%)zO!U?%%vSuQO7mZp?h`WcLFOqu85A<(^<Sa)}sy<(vh7z<zG"
    b"9pPsh>Msaw}^_H}w)M*!;7lk6ClI%`>{P_w@M4xZbwvUd7k$DgE&zr*BqI$>w#LN%n>2LfKw+uw0AZGEoLpcXW?Bes-2*+FkR+=$Nqj^y2Oc62<zeW^t"
    b"32`Vt42N4JX!WS6QgBdOm#RG$Sunq<$thfvWCtMcJHt4niWgE<TK|Dd=AHi}!!@JD8%sY0E^*xvg1JNp&4g+N^m=gn)E%0qcHUO8vUE=g)3WAutV4e)D"
    b"W5Hw@I4A>wK3G=+sXoe4jQB$Jh(j`q${qxE%V5D3LI?&#p!!K81Xlhih5>VM0^fp(Hi!!d!UA@~KPNw1YG3?w&rQJ$9C)$=1tH*Egct%=FmSl-h8W|*K"
    b"e-32;(@>yl%fo@%3zd9I>cUpY1l#M7X%?!gOmwkX7~k>0)g@wIEI30Jz#hPD{D}%QaB=rLJJhr!0#$55e(BHXdqBW1SbNvH^6HGzBkZL0+tJt#)mvbur"
    b"356IS@315VOGL6f6_b467#i8nHs&A{gR<oiP~afs_#xjSe(l3|utmu5=ZalVI#)W~14^Ku8tN2qe|ru*n`cd#R`&k{W@jGFWT^<tL~jEw-^6-Ywp74_J"
    b"Ewx-k%D125Osm+OZtN8s(kjzL430xl5QHt_ogru<;G2o|Nlq#sDRfg>z1?FRu_!ITj!Pk~QN-Xl=91HVfUXcf4}0(WL$^%wmJc(Ooe3K;*uStbDztX9F"
    b"4fkkpRdx!@jPQd*JzL{Xj3TBI-CUhX@1cI<g$QHD)0&s0O34%Ey5O#uf3wzIQxFX_}f|+5Unh#W{fk-?MiFY%1v!^~Ok#T8;F#@0b0I22zv1dRRU=E{M"
    b"yTROmYCh1T2CkifaEzI9H)I2VH4q#bEM9}fYp{3?7O%nLHBhDo0?;6EbwD%@2B#Fs0E-{kY6fEv%jSnL$v{>fxFH4uY#<8Blnhp|fk$HCrW@F92J+Bgq"
    b"==UchQ=Tmb08EA6s*BAHVCpD^!tI9HK5K$GmXK%iGw~q=-z{p=mYoBpi>X1+(CaHENBD8ec;_29U~0Ac(AGs+_9sZI)Sr7g&#z`43@Tm9zW>2gT5=Gf~"
    b"A>;O&XhUexYTDogzyO`tAs`Sxn76?1eiH0XdMu2cp%W0}ndzK-J$3?>JqA@}bEHrGEfQ48*NLR~}Sv9V~$Zc6Vq-f@>d0UxQ9PKzIi>rGaZ}Py>Acw-3"
    b"7az%DRQ@dnGHOw1qxaM00(V+I=EKtLN)OBL6FXg@GO4OYp484B|@4QVv!z>I)_<R(Nj5Z?xt1ZkQ<c;8?^h}8_dm;+>PuyPKD#(=u~f7v^?CD)N$vHr_"
    b"E7i03Cz{kwPao7)za5x+e`~S_gQqnH<zI4x-%Ng4>t;y0BDN-aekw{<x*ywee>2p&W9h2%u5Y87E8-h7B7%oB3N)WRW;Fy8J7ZiC7w7$Tw70|)K5DI3~"
    b"AZ#U|grjVB-h3_CIrtjJwc^<la~x+wF$@--fuSN;eFoNwU<n!wwO}0@%&UR27|g4|yc*1_!N?2d)nHx?=G7qfE>Iu?8)+~QF`m=hUu$=_h^8^{mInc7j"
    b"5VHS(y%jUV>S&SufXOJ4AWpD4d7#ZB6q{tu&o9Vaxi@c)91a0>omOMY)qPg1{xS$gZc7qG)3NDBc?lWECvc`5WgLmN&;(aFf9fHJD3si%iImu#$*^Qc>"
    b"<qUu<i-MuLY5UpzFXxFOhUN_W_vmg4pVyj&m^VgXoq(g$-u9AbL75vjisHKmY_GE`h-%kOG0#C79m=D{p|J1{K!>FMl8p0wyDHF9+7VKqv$u&w;Nw2#X"
    b"8!-N5r1*n)!<RUjS$%{L(T1IQ)_We&{4fs6<YenHer;2;f_T7jSlwBcZq3l?4Y3ut(^d53)$EGMw%1j=zR-31G=z@i*DRRfU`00sf?8km;@T{$TD95?|"
    b"3g*ll00+1)rngfer5cd|W?E|?H$c;d51ac#g8^KaPP@;nwF_0U0f@pZhiCD>n=4s?cAU6WJ5$M#Rts1!z$c;d;4*1z1)Gde$2(;^9ofnuK11ol5LXzVO"
    b">_|bJj6hc)G6I8vWLF?E@cDd*cm>LKV2}(9Ou>{I7!e{hk>8I8FVEdn-c{aVFDGy&!H#f--Ob<~#&gu}#Ke#YibPN(hD+Q|cN4tBpiT@;62zOB9TFLl$"
    b"cQ9MN0OF9fGk-?CP4<0WQp3H(7VZ;oWvR=2F_$vc{jWZ-UaWHcU%Yd&P3TxELn*wCE)`Tp@6INZU*lL?<Vgi?-uVC?>6r?@9yW3OyG$+og|4!X7R-0l_"
    b"=4PC`iKE64g1ew<jyoL}5<i+7c;{NP$E{PG<JR(jm{5sKkj;Ot38x0EqxdsGLOoy%i(gHQwR7VC*MjKLN}WRX1_oBqp<D%1;#BWY|l>C1w#kg*5l!iN{"
    b"I6^JMZ*CjVqLn*ivEK`mL*CK^Bjq9=nr(PI-mHnFcIxeO9DAo2Vp<2)JX!gPtbEul^lLke!UyW!UZswW=$L>ItgO>-XrJvPw=lF==6mt-7BEG*J@i4Q-"
    b"q_$LE98Q96dPIQ4p7f5u0L>EYO0pYx4Oedx~DZRx0lDGmAz&$bAC6Iff1|(`gq6Q@P-NZAH0PjgQfMg^~^CjSW;%`de_XK}Q+)f$CkHpvLGz{Xz`kOkT"
    b"nD_DSen|Z#fvU;)75_`3RFfdp#3G!`_Q`CY4BcetCZ@l{ijxmV72XJ(_OzrsD$MhDi#wzo#}z?uAcMvBxVQY)^jkWzEa+ZXH6NVtZo_Y--|}3j&$N82>"
    b"Kv<{3nLKTvSO>}Y*bsnHT~9f&*ispdlvL-NJPJ-_Y6Iomg6(Q(}pfMj*rQamT#eW)4C@vo5J)CyXc;{ZVH3>Znt~l!U1uxb<cFq)Ul_xubU=H-&tWq)3"
    b"PTkVOsap{nx#FWM?_>BdvRG_w?>{?_T$cx_57Q_l8$AydpGseDmz7x9x8AF?vOM-OBKa(B^5~(<>sBgggt~*5i0ZkV%KB1WjqS>^bcZ)BZ5~abi|m_w*"
    b"S}pOJn#$xB+dhI@v`Nsr@wTi&;20>$Nh(}7o(_l*_n-P-GxXIb92Wv^TIgk?`y_5?k9WqB41@U)?emE&yBvOUZ8EZehepU(E_Y@g2dEV};6_AJ}8Y|pY"
    b"i%l0hWvuw{2o+UhsKEV>6B|J-bE#b9<*Am{bn8)?oZ8=MLmhdd$S#%nf@Q$T-EbVFOb4i~|`drfIl0Fv#{_b|V)&875{q*UlPe1L?X@Ab+dgkdfm}yOZ"
    b"rZix9=$LkEck6KLaO-rdPHAku;HhriZq+-j9H`0xQ*qFSer~o3I8-!!vU0e!yOk#bH)@L`TnS*Bjf1vU6Kv4BHQk!}&AC^QSGH_r%}wi8J?a?Cswp&}V"
    b"BI?1y4>njG_Rt070s(?UPbpRx>wP?itbf(uR_l`NFeQSt5=~5-IN%#oU3~k`qFFnD!NzEy^7&g44=jDSqz`W@L3F>h2#Br*{kEdI^Iop0fO6YJz97)q{"
    b"{KT*C}nlY|d?70tU^NqY+R7s9Qb`u6wug2h+PWy-TR>v>q)yTDTQ}rLJ;#1&*eVzAo?5@-8j!lFs_NeAbTf>KLz%@#+|_OV9yZHmygq$8LKp3w%)EZp;"
    b"4IwV{Hmt)zrc0cVOZp6o>XIIM6rK?T6D`}-8OPeD(=sVS<dDQMY0d<x<5QPQhPDXK{+4qSY<9zQ%jb32%Ev2}ls@3^jx>*}~R5ye4}>CVNLv!};TkDnf"
    b"2Ou!Tr(8=!a@mb6>2;86JH+dA9<!bT?z-8bMM|5*UHxzSP_n+>++<&>hum}e6YT5}X6ZiM{)#D#j$vM3_r#I*HM(|~oHK-<>s3x2Mf^N3%@9~|@g%9r5"
    b"<2#lc33Be%+`7%<H;?Z;-kir<^Z18x!Qfp@H9_kUc)ksdoYwv6KaIdmTK4Z|e8k5HVSUh<X3H5J#m!ON9L3F1+#JP?CHX<HY2Bax--bjEzG{Tcki;pr>"
    b"^}~hL;r8A!~wONEk}@+k=ds82+}&3nXAkLNY4R#I06fBaPDf$5gfll5VRZtyE3i&O96@0G}Q4b6@du!2q`GUyw;qf+mb25rcBEbmOW<)7fIW+<&$0Z98"
    b"yhGQ%zJ;P0+f(Pj>la1#sH-$!?#lBeywn+xE#ia+@Ppu%b5S<>tKHws&4Or)}^2_RfcQUPwpeyh>cqZn39s%MqNBn=^6~+cE6~@Tf=d&dBey@Xp{nWhy"
    b"x2RI%j<nBr(Tf^)ItdX>?*TO@OH%(nE-IA)t;wmD{nHmWHoswpU{@CGgP72)`x?$y>$xHBEITQv~{nVY&4m!E8p5PlLKlRML$f5qaf=_p|1tF7=CeMa1"
    b"a)=%g&VjrMk9Fy=YT0aSokbXj+F*QXsH3cn4aI|(-(1)&vF6*`&!O_|stpXy4xhKz*pM=LuaWtN3KaiSpZg<Y@-CwSz-PN=^_V6k}LhC1TYu#UtONq(Z"
    b"Bc#XVnfBo?XX#u`Tmi+;F`aF@vu$^_HGRe1(%WTCXgTKamrJ*q#NuxK<?7Xa`pc)uWv9P<A_w~PmkYdg=h^N&YeI{=^_M%(cE@R-{&L4@mx1e!Qz;c%K"
    b"k=6@f4SqdJ5KxZmpe}T@|Q1vxmt8ri|)>_-5IuT@3}Lq=`N}~3+<8v^b>#i_Lpye`SzFZ!wP!Ox4(SbTZHJknzIQoP=AUoX9<6K_{+mz?%dj)TYK1BoL"
    b"jp(b602XVQ&e4dDzb-?RwhJ)83NybCJ7S$>Nx4KTm(T+HzN0?rA?yf4LBz&<skMpB&ziS#LP24oB#4R+XZm-L%6`7@@-vIvk<H5h_+gjx#?IhEziyj?m"
    b"!<9ga{r8(KeMgbvrprqckr^b@qcfeE~tR0D<4Pr_rSpCDU?^XYIt9ay-C!#LcgpCDTX2Clnhz8gZLqe*YNA|5!6<-BQ`j|PMVYUx2gi!EpA2L?qdjxNB"
    b"AZHv}V=!e5q@NgA8)Q81*s;M|&NI8o$sR=pm)|~pzqyww=-SRXCPApn6>FFm^0Co9^;HjGMP!qlfv7h)fr%!YGG^bB<`ZQ%x$Mk7VpXT&wPM_xVX}a1K"
    b"2C63Tpye#nr>PD+AU6n$<1DUohwI#dcMCAK+WLu4(>ZiFhYsh^;T&pukGu70s{NYe<8G}sp!Pc)n?ss)I5vl4b2v6-i3ncdypGM`*c2*ap-^r4#IY$|M"
    b"9X>Adxv9F%;;_zo2CPy<t(mehhuXHzYfQysX<_VIZJv^9GfG(Cyq_igxsw?+?DKbB|DrwhqLE!_8iWh!`aisA>{1qki^`R>Fha0uqU?YyKR2LJ()$cSQ"
    b"vW}Ge#Ry$bLc(pRQi#y?Xu2|D&w_`T?uI|3+3ne!}YSpRoGt@5t)ce+R3-|AScl{xep8{EXF~e+{djKVbFSzmL`L|1eg+|07ua^>=3V+wZgb?QdoE$7f"
    b"a_zU&{$>aU-$`pBYRu=@S?S^fDpu=)*5zy1?geHy;@x3T*1cV_j+|7)!N&Y!XR^Y6mykDsyn<!7w^`X#Ghf5z(XU$XjO`h4vdtUj2&^YYJGeK38Cp76C"
    b"l#Oj0T1Kk(vFhOhotFroF`W;Lk935FQkR^k4_^()fF#QguZxN}xbA8Y1vtNSWL$QBm^}+OsVVJ5qpICkN;{tI)Jz0J5dwwZh<;m)U>GMl5KtEZ1_KSS6"
    b"`Y2CzzF2)QeUz&QtIsZ+^1<q}3#UY%8LV`ltUj1NH;2Th1i8LgeRkn0F%=Vci;4!OUjgx(m_8~S&jbB<U=SXtHv|1<z&s8BjghK##9)GD5Q_|}FQ!ka9"
    b";kDsA~oL$eK8@lChnREb73w$qFrJ2!SuVBJ~TexC9l#XN!Db+Iq}6zfC`i8O_rGxAv2keCiBsx4^8^egqxTE$&)4JB-zqL(#!^7&O*|JdJ_}R#FskhNE"
    b"17(8TBUE@MO_AvA&v9Z(_}v^rnf-nW#7u6=$O25bF-B&j#xl0g}_DCezboO*r8kCS;Sj^(H=%$wF{4M@=>2qY_(gj03RvoA^H_6BW_!VEQol`~sAn$$D"
    b"?1Ay0bPBvbdq(=o}=J(;p58qcJg5e^Qk50?*RPa^J#<8q?*OeQa4;Xll~H}O^yl>cGsy~%QJ0vt_ppG<n)q<q1|gE7I3Ou|PHKde6g<XM6wn2T?c&~YN"
    b"PCUpoVop2(#ZWRvQpQlPsoXl?%7vx0Io)|qRn$g7MIT2)&CEHAkOL06p=A?|kBvsU;cTQl#1%j~Xq6^`+u%s;d=|UA>q?sUgo`#(Pjp?zgSicG`8gJu*"
    b"E?lTli%gIU@5G`5FXZ1sp<2w63$1D~RW7vkg|~6xpjg;b7RbROU&X>jv8ol}Aexy&7kzv&kuHK#7PILBEL<$;7F~Y99V{^4h3s6gzKbQ^Vwznn^cKTlq"
    b"3JKi!b06&WVBjXLl<tyg{roggcmlKC$L{%z<#`d{rL{;&mRE$@vi~w^9>#fG{a(qE{KMOgY#Fw{`di~zu$rV{Wk#n?8jaE4%mmw=eGbfnndvl?6XT>FJ"
    b"OPZfPK(?Vk|HTEfRPyl#_+Uc3~7+ESnc|&%(Dtz5p7?d!7ul5D7zI^}+Nx2Uej4=wuScg|sjc<D$rl$ru+(j0qVRBEzJN3wUvnzI&nXE|%Jh1WAkK(n6"
    b"<MP|k}r_u7_`qhI0uT)0pc9+ZW4W4gx0`g>vdSvWiwD$c@bvJe>ygn5O9>A1xx!i&}TVmZE8k1wpR3-`!k-dfCC3!CdgMl7s4E3I<J6`}DgY&jdrKzfP"
    b"~^Er|$1QP;;J|s0p)s5O?R>#dcY9jzPlh<bKZ_0gaCa=xpwVAv&y3fXJx*6gdpkP<4@4<JonA&K_CVJcq;@vb?V6VVPv$4`_*5{k`xhWqv<8m`3H|Xz1"
    b"S2pwG2Ke2Kx7{^(Z~(^E#%{A2Oq<xn-L2-xFCdY&xgbd#Lldz2Q2UVHr2pLG*iG1lqp(~jR|c#;|AgwMk8d>TjgGW&^KU5K&4jjDxNl&d4a>7xd2J%l$"
    b"U*X9>d1|A(Dad;4!qHuHZ>|XHqDLlwDIbb?E_XH;|;L{tmw@vxfj2Wb=gLj+VtH`-`!Y+Of<P!;BSmW8!dbjpJvv{O$Xi>G`FTAlq^$FZhG-%>GlBjxq"
    b"KkKt@(&4a0A|M6!lGtwvAD9Q_#mOl|KRYdB-_e;=KX;yyFr+1N*!qFyb??U*CcK`3Hgh_WQv8_*;Sf_J1j`4_^EL_TvTY?-#JYUcmnRYk>Xr0`}(%*dI"
    b"Rw_V)|eUoT*P{tVcU7qGwIf&Kad_RG(J{r&>>+dHto-hut{1opX;pMm}U4(#t2u)p4c{qhd%k9S}{-huu04(zXYV86Tr`{Nzh$2iMneFpaTJFpL&&t-i"
    b"E_RBl451bEr{u$WkP!aFIK1e=K>oc$qlF$8vBzOb%LGn4#Z-ISI#60*tuunVyC;AT92gK)!P^Z5K_5tyU48SWA%#z;&`-Nu0>hq4V^$TDh)SjRUyd$Jx"
    b"g4G|t5A4T>$yo!7cQCI8i^9a5kmSlvq(vev{w08Y-f<2l=0xpI)b7O8nS|4k+X_~ncbwzrz&>y^dUhfd5}}Z&*a_wP6JVcr5Yo6b6LmTPgx-LC-ZkFAq"
    b"<1|GzXkSr2Y`(fcmwu%$0gv`Oy>B{z&@9NV>97;pTIuoK72Q0{|(sZ-Qpc!`UBVp-3LrZw|xTpcs_Uv*wP-rK8I(-KY@MFeGZQ@`vmqu_c{Cn*azL`@S"
    b"lNw-f{Q??DOl<1)jh@<UNOf0Q;c({Q3v5zhA&U2jJ#BfPD@?G{XbfhrBPm<KD9feggZD_XJBkfc^dg_VMr#@4=W(bb%+ZUthpJUrQK#?hC{D0qk>M9>9"
    b"Ki0sAoc{BSgYL<2AnZ=&x$fPH@W1K2MwV86bA{q_R(`wQ3~FJOPZfPKD3f5G&Z%=XF9O$@|jk^|VEpMd@K3E1DCfPFE1abumF<#@54!2bFK?E5W|^W)V"
    b"L)O`W_I>kI!^<33+J%N2Od_85t2t{1z1?>AR0qQ5P@3#yN5E?2%LoZ-oxL&;d3G5$lTz&%fh4=gV1ndj%3phW4eUW_KbWdPkhn^U96Qgdz+Fe*%NWqlE"
    b"p!$OL_;+5wzIzV$obEZ@bGfH??+NU?r*}^e+Y8tiv^U&gctuZOUnJiv5-EBC`^V|%o?g)t*mqB_XozeJ7M0-@4Z(2Xg(AH00`^7n?GIvrMGWu-?7OGWN"
    b"QB{TJ&ySKG^k?g=A1(A!hl7{=mqQx-Fx4b_icIK^yU>|UUMtc3h&$NM2(6#LlI{vB7tSu6PEtiZRiGOuakipnq27Kvpj));eDTuU|<pHE&F(CJ&S%o^E"
    b"A`C)w68R5}qYIOL&&>EaHJh2VoHpG@G+&D{bBCSp<8FU~duZE#X<hI~Lxt^p5F4EJA`sNU(@G6fuV)f>cD1N*WfBh6SYkS=VAopG(@GbupSGnl=UYr>K"
    b"6l-2(gF)~!0Ei>P}MbuXgsMTlGE!D^bcZWZDdN2<z!svM{W?pQUmKHS|^$hrza3;90$-a@`r$hQjlJ{;gmfGU(!<seShx+*qU#Rjc{NxMY#1@J}Db&W&"
    b"P+PYQux;}ENUE+RstA2K!<yN=^*cY+)D)gFHQD3WC0_?lhtLR=u_bPOwS4VvnP_l+47b?#0RdlbSdlfp?s|cYvv1!HgeHO!KF%BHyvv9myrIOaIJ_~_g"
    b"GiL+rdo;ri1b(Z)FI<YizIeVs{ggcrBs|{uItA(->D7^Ls%=nx_xCPMf%+*>KP4KLK>hMAE$`CuE-mkp4*R;iOG}{MF@8Mv)iG|RNq~K~3e<}%RgooYO"
    b"aknS+uLKseyuJEsxO`|@V*Ue(7A72NdOA>H>_bB*5K$i&o`*P`}-6Gm#W~BwIl)d#qE6x;ZxB6U&FA8Fl-`ZHNp^<@c3caL>M+9{97H@)p32ufa<uej%"
    b"zDNRx3xI^x?EyVBh^czGz_;Ej-LX6)mjk@nuqk2Ovbm?S+eraIquWYLN^V0TQupF_mTrPBR3j8G_Rc#cPJ*i5FDsL^8<4?LB_=_|@Y(r#BInCScgA@Un"
    b"oR-~p}sZ}EJO?`+;q21>`WBm$_uF#f??#KsN2Y0l&Aa4rVkH3RQj6OL}e(aqyG;piqD-8{ZCcr)a#8FJUU$CrU=-GBoz!{#V%j^gGhHsc_zM-aYt6gR_"
    b"enqfDlPe;s%=ZmEqb|c;ZsxOQ$mOjMNhoFwcOdDe9Lo8hoxH(@p=j$d2+@{!%AaD}|ZjRq32rLLeE1qvafa6yp0$|@GZ1*=HK-jR!*EC_nCT!RYxG`;e"
    b"6_ud%69FTG>Z}b3urG`+_P%_w%bv5u-j`3-*||A8H^b?g;dE_#=cRE>fC#XE5{nAs`(z!tR*0l^fA72_w;5_9Z9yw~@0~Z)rWtC}BzBsiHsTl6I*})Hd"
    b"=<k0*ca#b&dcyLk;5i(*hCJSIB*j=v|41fS|qJ7z5xNw#m%|6iT5;d;AZe#bIi8%&ZGeW`Jk~x?**A1v)wV<orSw&wi{$)<;W`0VWMY&eQ|yfY=dli5y"
    b"8fbRjnUctshA%dM|?Q{M(&>y8(0EfH||<gX)X(&%=j_^BWK#f7q)50aX@E-Mg!McUiRF3<z-M?asVbl&r!bw8Hz-PnJ0U@)H@eCMfM_?T*%dKs86Jsq<"
    b"+??+>wND1&ouSJUol+WoL=hSzk%Yr5ez{XlHpPzJ+mtTah0XfNVDM7)K9`|y{K!^HW^oo&0}aa|}_?u1sHU&LD|xC;e$_3Ex(Er<fJFM2PWE);A9O4I~"
    b"D5l(lW?P}EBc~(M&)+6}KmvFk{v<t*_$7xrW?v7JyQdZMULh_083#U6ytxQSlC;oE7Uc0cI^(m`N3$35{%MGmQ2G;cLFIRu=>d)4yq!r%xmkZMM?L9ZJ"
    b"M(TxD(B9sn=G@hsyP>Y#P}d&*^6-~Cw~E66?E8toT%EbAGh2h8TFJ7?$DDEms8@dCFHe8D{9R9fdD>gjU#_++ID<OoC;oDS-A55RE`r!a_|aK)xN08Gs"
    b">4}Tqy}JLcwgw)^|ECSK=p<9#p)fQ!!Wo}4^=5v?+6`^(BTNR{w2V^pNQ2P)NU0_fPFs^s}~X-j?iH^`!Jk+IG+x6<KcWNmV<)nCt~%6)Ql!pZ%EB(V)"
    b"YWF!xix`q-GdWBd}AglnDiTP<`Qj5pvhU!;l)YZC0yh()x)Axgj;fRj_3l07(x{8Xu=Z0}8M3z6iPN-{JaqIFkzbfa?2+?5Q*9a3&qDe1|jXI27s-Ay*"
    b"T&z9zuFpNNpV<{hqi&DlvSs_)aB21!hx=G+I>_Y<F{;pxNh^dYM{mQPb1c&GypgI34#X}ZoG2CZ6&vzp%%VBb%Cn#-pt$2y!thb!FS9BRf-fPFvlo;Zg"
    b"N$L3J`9gfZ6+IBcLhvBML>!cOl_nsK^HXNJ7pf@XbR#78>eLpcs!m%lHRITDkE2@8pUxOqZo5QhbMbB!+P=I~meS;(%o2Cw}@<;&tg8AMP$EIKs?69c5"
    b"_r$SjHc?u^{Bq!Z!Tjnc%}<)2bUzuQ`omAAsQ&VkC91#YUtR?X{?mW?@BfSB|BaX&77Ks=R%qf+AJhl9Pwjur|N8yk@W1JQ>;7;1U-(~sU<!D?>hsln_"
    b"2+9mU(?rmzV`DKzVh(`4?VB?d^KPF`5MpHe7@H6wSC3&m5-O$sIU5bwdbq*8qe2!zSi@#pRahn^6@e!u&?@jwdbopU*pqjK40tk+Rs-!U-|7ta?kUs&s"
    b"Y2O>d)8s^qSAt`t;hLUh(Obj~B?p>s3F!+NW24e~nMC`RTRZU;F(P@2`A&nO*SHtA6)t-@W>GukoYT{K;$m{I&nUEB^Xd{^MVN?N9pM%lz3b`r$48{^o"
    b"!GjDGVFKR@F4KJeB<KKGo@o$7Ocd-cQ5{qxmnU!D2Y!=K&$H5R^&jx%0fgXlG~&Om#OzB3qKBh&%=7{X^nzsC3(@<#$3fpA2`kr+pSC{G>|=17|(e2y$"
    b"SqUlJg{*+)xpef&^@qHahxSkU72+aPJrAMxor__z7C|*w~J)Y9LJ*9fNg*`%lI}O}d;Ph~B{wN>Ru==>Dn(m9@!ygwVQhiaIkrIAXihKOuT3b|$y8k~P"
    b"|EH1_C9WuXb?;AMItokq|9gK*RZ-E3!fX`3qOuotvM4rZad^tLQwE-&!SA4;JLTUkI!{S>%DGdJos#O5L#LoQCCMNErx3V>!70^E$!$t!Qv#cU))c0uR"
    b"5XR3Dd0>wW{N9QDw)E^6f>qYG3ACS9!x=C%KK8XmomJR)}>r7C2c8FOX*pP%2Ftn60nqYrC=+iRVkWEIaErVQoNM1q?8e*Kqv)3DeXzoPRemoM3W+!l)"
    b"t3BrG+RhE@|CJOF~-h(YlP5T(p{^g%Yi7XwgFJ5n4yk5`k9#v#_59`K+~P89mG2S>Vpvb=I7-s+@J>toLR`H;c7dYt1rh7D}_unU%~eL}sZmi;2-#>5N"
    b"@0=4Qn@Yp7X}&>C=-xwLeiCE6@RW{p2<pINEWigVV?v(}we3@wXk^*C;{MT@J&-7H~dH8iWHSrswd$^p2`r#z%3=PdGOalN!_(l@!q7Ct6y<O0LFtdnl"
    b"}To}0vm)(W!;IdGw_0z2j+D@lttKHfDY-i?9TF=$O+0Z+emG`W}YY{~2Q-a%FR@KJ%a9M{P`tGvOD5i+ZN_{v2E=yTrM!W#aFU$B^RL)Y|_y;bs`dsjO"
    b"7mk99K<3LrzpRZe>y?54To$3je{fmI*|L}{nJ&`*T$mv*tG-*(+bYl2tAn?_EYoPIKudjF{Tai@Wo=rrgI!oaE=${4%+Zpl{S0U}IFud7+z3lXV<EY$f"
    b"@kGnOeL3<<t-&mI<bp1ftOXpEvjm*JWEVtMY$|2ZvA=76_eopvM8>VBXM9}_%kl(gbPpRWra^HEf@I_E=x<|*1W8{XQ4xEFP9}i@o`>|ikGz~aduu{Oq"
    b"bR9tmF#Gds!2iK(Wi>l;q#OhN4P2rEpR*@uUg;xFDS_7KRsolFQnnRz1grb6K<3%9hYimxa)+J38q6RsqDYb6FeRqOo{RFKd!o<JW48mI=h%b6HUvK<c"
    b"vgFH6hIN{!R<^>k%RW?B<?TFjn{0Sdk>KRYc_Pq($i=~TQbTe*&@MCCdxLP&Cli{<ELv09d-mn9&<E-%6-FO0mGHEb<6OrX<cc}S~sE{nZeSH7I0_6TV"
    b"U*mo<}TddwH^%kbLBE6;Ptv+wrc`MCZT;8hkmXo)Ryrtu5mSy6t3~xzztH4|S-Ma4<e7DBC#oevvZXtJTw_CKG#-i*@4we=#)?!Z!uUm1Q#>(jyR3BDS"
    b"w}d(k->_aeU4_;0WvNT6%@aU;ox0@n6gju9IgM4yEmF?$&J0wnO>R+gtC7=mE00@j+$!Ui7pJj^xD~@KA#O$RW{GfXgIg5bI^Z<c|F*z4|Kz8^ja+dGd"
    b"RwL265dwuwk&tID!1jht-x*RZKgmAY+F;?GTK(o?iSHzVsv)2cD5z5PgQIhrbdfocWYr=&bnFO+LG4PthR{tvTn5ntF2LOacZklTZq~U)HKs-)0Ua0d6"
    b"bksrKC^o=u<QL)QUdEp-)lhQw91|e?C>8PnqXa-uaYuwmlV_Px<Ck%Q;VhX4_MA`BY#&Q~Rm0d}=G7g2|_P@+qYpr)aY6I@OVF`>BSkB2Z7+<5TWft>B"
    b"b5J{62l<>Gk?7h9D0R49H_Cbm75i1U;lwmq6eJ+*~xPubvpiU*%+!KX^Fnuf(}PbpmQ*t7cYDd~I4{LWL*_Z0Fy1$<RYPKn;5ow(<z0K86_-F9m3o?5%"
    b"7#;)zDn|n&?s;87wE%(&LRi!!AbRT7KRc+cSZF{QTp8B@+6tq2sY;BJcl&4bdDNTDy(w<VZDn_T+tjG6xokHKITJbnFT2<IaJtbsMCD@}yoyxD4kL{=Y"
    b"Yo2<qw!S}QXw{s?qjKv$6<bfGRy8k=b}GmE8%|y7;cu8~kFy-j%=bQ*Q#e*(UuQqs8b>~rWT#JL9#!rrZ}yO>mNxCTr=ssEa6LWy^z75KE5EBH<m)O&>"
    b"GQo$Vfhr6z4TNpS5oVIr}h0jx}oono_N$ld*)IPJcZ3q#bAYTJvGj^=T!>V?RmH7Rs7cNc~5Qa?RmH7Rp{!Jzgv6YsW-eW@w<->>h+!y+*=*<)PJ_Ty&"
    b"3f`GwNMB=<nA4A8Oj+cnr1au;(jFb<<yl>!Zc0%X-G}jB)hbquzSPIC`x8Jndbn95_{uPkHI|8Woq+#I;@O!Rp11`m{%-cQw7MrwVmiUO9c5R!45&d9-"
    b"TCRkc}FxTpau33cD!ts1VC!<*8tkspZKr|!AjQ#BQL!)4aJODF!N6CdSUottOZT+_6AR+8%2I2~wJ)77DsX6D{QNmprCHCBR|O8~vy<D|z?(LKulQTLT"
    b"s?V;BnP2RH{l^w$NYDYIeDme}aTDN*F&1-31%TcM7MNI|zls9jx%dMZ4@L4K!w+<Hzt^z>qX}KcRT(c9<y1!SUoN3*wP{Op~y;4VQ%9f@^+J?s;XU*Xg"
    b"QJyr_%{JCqe7G3#_{xwrd=|rJq4a2KjST?rGO+=z%a!f|Wt;_zpZFBi0I9i4yZyvP2#&(bln3|1#U8cnQA!3K`m}!HFJJz0mA0ldXaMw=8Tc+U@Lgu$y"
    b"H2(CrUYoJVr_e5$G+(iX#K<^Tj^R?{@u>AX!4V@p7J;2hM-LsQZAkBGwM!Fy{UzFBV6-^tGuwcfYs4*G)Hs`?{l0Lnf*jHsHp-q)gRsWm+pI7EhCO8Rh"
    b"_1q(^PSq>P<@*e(6$Am8Ruc&ZX9rvu;B&^wQ3f&efeZl`_uy&OI5Sohnh+DKg(dXIb-k1XoMdMPWV5Kzf>q8SeI2ZM4s56X>q}P0_##(a*P^(+9fxgAV"
    b"%3jCz+D^{!K-zPGb-bghVM{xX-|b&A$^^?|M?pi}-bg~MeQJ(ij-GhL$s&#>;~cRrV&e(n+zZ06Dtf45%mSudVtqBFQI_{*GmmpSt;b3EMbu}t~foTIx"
    b"dxbDJDw>#@tzvX&!c%_b`K3zJy-ZJ&W-TEwCRCQ-tbK|k<b*t-H*GcAqpiNi8u6<p8JCpY1H9B7U@)}*+bmvW7>UZm}a<1&IS#+jfX1}}Jc2?2FmLs?h"
    b">5dK^=&Y>W$9v@>qdWJR>+Z6;<E7J_*7f(X+Ibx3xE>xSJWiZ7x_8OdfG+a8_4lN`EBjflvnR+It9JMFx}39my3EhBus=(A?hi$^X?bcxEq&PM&00t6o"
    b"-VQhL@#qoTqc*e%r0@a^vvPxGt{Vcc3)<v!z7?hzy-T=%^-Xl1A(?l#>;Si8BN1MJEj7S1I{TFb=QKRF~OC-^T<%A9nK)SurG7Y-L2Q+tTFmHmIiI0S`"
    b"NriLYo>N{B9l_gjNTSU>`OG#ie`tGN0Vt`Wue5;n)|BML``>XY}2A753Yq<R4R`hBALl?}O`nbH!oP;F!vJi$`8okGzIU^r5~t)bw;QWAw1~St!q`K90"
    b">pdyMPovHktZ@S)B&_B_TB+hZv4DQwTK#5U90rOOz*iLHj2uqWUqzD!PW=^(z$=yvHE#;{^rHL_^uarJ2}NsKMF{&MB8Ios}*@ntc|yREj(w%ZO{Eher"
    b"6r#)~2N8PR8)z&***-h=VQyDw$dlr+t+oefIi;9*{^HX5Zu|38e`t5YJHI=1PW8x$Y&SfRZyX9F=&3@*lxGW@z{l|7_J3kh5Z95v<OiXcEMe>>&&L*hR"
    b"-D*X0MKi~-6lrmH<uZp?s%)IcOy$~S625b{^o<G9f49fB<QWOoxm(XTJ)<j&xwK+w{+SwlrrN@^M_DZrBa}uduaP+N%Q}&Fi-eh4U`#rJeM$qBrYkTZj"
    b"8$5&{GHDG=9$2Br2)%36Z6=yID#7cjE7N+@2a0${_$?Ty3~%A-cRRo>pk8r@@Hy`SVePJ(ZE$SX=z(nYSh+qyxV>3V(zcWOr6=XjabRFm1+6{bH!xF{#"
    b"ApPy=7?%U#{6#J9acJXPTuguXwlG!<=o+#(;%QKMBuzDUp^dXfrBY=1{m>4QTcd>lt2FFuY8GfIUvDoL8j$S<as3GPqlRo7PJc7F^~jxU465x5tDx-Dk"
    b"UxhB>v$wLA+knU@6uFLMoC>zMl<2EOf9#<+O}u=Z)`^I9~<Emwj|op9}A2h{Snz0dXpOa0xgcPzYP>U&E`vf`KvkAcu%r3_hGu@+g+@0R|yv{EgS_uVa"
    b"0YlB=~CI`6Nrss*Pu#DejT7b(MewZ2g+}UdD`q_ja-mUv<;n_a-t(354-(?N}%#rM`(_*V@ZRaB+|1Zn*-L3n(im^W5-THf!2^QwN+od&A^P|$hYJ7LA"
    b"(NnYd)~2yZ(1>}HBLF^O<<z)IZ{Jh<D1g)5@|2C(zl_$$0P3E3?4TM#HKi_%r`mKkv3Hj-_;;)Q^H^lJzuZ;--v07qRDGCHLp!R!B>W{l*&Y6p@Rx+9*"
    b"U;D+5A!OYsIeRNei`k48RU-1)lWP!S+20Z;sGSZ6=qmJVY~zw-rX{mgD}%8wDN^IcBplPqd0V;1<32&YEjkx7LMN_HuP?pn?g%k=p_nAZZu7<+QdR<O{"
    b"hf}-;I%%{q>#%80uy0_GQTSWu*4q@&rRmRH)?|g?$-(eHn9o8ESnQVSO1`eHl-E8Ag2>J$(h>8RlY5#mM<^WoJP2WgIjnWX`LU4o78Zr3rP>@TrBfd>q"
    b"@h^LvDQ9%HrIW`uh>5<_Vm>7MDHT1AX7z6>nBj3>TZeX&|OQcG_-`Vuq?JGCZj4ane;SJq>&)<msE!a!e4*c^e(8&_&=NJm`i987|JF2i*%qjWEWbFTy"
    b"{zT4(|o>6wq+oaRDERJ<q6YDav7Av^#yYIDu>o~H+)n%aUl{$RVr<1NVQu&!vtGM15!(H#T`rh-Zo24rV!&on)SFxw_+k7sm*TQ;Imt~}|v2$Ho!%_=a"
    b">PWCW)Mb$A-5x`{{%`fGJXU_6NGcW6wQXiREb|)5m55mAkBR<R*qsbdb*Ae?cxt%Uc7D9v<v6U%F?E+?*)GSBUE1-kYy3H(nEaU!GrwQZd3vfMT_>_qv"
    b"%g<B24m|TT_<LeKgVW2&W|{DUZWxTqb;|LeRerE{#lNL;CL7Gwh_j7{Qmpwa_+=BSim~oh+{f6Adx@o>~enYF@zdw$e(^(4deJ7&OJM}%yJBvMRyP$h~"
    b"tRRQ(#OWf6j%)!x?e>B8oj66z9Wr+!g!yE{=nsJU9h!fz@@c`f!BsEBvF6zCMVChx_6@v3h8Mdc6Pjc=Jsz%b$m%<Lueao^3z89|wv!d-ij7S4{O`(0|"
    b"zPElP8pz&8H0<0|or>NrjjZDaLeRIl^!7V|h*^n{)WH2!!$O$mF|hrQd_GXB_G>w36Y^z&Heg+IrCa}3gTYoWD(%T*ti=Bn$CKrg=#$E6eVcw}@2)OdJ"
    b"ibX`5Hz(#BF=Unu8I5m&A<hZwv^|l_9EpD8%?YLN!a3_|EKmGW1j-%%IiOkb_ozN(~J;&Xn#o64f*Qrv%AMf?ChSp;OC6MWOhR$hq*`H`7+(O=$cAO)}"
    b"c6kbi@aOn_W;w2-!?eufPCCAdHuu@(c&S_}5Gv#@>s-S+*RaktXb(A&Km765we78Idmk^9W5voF{Lyh@$j)`*bog@)mgivSIUExn0XOb>%<Kl(;Hf(9s"
    b"dAv3<1##UxKrTbI#n(B(~eVX9DmkvN@;Z<&PDfAdw98yQ%fEG6rSLZ55S0(>x8NBM;AnY__lf+XV~$cjpHoSQg8}FT&D`ebxJ>6Cw$~OF(cOr6yeV~-#"
    b"orBJ@)n3sEGCO>r1hA%u$4OJUnY2WgjoxalV+C6d#)-pdWuqcj-mo#qqy6@C>xLPILu-9@LV3u%E8q^SH*&Eg$EWk8-?hWuHHJJavwaaiFMCeZ)iUi%1"
    b"5Yb4L;lRcJyK&Y$C;(=v&7?>PA$zP^J>Y1uzf1=k5BxK8|l&cE}=XFHt5i3T`-+WB+%t9kr^E`Lro{_CXR=g-+?JzR#zL+D}$*WvkdP_A2<{>w-C4lpN"
    b"Rhe{>+=NDi81(<&U=3jvM7hwJcn12E0Ux4`+VEzS|e*xxSfcY0-{sowS0p?$T`4?dR1(<&U=3jvM7hwJcn12E0Ux4`+VEzS|e*xxSfcY0-{sowS0p?$T"
    b"`4?dR1(<&U=3jvM7hwJcn12E0Ux4`+VEzS|e*xxSfcY0-{sox-{{)!-kN^EY{|kUQtKECPz2~X>VKVL9E8e?j-u<`y8E?}q#~9YPl6HTHtCVWnx6t_0$"
    b"Dj18-p`H-I+N?7OLwZW-#zEoU;gfAP~3?UtoO?2{`vQQSbgw6mQKCX!7{Yn+FPOUZkA5bm0Rlk8Mo5pQ7kIBk&6AEYMJn;o=tH<EGT#9BVjzorh5vdnk"
    b"T;=t9r$JL5=cCS=+noP{s~tPFkkoK6Vr*c4Y7ZzW*D}SUl_E!BE(FVNRkfL{b6mR-ONh4RBZ$WZbIseXX|uUl<DRXY~CoyGP{mfBVn1d<qWu(~tg7Rr>"
    b"S4x1GN`D5WL_cjZ0c;7=FjZ5PPE4^D<+i(WQ==iuiC)J;8w?0=@f%=0ig3%0ub>BAp?J#Zu6Q(3LQ`62gQx$cQzNB;On{Lg>;&;Rw`{@b7Y2eoy?Y7=1"
    b"h9;?)eZ*t63<o&Qbr6u1eX+?>j4-3#yj)9T}lm(#N07WS%VsP)zQX2;c`XzD#1ry^hOKpHY%y2*rxDIh+U|eB>1XiFhWS181ADG`TtstgRU2p}WyMV2+"
    b"5MZiA(ZsZirb$@~R85R-6oo>N;Ml{U%W|87>=c#3^^duYI_y(edVXNU#bL+7fXNf13d#(!1>-G6C@8B+&19C`&{8ZAm_=D4SWKM?^wej+uX&%s@zj3*u"
    b"wpuu#bxg)J#Ni#s(XJ}+4z*Y{;-(ww8ry?^^2)0OmS&S7F$SoQL*>K`lgn{rFt!o$P%!WZKcX8HBvt;^<bT(Q@XTStJCtCr}pK?sZD6fm10H8ZNWvW9}"
    b"Y_zT8YpCg4X@BP~XR+@ZhO+XSq6S#96kjf1EOdOv}{*qgGI9kAh)V__92gRkbXGW%VjcPgya_5>FqebYMUAkt|JgY7bdB$a+5(=&`zvrE#of^Kt3|j#C"
    b"=O8Z4Gnu^x&APpnpAsS#^>SboFW85YMll`ZZ@nB0;WoY!KW(@GfpW@wPgBC=W$3>Vd@<Y$4QC5}#^4(kdrB~@#dSWd`#eVA&hRfH_lM@j8!ff8tqO5Zt"
    b"E`6!=VS^Zbbk+9ONxS^_5NGz=x)CjToh&A^t+-1!X5Q|DTIwkh7(B7&t`|)@z&t*lul%(gB$tfYrP60h@{Lr5&9jaQ|hg#O+5Z1|SIGGyD(#8^}QTNue"
    b"c=8SnQ(eQhf6M!OXHf12xMlUbhJw+kWGl$fupJ06G%U3ixoZ&2O-Vu-`qqr7B31yizP0Ssv>Sa$WxG*cUVXbEP#PLv!=`Vkx<+N4M)zsdyt+lw{WYvV0"
    b"tQy3qkzeWmFNTt8kADQ$k6CH4MSdoQnlcm+<=AV8j4C|iPW&>HO%>qP9q**J-LQ!vr(U_v7~L#LJi|XLrrYRn1-g<Fx)m)ww8%&^cTy+sjN3#L+b0g_#"
    b"0eL!<26oxW*DnkA4H)X>^rFS7~&W7Cbln_ZE3;*!gtZH!S&$6>q~s+0ZH*0;i!^TEndYCR)3#(MuY=q|r<C$Tu944S%F1+B!sGX9?V~<m-O#$ehkv%Sv"
    b"pWLa0_?>l8rk=$;+^zoUM3W|@u+&_Zh+-%rO3*rDY+lBPqpbZ|WDsp(AbOg0_IPp5-)I!LF3bUKKOfldc;J)qmX<MrtnojM()(?Rr=TNJI+K{_3zJMGX"
    b"x^pAH6EHUlUB=gk$4IpQI;vLb_F?4ihA1j=73K4dAl8(ctW0UIBxR^m?%p`tqG2Lx;4t7p<z8`>P%k+A8q>9zb?q%b>^Kx>$AGfQDPA}>7l1?wt%iZZE"
    b"9gmNt$U1hbj*<VqDx!0^K&THF8y(+aXI8q!X`vyEhshWm7CrXE@?xE?(lPhz%hr{xCtF8$$2P1R+Ztjzu{&NvS0tU<ejUe;{_9SE8T6Nd>t|r;(sk_;M"
    b"aT6(s_3@XYdtWZ=(DyM*kFzt%u&_=8@LQ_o$=lUC}W_Wps0Pgf*EKigN6G*M;WZ$2cl&lS}gB1SU{p+-_2y}BFbsA^&S=0^12`Sy$kkAOLz^)ra||ya@"
    b"PQ8LW{neMV!=T>-|6n7G_=3gXsx%9*u=K%lkGBrl*0B83>s{9~$%_OK}ZV7<3qY(gQ7KpvDYXb?a`8spf;~gQOWOMF$3G{n5Ik2R!1ygf_54--`(1ISJ"
    b"#UBMmyzz%VfANP|+*1GUBiS_8#qpxF%k2?JDOY~w&DyKt$SOU0`&fQJU&!-32h)UCTOW1x-QheF5E2R%Ul2G;5UG(D*NI<U13*yw?|?H)YDq;X2twF8)"
    b"MpzK)YY9M$99ckoI^3d{7^XNzu^V<abnXt(dWycy;6Jz$oayoH6=y{&t#S`ztEynMiVTdQ@xLFO4BhU`Zk8bBlADX~ClMtE-NH>X!nE-SX6=wp@>2sdA"
    b"5+};;MBAOzN1nKrCf#S!ee^g_w3~@pVq&YCsJxS?jtQSLiQCZMJc-Phgkns3&K#<-d=14{ck{%f$g1gXlF-`wc21_J$@HYRc~bUt9`zUf7oBFJ)97uUb"
    b"ec)0nG_(O*vBVDP4zZUf(j=7i-{gQQG_R$&BUxRDTz3t7bZs7iCO7Zt?%Qp^qxqcxs6iflt`bsIVDu-gx8;Vqb3v8WTKjMn!6{nmG6eJ!078J#}n;%GF"
    b"$0*o`|3cN;BcfCOv0T#c*P-)%!ftph<2Mg}x`<XM)kpRO!EO@j_wN4ZY|?3l(QUcrFkIR>dq1h`}VF6DJlcaT@-4Kd6ORT3D|ZU24IoFV;;9{duAGEaJ"
    b"x&(AYwW)=j;TQo5=a)-B!D3oS^O^`fuowqEGe3!$~3YZkq3A-NW2;RRQ|u;njiztxN!CEOH2wuqBjpyUgZe4%kKmS79;=3eIzZ+ef~#oV}1z!!_Mg%-Y"
    b"8nk_o(Vu7{@X=43JvuN0Fvft#NTvj)JmH1YImKNf0F{Lhi1`EN6g@lG9^IMo^7ntWlST0t23%{JM^aWMEn12_;V1f7OU0+Pc3wgQ#F%~9m9qzY)Yc#~u"
    b"c6N3Z#{*!!xUf4daE*oVU92A$QA&#_rNw-{5XcL5bYU4^!x(Y{b-Aawbr;6jg?n%zvvue%?B@%pXd%KE#l;uCLmmB#1;;`)Sd37NA2jy{?2C(Piwk&e;"
    b"UZa}A~FFBm)2r+vM@j{m^v|mg(Y~QRxC#MVqRD%7z?k;VurXIjz`~MuDBa^nXYF!JiTNZg3J}6h%D4qtO$1#?98u6FOfP}I5rpdH}QjopjfV#nPQf!W~"
    b"kPMCtx8r7LLz_@W9%0H{4>h+=aJoG50L!*5#_2_0htey_khW78X)vF%@B=x*M*X`DksrBl2b8>RHfH3k&wzhVpYUShB?#7LsN$JuL{ng&TFD>@391VhO"
    b"c?)ukI25kHHGYO#)5g!nAb^o829D0aLc(ie-Vg_^u@v)=1EKI?>k56uJjiQvvx8XLa(jNbzJuu*_E^A;w!ySXpxo^%N*?|gRmP8o<@w91%o06PL&&_;F"
    b"MP^ueoBMq^Mcik+oHv02M(rjRujViR6#x_C*Gv9}7#74esVp%qG*+#U8NNfx@n{buQgtieV8xQ+#M!*xa&#bo5sW&LqMtE#6nT=w-5g8kg?gseYs7C@6"
    b"8?%lO#qP$|2mj<yoh!l>B2cjz>>E4JW^`}H^u{%UMU;jOSXh|-HbBkY0}2hh1iNrhhS~=1-i$5Li_Ku#jHAsE+Kisfz}bwMjZ<YaL2gFMMzz}L=o`RWI"
    b"%887d}D~-42_K;V6(8>SOYezyN%AZS>kO*#b#7&w6BdtX`_N|kid-|wt={?Ak(m6vVl`Veq)xUVFR}vf9FQs-^Ao?El^Co8*{>Dq-<;on<c=;)wZ#KZy"
    b"eZL^AvOP)<^|runEH3jGj%6;*Hs1vr5=3C^s73eps;hCqHAGf`QA|q=nYESwn2RMVkua8}G#?I%Kn?*!WsE_O6XbZ)399tS~kxx#Y>l$G5RyY!)1HC>y"
    b"MN!!~Rtf2ouWc(&0UH;Yyol^v#q;F+UJZbs-PbYwG3H}*6673}IX{1bZ}2DOd%WV3A9jNgq#WHX32Ec#|7Z=6}1rSFDG-zXCsU3BAS+>GwKSv35U4ubb"
    b"(r^zjNTDbK$hLnw;cw?Xo#(ofeCn|$|okr^*|7`s8R!9SoGGOAwXoB^00B8idtx!#{QVN#Wcf&sy|6KfY@z47Q3ETvlZ=kRQ6kXtJi=si2AA~Fk(5isN"
    b"4Axcw>k&YifhH4Z$bmW&2$>*aK9DpLJAqv|FzN)_jr>la;$W+$;h&p>V%sFrE<of1VH9XQfkX;cXjuF|f(3pcn*zsE5Stz-K*4%n0O)Qoq4HZ`=*58oR"
    b"VYCE0&8Pnc@F%70eliH>;k1IP>KQzWWas}X2?J@3UFizq98^*5N?6q9!R)AJqpyLKs^f7_`uy2ECul{(6ArRsPi*0ECdGaKs^f7qd+|hgkXRU-VKN6XW"
    b"$VI#9^Qm1xis6wH@d~fnW?&p}<xZXhDGjgl~w3{kR**$-sUU_%Z`w8K^jcb|cjkcsB!^Rv<P5{RQXG-SALYLj*qOAj&!rpn)wTh^-Fvl3-mCtVjcGBv_"
    b"V8L<OePKnDp-VS)M)$kUkI12hkuNHlDqiy~A5r6W)}0;S__I3+y-$r@NhV$nN^1_+S2z{MRv)&UzAtWyG8TA*}DTLl4j0gDi<b%Q8@AgCtLJOU$I5G@c"
    b"`W`m_nP)Ish&jdDF*{nbZ3G6CCh+V)>29h<fu-pyydY(Q+L$E{+%yPjxIk3$Ii{(Hs3CQic;k!I|u-kx32`n*z(Jm0Bf#ojr6kzEM{RNnN1BE5<3J0;v"
    b"fdIW5cHwaoW_LI2!u1ld901?J!YT0B2b#>?aCrI}@NVd4Kv)K*KRk;x_fe3OcXRK;vPzOHSX)JMsVvO{=@=+GL9AU6uz-h>hFv%%%k@C_iPWdTDOtD&?"
    b"&(AlCd;ox6-tC)A_SA@W0AB(DN0uKcawKB*m<z?War7wi=7uc;|oFHB_Vfr!_L9ilAZCUuuQ{Sc{g`QN|dL>_?YlGNsLdjU`vvK2)QK*KN7i?U{#4im5"
    b"8(?b4OyDOtN$&(k$_pC+oKaP)|(RNxF^1=#+#<B$`&Th?9>?!Xy%kB=MFdk}EMpCHXKCp_P~u674IoDJ1eLQNa>uH4#-wnR$u2#HW@>sYFU8QNRhxDr1"
    b"+d-x4=lBAXJ~lvq9!t}78siC9WJZ^>FMkw{6!`NSTPgGYuiN=TvvgikU>i037$TC(y=7F~%5N>*6{dx`W(7E{SODp@@xf+txn-3{-OcU%!NCs_+6%b-N"
    b"uB({vZ;T^XQPCAh^iA^<G<0LT}iI7QFHVIRfSjG}$DPe1q^-Qv!Nkof0V4}1oOBunyM5-iMwS-`zuO$LSR4`e^;Ftc88BA6&$tp&85T7;;?>Gl^S`ww3"
    b"NRUJ~OPoH5B|llpB*G)n$P(vaVlPRQu|#epdRS7HK1qR)h>S%0N)jI=G;d-<Nu))hb0yZdMBPf3H;JG~1Vv&}Nurbz{VI_WiE5QBbTafL^578<3Eh*pj"
    b"uJCVvgApSt3)y+%2Vo-L~pv48{YBE0lpJ$DOmv}ic%sE5_yo=Us87^YoWvllc~2E@{v{#rb(PEQ(pjyY4KAQTyy0(Gc8sx8hN)mHBo_}Bz>=Q6L-S_Ch"
    b"s<UkJnFj5>lbq`rb2E&saU9zRyxUqrPw9N?OjM7aVATcIj~SjMXz%&scS<R?k>HWAhrD*VsHG5&<StZ>`s;%e0`+-0ko^e!YTBp!NOoXj}L0_GsbJ!uR"
    b"RX@D&z(9<=&^$&po%3U`ZlwjdV(JUN=4Rw>WB#d%ruxC(sIdbI5kwnq!!heyD7T!!~^ct3|%H@u(2`#HS2;r$$5-SFy$S2w)6u{?rTH@v#x)#<P;2naw"
    b"@kAUO0VCAIc2!PpuJH_^Rx~nZmm_9p9A>gKd%V#%zcGG8vm;gWZ2;NEkyk&YPmv>TsZ&~#?(fQW$PO`S6<p}umXgLD92dzi2XD-jR>?g}}=@u?4k58U&"
    b"=^icw_JXx`Tb=cuYkRKkxwhxpo@;xq?R9O>wI42izva2M*R?&D-sBRVE4(hf%1}47-ox-*;XMrRVT?lzbX&jWJq(|hPUjLnukd;4d@kYhO3{S$d9efoi"
    b"7mDqKkXaoSWEjx+Bft~OWo4CCqC+uvI}WHgnod<m0_SCA`WQH2!~ElO=(gO4?#z_g=LV7paa=LJfKm~y61M!?VjPD>7G2P7cjw|c)DrX6K#SIs;zqt_Z"
    b";py-BXeRD=^@%dv5m(_YC*+idYnZ1GA@c;~*BM9HAA}@QRvO)V!kR70F!G<`p%sNcN)Q-KwS*fg*NK`U7;PEqh|qfhsN^hb^uL$}o}0!Hj7+BZ0<TsCz"
    b"E=-0rzOPI#PfPb48+qAkZ6-nSuef)-It6++8#hWCwiOf^XeEyqzx)Zu+oO4Q+f8{W6!eVg`#>3y5tw`ot1^N?)jQMh%uC*!EHSfS-O%7?0aFbxRkv&RX"
    b"KlOD&Xvpma^omoDe<<nU{9l?;gJj?Rw2#8cALsc?VB|}}FWqB4nav*0OhY@7Dk9x?Fx;@MGEbydo)!mlkNRo(H)4J8OC=;qO!4w|{yuMq{vOP<9mhdd$"
    b"SqK!WCikc&_n_rC;aS47gl7rQ5}qYIOL&&>EJ}l_G^k30gQV2-Ea|m~rquL~rDqXQF`-8_p+`NaN=?s_-m&zKrOzdOF8Btak|2#RvQ!ZkFmP!l&eD_vr"
    b"t&ykcr}#=ty`B{w_CScMV3HZK*syW0mrMT3q!NovK5Ogty{ZW<)A<tAj{o4-MZYm-MZZxZVk86liPu-)Eq=(X!(VQvI3EzJ=m37hg+vxms`cISVhpfHQ"
    b"XwH#Ui4L(9p8gvELl~&9UDc`;8R@!p5yaU5@=mXcaBLUp=7_!UO2;)^sZp##A2FR36n-9#!&&)~yE_>uw!xoo<yKWA#Am*6r4Ct50P3M21hqQQsW(CiJ"
    b"K#^r$BExLcpd^oghyG_`^@eInB*GJPV`CnEOMrcVT`L^Z8PHLXV#=%Hn+99Y8xLhIJyR`1pFUM=s{@?I_P)$(4c2{bi<w!Bx{d$qk++k3UWSB`f%AX>M"
    b"2uN?2q@!lNo&GFv0y?5JtMakN>UxocD>{nsG3j0;qublmxvww5;Z(+X*`&HPlWX(+aLF-ogRoJh>ewF2ber!$qmGgdc-fzzPE$vrnzq;3bwr=$*9O=!G"
    b"-W=)8k=`8XrUAL9ES`9G#_!Jfy~q&~_EAj+a<{{+!>!Y;)2)Jq*bivk8g31@auwaV-T(!%ZIN|WHr7~$yA@Z&CR$Ao0?FuBxkZWDP8fSNNeICVZVk7lT"
    b"ak+0Szfw{mS57misn@`uR@}-H?N|36|M`q>w@0Aisn@`ucCPsj&Ug{TF&JdmxiKst5@L|?~d`_y^2F$x)v~i0u{imUInh)DlJ8uVw?ODR{<s!A;O~Dy4"
    b"9-~UWGGzcV_R->>bl&HNgmN$bWJ!iA~dtfQUC+!BDS4&A(5tLWHwVuL9FRHRTBH79{PqoXa^~{EF7CUWIddcTVritH7C4O+rF|N3oSiWn7qw1Ul8N%dK"
    b"9;@+y{BvAhaLw`oZT2I;n(%h7Fek`o;Q=IYk&R<FX*-PQ0rW`Vn9Zt9Ni?&$80?(XRBj_&U0HfaehM^m@&lB1?BK|zzL9d4a&U2a`&J;d#Ht3B3vygQF"
    b"~=ke}5-krx~!D!vu-73eMKI`;Zr_Va=vFh_(eZH&DciB^8SZ*Z|Nh>Xe+DLwW!RCQ|kjR#1>(=4c=~kIvHTj`6U|<+D`ob2P-5Gp1gAZqLV_|67iq8Y("
    b"wAjiQ^Q`YS{_=&;e<Ac=2>lNc`teUi=<B~ELf^g+`Y(k3pNY_yUn2DLABE8KwSOW)zyH1n{mP#q^!*E=|CdMT+rJN?pMMvGe*85Eef?tyeU^8Ge*Hc|z"
    b"kh(xw;v$%`{xKf!KQx@p=W29Zx+S>F$g_PRS|`w=WD<=lQrspAVN>6o!}eUe}>SbEVD-VjL^f|M}0@=_Y0vPe-NQ>?+E?=9--&vgmr@W?so`1wY7MRh@"
    b"kHg`uUE~#|xqF?+E>TN9g$s02_PD!b!WB!4@59q366I^!yVV`hn2r3!!iC2t7nSXe|Qj4WVZPd@Y*vCxjk#`iaoj7eWsj&+q%=2z~n{LZ5#%LZ81v=qd"
    b"5^V}zc6vT_0x`(p_Gcp>!pPethGA4KTOKNg{nUn2DFh0yPJgns_}5c+r_^z((#w|9h|?=oDF5ewteVs=?5vu_CfdLi`lh0u>bh|rH;BJ}(J0)(FHeIWG"
    b"nX9#_NN9fl(LZ9Cw^p<G*gwSJk01W<&(2o~F4=xXe{6Og23!&dHgucBH`u#%aF=GI$KM;C8gJXu|`YRB6n0YNBV8{=Io`1p}<7FYa1_=FlA@qFLLmh-3"
    b"3koI`hWN&#x>=I#aZD?0;CPr^HzRa2E}sZJyTEtjP}%rXHUn%k8E!y}jkR^7k8hUx8+VGS3^#M*o|<l8rBTl}gJk1F-I!Z9#-dGKoQ(~DyeQD~!1Q4Hj"
    b"0zHv0M29h;Y7@#_c9*t9cY}z-p1~_85NsRu`#{wrMYObL8B2@#L(DGvnER1z!sbFu_<e_@v816w$2044#oVtu_<gO;f-NovkusRo*V9Bvu@m^&fE-~t*"
    b"MIa>YHVx*%miLXk&ZWjH8VMW|LZTZ%Z}uGnl(KDOWdI-^N-?_7%W+*mc4Pn9nz(Y-6a{3^mg=ZpPc)@K5drVAp2kZB)d~@Y|R%He+yO%iRpb&H7_A8aK"
    b"XKvbE6gPs=d!%rWh5l51@;)@@cNo7L<_v)m{N8+Kz8Y`3xWZWPUpS#9IW*`$5lpkN#AVKb69B*$hrZ@fC>NTK1MJSY@Wb4c#ga!RLWoSRW{Q=Vbt=-Ft"
    b"h=9k=9Q=(`Egv>?&1U{c2kR~YB5IA^)1yQhy4lKlhMjJ?mV0{#bhae|>;O`BL#ldnZz{diZG!Pj<rlde_1e$LEkp<S700IdNegRfW-WwVKc7706UlUsf"
    b"3#>qs2`qu8xeV0gV7(QXastC(AZ`MWQ6O^y)HGOw1$0^9I12QfU>zUuWdSA<n2rNSaj>ipwCh0a36^PrYzlOrKtKg9<6zYmq?8LpRiFh0@+x3Z1L7=Dg"
    b"#uMPSk49FE3iMCXfv=v2ZAh6ih?Cx;ARREK?NvDpcw_hg@M5!(A$F)b-~&%NUv&c&VWJ-)T2N>3ItxD9tG-ApdJOPeV`r%)&&!IlIMno!}BxHi~>m*Fl"
    b"m7}4E)W3_8-W^zyJ{l#(-K4sMSC^1_rA@_X*UV7+RBo_)&ID1xhj}z<CZpFM&}D)R{n&2>_J9uyr>afM0;@3|60kni2@mKsgEYlE9#08qq)-2^5jQZ58"
    b"MsfhY}fj0NgPVCe|tX`p!otBxS)TcC6VLNySoftNZkfdq(aV2uy-jX<&nk~NU5fxZ#w8-c|&s6-JMNCMb3NEsI_Rsw@s0ICE^N03!GU{!)dTY+yY$UqQ"
    b"i9>LN#Nc0!1e*^U+U|)kpO<<@EB&&H&Nrgp&kE8*_^Yk&Z1lmYoYYBvEAXEb{z};Zd=eCn4Es&>yJPrH;!P+@MSOQTRh|)k!3Ba~sDQ(u&0E!LVU%{d}"
    b"5TJno4eT_*N-2<?f$R({HlaHKu^BoQu-ya};Xq;rrM?1nCa?_$!ZI)r2lkvmP6jKg0F(_ZJAoxIFz*BbMrLIV{M~_}ClHK*U<@>#0CWpvVzAx{B8tq~8"
    b"aOF}7(&yxlDdor_#N~Y|5&mHOZ1^c{*f$<hMnPm5q*h|%sj7&)JvpZVkt^uh7y67ILeZ6p#+-EBCrq4j9V)abBSR(adRXRF0mse8Wfq&0Oz6NA+s@7Cv"
    b"q)WwIxwOiAXbZY@$^q0YQm0OJac%Q&S?y5<y1(Fz9*SaW<?5iH9r^U&$gau^*UgHqp6~>RKk9O@vk=v=Wa=qJ1UuDzQr?Dp(?_5>b`tVTlDiky42=mUz"
    b"Y!TU8>U5`Rh(-ebPnB(gEFJ(##Q5le}CB|+a3iIhmBB*rlTU=m@Jpl`{NELn{uawzf1CFY65L7s@91c6BwSjn;~(btlY$7Bgbk~kXPL7lTmN|ZL!;U-F"
    b"3vJ5gWZX#|H2qszbBu<({(j;(f&f^f{9q|CHY!ahbvZzUH@QHj$)-#Fs=57|?e5K(X7lXw$kt)e5CRxQK`dT7T5)(+`)=5;g#CVp-lEf>RXlaQ>BoQNt"
    b"qdZa2NK;3{JI(?3mRQviwJZ@HiRUNL$P)WnqKqYSBQfkJdYD;z6BR5G8K&<|7Bz|Dl}L+3S|pBg6Z$5xHi<3Q%)W`IJW;Yt@teqqL`InFH?hbi3mudGC"
    b"gLH{r4rj*qDCc-a?=1Ok|A*-CF`C<Z%TxMiGdTVOQJ0$2uvoIfILVYl|&dO=DS2QN<=}XC~pzv)lpuG*f8o4@VxK!VhX$!!Pla@yc8i@WC7T`c)S3%*j"
    b"o{MD>}_f5grzQEyXkH>?~DKSx<M-=~;x|iazh6^RraXC>T?!XRMyFdPWhrA_7;0U`zFkRfJgIXsMpDiG1rLEzN6e;>!9;i;zqak||A~T@<#6!j>k`-t^"
    b"oyfp&4YA}V9@V_J_a(5_3hbe+NY*-uJjuzBALEq5Vvf!NXoq`QE0*Gb$3q`QE0*I6t!Q^aP9Xj~DED_y_y@P3NLmf`&ri!FL&i||Yt-cLQVML@0y$Q3="
    b"bWq5VNs}rFqA~a=qbwgZVIJOAK7BRUZCRe7o{xle2itA5<5d>*SOld1B@3WgeI~}`4Sgr`m73?0gek(nKcXD|rMP$qJPA)?OmUnWAe~Zi&k+~vNQ-o@Y"
    b"e&Dj~C(Co`4=&4dE&GXn;UXwo1Z9h8jhUf==Y`%q*Y;f7b8XMHJ(q6dvc0bDxpW^F0h=OVQ*<Mj?YXwsB`#aUWsA6M5tl9EvL!rMcn`ySsF%5j*%TqVq"
    b"PMvS(UmwnfzK;^UXcfz7l1c-Bz<0K@QAQY(HUKYZHmxr(J5VoW{W6YNkcg>;sVc$%^Rqa2VO8xMgE~GNvsVDJl|~v;M>9G1?<JM1?s9m-2o%2=xi08t;"
    b"!JdU&F||r+}{DjkP{OB}Cj0F;Ru#g^jDQaTPWetE)<nDppsO9#-?L50rvz=d|t_2b*_KugK6FC|=?DZYwI^4mK|g?-j{fSg8|u-aX|tgzKt7H`Sn<17B"
    b"1n2K=I}h`T6w7dY>N&0Vm$3pRIQkS^HV1)B}GfkhLZ7pfQ3S5{PI1tga6yn71ji_umw+JkM7rq@;&UQpja8?$^@>udtgyQlX}DRFoXbAJQRyQlX}(5?#"
    b"FRYAKt>mgW#;SF#w#KwA>)q0w=?l})OFH~<hz%(2{`EUS`Dokq)P2hQPcb^V*6KKWeeLCWHRow27A?6qdo)?=xG>uP3$xxSPS)OHimL-|94F^Dx0G=0j"
    b"_bi6hRKsejVKvpTn!3k9bj0R8i!$LLC3SliWx_#As?c2(y0boJwLT`TP`zgnsjcBz!m}7qQw^xGGG?_hCh)vlJ&V$yhG$V4RHZ>x8r1YG=~=QJY~HQjv"
    b"Gk6mcTDuo9O(=Tv3buTdROy+NZv8gJF8(<*%bzmxVw<Ea-b;(nsPvvg;s1{JXl?#6;Y)k9$dtO4a92(;>oxG&o^7SC(mLKO*4o_=7m-;UX)t>!8(}LI+"
    b"#@krdkJ+)~%w{Rg_xIK_-Sah3BX6e6<y|5<)iY&N`UYI+)cunAJL%)jF899q!8T8S7wH>tI&vU{>p3p3LvnI+)cum?sH*wGJlOyju-7=!P4pCzu)@Y~H"
    b"N`+g-e?3v3%?*9@|2vRWcHv>`n2R-cH0GtI!6CSGes`D!)HYBkK0T%Ojg!tLq?ZTQ@$&t0mkIqI9E-t6-TMYsAyrcY!ZG|eY6eInB*GJPV`Co+8^a$jb"
    b"u2c8#w_lc+vSQ)cg8S~_?r**4vyFgf5-mB%kTHY%)fu<(VmiNl>ZhcHzVL9)W<6Qs<Y~HQ?pmc7v_o@Rlb%3@HXlL);_TFvp-S*yX?=^s~89-;Ye5M6?"
    b"Py3a#e{=Si8#+1kY29kS3j0+Yp3i<IWZQ(!nvktY_JQX`-wkI-!x_?WhBTZZr38g+n<KqB(wif_Inu462|VvspSUBvJJP!&-AbBO3<-GNt)jvrklj^77"
    b"qaa_wq3}!8!jiF1UBzhQQ;yg>|EcS>&2C5Mc+k*4;|}Dp;viDG8k1WY*s65Rxu{v`D!cYC@O52OgF%`JIi-x`R*)ll>nySgG9R3t1z_InwzI~0PuXX6~"
    b"gx_9OK<F-W}uJG2R{H*59NRjQ1)W<J~dd4|VBUpt~06-K#kGW%nw&S79J+H#n{v9M=tw>#hR2!Et?f6~n6-2kI1VcV_RyXQBRY=>l4}dKDuM|LIn*LS)"
    b"lQov0q7?;`pJ$aDi_tk(%V?^dtE02!-x0+PDbt8h;5Q@DLflTHzR17_v0fagWuMfBD7t&u?MR<FX*-3^HA2E++y0nZEJ3#+Q<clG?f1YWm@z8q-ZUWKF"
    b"E`ku6c@gn+;ZmWC(&%0Gb-_hM2-5pOS@VrM8(GL;*5YZ38T6KF7FW`B%is%~(*TWtwLfQ?CmHDC-n-|e{9`DZM-Fdt_k6RCvR`lIxo%UEmV!I)+-H_Ox"
    b"BKj$!pCbC{vlcq->9bCsbsn_02*y{z_$nCR1ml}qyI}kfj30vWQ!svt%?te+8e{!X;Q52id$g1qE`sqQ`i90>OO)2FBKqp^5@x8Y^)J6jOb<o*0gnbD^"
    b"Z^lp!|sEO0ooN<r+l0+J4e%pp>?9hV8rmhV7*Yi@VCIU;IUw?u&q$7fT<9ru%tkske~61tnVLUj^B~>LWaK~>*4Ky@!;fS;Go)o)xgg_MAIPCz^<gOfV"
    b"04@V5hi3SSBbYXe6j2Qf-3&i1q;MJji-jmk!4QcJhg=$K~ICL)PQ{9-qki{LpEMcM!*{-bo#iAG#q^?->3myha~d$903?Ou+W94Ie{0=5Gwun3O+E1wo"
    b"<-6O3TdG$RMrKP-0G);^Av>NixqCK&A@8YfPOzRQ2t>n^HY|9(6It;>n0cE#or>*KK~RC{(&<BD@1g<CyY#a10urBVG(wM-34mFET28$8#42GlzPDAtc"
    b"O{y1UJs%`y9krPql$aTPdoTZt;PcF%{+nDn}dyUGNa@y!+xU*{fqAM<(L}#U?A;u&I8eo*ds#v5psW{V5FtQ6NEi5jel(lq|szt?Y1X@xQt*(>IKA^s2"
    b"G?J1OK>CCfV^%$(#0pM~sb~3v>*Xwa)PgjDU^qRI!me@@i>_`|c3jmMNu(5f0QLPHsE4KJQdMOP1B5%P$~d~x-LMOnn#Rh2ffuC(^f<k#(VH3)tYOYHe"
    b"AlIiMV=a<SwjzL7%UsMh6eP}kWWVEHf#%TR6V=Ex#L}JXcvuatPQQAL6I4B+b}XVqjVG|psx)-L&G-EKwl{h^I=SFg9&Sx4P6HqL;F2i&n^j2&nfX)s^"
    b"%Lat9ox}tZIE@##fzh%=8T(fHmzK0;YjI8Ts0<_Z#urAeoGGedFud4=f+8ywQgmeW=lg8nVXn^bNy(W3g>jdX;ViR#mnQR8`3~Kvm`1z*LoL15#C{8xV"
    b"vA=NqoNpFsBT^%K4xHXrF@QTfK~*+@y#m^B-LJ=UITfCrYJY8bt&KxN!$qvsee+K@xWiFO=i#)o#?V-|_;K+~ONYX?!ZG<?TiW&9^qfj*4;>{z#r_oOB"
    b"dkUbLxUjq{ASfDzFYiqxEq)%tP*)cVB!g)HtVaF!j@lbVUAIrRV`b($3bjm4p%+1zzSE=mIKn8c=23LtR08{0$1OBNr8gSW>IR;v)BzDNWj@#P6N=sXH"
    b"T+~*#>X1DaxOzhNG{hY+8Fgl(PUwym+B?Kf$6{k-q*`64m#EDd38@xm1f<$qCu*m&CNtvk$9(;?0kU^)-H`U&L>5_{fSu0bsv}=iyDW^=$vj}F;`eAh@"
    b"H}?|P(^jBBU(D5#Sp~KB-M%4>A)t|Rky7AAPQsPIvIeh0|Un(@@pVf22#ZeS_6F5B3c8T<PE4t6#%_vdKyGw4AhcA=<i_JG7u<~@qwimqc1O(9$Frzot"
    b"bG6g)xZ27(`(V%!~t1<-kcf@K3&B^Z`Z>OV8JkB?A>@82yKHVPG>DcpC?{f<c(h8$plK#n-R|4(6l5d^A`l48Y03@?hW*7$_?P7ILs07<3Q|qW=V*M+@"
    b"RkvX&oAMT4nm0BBjaYrqW*toH+2VBqGn47yd&2WI+#UvHqi4=8|v`Z93j4HTGx9e$8-)C%YWQ`<l{A4IJWR@?*A+F+$UP{l_W<%se|z|LS{Js_C|hV+5"
    b"PJ(z_CvSc7jtbIOEum?2KB#q|;Kbk}ePG%uXpHKP=b*$dt`A_-h(fz>L(P<_I?}<(`=`>b8pXf9bPx(ZrnS_g5`uvTc2cGA<^qfi0nP{~WwRSQUO+?E?"
    b"v`pxnCq}QriN*<`j($5)a3}I*qT)VTdNx3NGapTC&l8$vB4j2e=ZRnH0o1F#^23odlSyfU6iy7wlhx;>H%%-{7DAt_Ij3Qz#+4da`p|y?>Nx-^&P2tTO"
    b"ixd~9<(0V9h1?74V)N=pOC$I>Ot$d1X3(aCaO2m9)g~GKpK_FqH)sA9=JW%fe(3N_nq{$Nz%qi#*~TYcw+3GbhwG>$7<=%-1YpEM*&kZnZce3?D;3p68"
    b"3JQ1x-x46aUTx9hu;;6W{P;LYp{sCO(}>PqdQy#IQ4wTu&IEuhBP{-zKcwlgKB5J$Nmy;KfY0=$+5Z_H1D7fFWmL$9b~(rnhII0j|sJx3JYd0ey4aldR"
    b"qdU+`a6U{6Y)ci_`>;DwoXk?P2T>`zpmchJfR!G)D}p;|2z^|zGwEOGeZ?JRcU2hct+KHM_BePO6w@E!|C%_929V(w3Jf4`CYob7Y+d&89B=0TBB(C&r"
    b"}#xHZjx>3xa@V`xd&w0T=7VCgTa)gC>=LzjY<a6@RDeu`2ejP*4VlaJ9bk8pUO<PRh3nBf)^5aG1^G^Z@SV%k&{6pXOCv$&rdyc|Ac;u<)Yuxb%Rli;="
    b"JzryS$+%oNgP+_y=sIx%pA*gt%GVbo58}?xc;NAD;3+)Fcs9_RuoAsN@c{MQ2&RdJt>`lk|0$(BI6LPhgl1tcS`6`p2WX*-E-Xe1g>*rZPzewUo_B;2F"
    b"ya>^$wEI}4EqI(wwPUhl2U$v!WSBdcMea;-`Xy(xt&OXh4#9bb{63`Z%{m@3ho-BU?B<?uAaqOXfX>dQm3rYq`}R3kn#MJWjm{)#eB3-T^0tR#rk@&G+"
    b"Ky)H$2`9^OYvR<00dDzSwnFY61Y<#q6_*?b;Y~Hv-^|k!KfJTnxCIxSWk*vl;fAiE39Z382W(9UG&|X0UHewLbyn%{9+1@Xcg4*-TlxX^?=c#_h7vhBs"
    b"^RjlXp>h&S`rhS%D7SvOe5W<kEui#N8{%~-t~{t1K5VrnxuH~!Sk47M4Po6)#YlQ%HdhPT*EV;fz06Cd-IYyKN3&p+XovEOW5rke?EGom(D)y-1tEzP`"
    b")ykvZ#AvZkW_#?x-P&^yB<BXIIWc8L@o?SR7Gu<<<Jk)wI55j&=DK8HX-OiC8+2l<hU!IBNzftg*c^&{fd_BMUkv?Aby}mNXi@mQ`(s+q?-T|01Dz?_6"
    b"N2>U5ocnko?z{sgf6(nf@o?l1upPjh>v%Bj>kViBlnfsHoO{o3*%+UmDd1oH`pN!ox_7<?B>tINH|IO4*f|>>lQ&k~Oz-)^)Z>-pT`L$n&-D(co7$b7="
    b"|c>#Hza+&61q#H=X)-9L3Chpu+Ps7`nL@3><sq#NZ$U9JpY!ron62_S!)F3)o0%PQ?_<d^ZrWI-d>b>edcKY1enJwJv+w(q-N9xie}(FePZS83{T6%{6"
    b">_2%g6o=CjU(;b~*C;o`wAzLjIcs?BD3|Z@JgMf#Z<kptP7zp3FG#Hy8LR<NCqH#}AUNe<Q`&Ip!<R`glR&<CS6^ikl}$#AvXT{+wO?6B^Ffc!Hl3tAC"
    b"@y*IQ0?&h`Mpp|iQ2%(c&S>ieAq2j%Ybl}Y^@1`Z$2*$^JV4Es!?{*3@%pYx}qFb9UgC;ZJj?j&O5Ep_@g?i-4m=Y}kKW=;29zL0O;(J?U~z9mfm4ebq"
    b">4Q2j0SNd;2Z+LDlivZVWn)G;Qyg4Wx<dGqLy)vY)H@utfXjYg<a`f>^jy`@scJpq<5Ave#7u3C9P&YU>C;FTcop+q*GtbRCIw3Ba!2kM|4Sl>&Zr(A#"
    b"h-Hg3OAQ9~&xz3Eo#O5<iW@{51eMs8w;bsE9pL62)_3GaA~&At&)0kUbKZf{erC6MH_V&EJ2=$uGM}#>VB7H5;JTQ-5<!s&itm%2uOATGyyH4xGr!Mw&"
    b"O5FHHQ;+#n|I*4_+S$={r9QPc?YhGP<V3M5Zm}DP|p)HS|Se;d63A1XO?r&Yy2GO<B5{+hG>Ira|yU$69qgmr2Hzu`A_L=vXbLWL1#!*?4RT|2g2qld<"
    b"L_DwK+WAqC|0^TsTa2r{NvF>ASS%Bthcv%XCOTWU@IFhbL$*G0`Lo=%kqacNxvOISlddaqJC=jbn)C%jixFIElJI*=oE+;|IyiNk~rj`HsYfu;$UCQzu"
    b"Ra>XqYf;%g)tC*(9?Dc<s!lb@U)j&}Wou*W-u4Q9;`$M};3Wu$qc(6f_4oI18Xr!ZfiQkctP>*spsuk#y!ExmiPNtt-KNKzC@ic+L^i-e}k)DM%F%STI"
    b"tKFRC-WAfT_nRl$1eyW&~u$Y0Yn3AyQFMXvgAD_~euTN>qrKBJJyZ9w@?YB%vt$VFB{d!FTTDGFdR=g6H*PkRTAD<GI&rh`V`b1m1r_MtOiy~oBBrJ*)"
    b"Rgt19QdGqxg~cR=uT<sbQ>t=_Y44tiNQ;R`Uz~OM#96zicTa+{4DX(PyfVBZ3Cf~BuSifnlazZ!?@7w{rzGX>Imai$dVWV(OI1q;Pw8M&X_aMv&;eK^D"
    b"9f@x=m`8xdh-1#J-K^IsY_J7*y{QnTP;uReUrH;CLu0*42wCq%C^^Sd%`m@xqI3Z-V>919M7^ni%E!!Nr-<)Rm(?vmhdc+7e(@-n1r~Pgt(Z5xR`|ahb"
    b"hVXZ&Q+c7LynLh^O{i(reKvdAG+geG-$)P<s|rlNOzn#nhz5)TBR5MlJzu3TpX_AClB=mDAKIesaxK`HSNmf8?CAltEP*RHeZq`J5>XAKvmGr6G5#lx~"
    b"&MJ?`_LGt~0VvcUS&!6|LsDse19StTf|1Z9=3dL<y2q&DlFB@4jbeo0TuM0>9+R!}Wga9r?Jx~fW7Rmc8GZdV=qRl4f<<X@@BC8NEH;Z+Q;;&-@dufkD"
    b"Z9red+Urj%J65&<T4<Gk^HU01(OgjEYh-tU_ETpTd>|~Xltg@3;cCyM&R@uoaJ6UBXkL$lW(yJrAI?}5n{bbdvvXd`XTE<x-+Y$uT5(FpBUfpuv#!uAk"
    b"UE1EI?Ol=*IC=M8iN@XEyW|+JMot`T;CCr$x0*N6n2Bo4L^U<(0Sc<ANq;xRxQw$;L29x}O&-+XH+;1F`xGoSP>qwQ#z|D;Bx=gw=OIgeC%L!`wN$3#x"
    b";d_YmyC9Qk6$HZrJb6*q-g+YWu>Kwf1Xy{{XM=TT9N@8y8M!fmSy(%mK10w_oVR<G7hx)%Y@?Y@9`}r(7MO}ISp-UaF6d;Zk7=chk%22e~<s8RN_+4-h"
    b"XHC<_zA9lxn6KZsX+6l=ZR9NVCj{DG4E<WuGOKox7WiWRsC>GLlUg=Z8tem+W)1jb9PaQoR-xY188y5!FmE+)OasoUfY^56y^&AEpnNbe0<aKkc1cRx3"
    b"FY05{|hDV2IHW|lI0A4e2+<BQ=!W9Y~5Q^%A|xvWwuUy&)BVuo~NsHtss_!j$YBk(v#C)<QeB`d$7{Jyhsc$ass9_K66vnZA9_L6g#iwwEQu)e{zi5%x"
    b"EEyE?0ojGn566)npFNb>h9`EdvRdVgG$k8kKWF;a)BC;vD_nL*vjat*tio~V$kv3qwPda-Axm2r~n!32Di<`t+vznnDtm3^k;S$aL0L?rjF=`#;UB+1w"
    b"S*|vYR<9DNZXeW?*`^(Sw?Viho5ZU!+uQ)8DYJL!W(nn^m#ibB?cKD!+rhxu{{L=k@cOJZxFoV8W9`B(T=RIrHA^}>GAU%2j*OcEHLDiv6M4TWxMZFqV"
    b"=ZIra@pOHxh0xCBMYp~ZAxpiUZE+i!Y;pW2ksduU8S`RiR^Lo+r43#JtGAydDqmoO>Ntz&r}4jO<C!iM&LeEE$U`XlDG^MbAOX!mNoX7YD>4}Gqv$;Q_"
    b"tF|@_q|&X=R`3IsiwX={<gV{=qMM=eG85+dH=&v00DUw4a;y^DoW6JtIY~hHYxtBq;VPx$K#cO|~t!wMS{~k%$h=vb3^vrE>a9+iw|U8O?fhJ+3mub-!"
    b"SiJ(IQu@1E&W%)=|lL|coH>ef`Zrn)uNtr_0A?VMBHD&<3qWg9Jf=W?hS-nrGuX%#~1DW`UFYA1{TuscriC{$XHUd>#y9hj+iZhc`|UzpYyrLd~~HP1)"
    b"yTnkx1=zR3f)v9S_VX9SAt(r$iXtippRnzLCJX%9rQ<&Bi=0UVtd5}kwXl>)P<~Xf6&hDLCSCsm~Y1{s^ZFF|;+_wGcRy;Q7tU^ZTqj#=VY^P2*TCeGy"
    b"YZa#z#_1+JssEe$zv4&dqj#=8O}FDn^=Yb4Q++Cr#L;Vd=jv0zB=#KQno4L|Pn=3<O3T{d6Xzg2dgf@GJw4-{TSb&gXj*3=yM!}QJbK1ES3*+>O(isyP"
    b"-&*~(L2}AO(j&Ui6h^lgr<;fDxvA-8@31K=o#-^4>$F2Q%#yy4yBqj?Pq;H?*IG%`agjF51{`8=)VB;$NmBI|22Sq{XYZr`wyW1Zvgbi;{g496VTsZ2I"
    b"#kM2lN?|F9-DJ9Y8<670{16fd04w`t1kM{{i%W0R1lk^!pE>{{!g1573`Kfc{ql`t@G|=#MW0^!t|q`uP=re)%w<zdi!!m+uGk^Zx?SpRWM=Fv|aGK%X"
    b"D@1n9311N!X>=*Qy#{qhh%KR*oUmv;jC^Sc23{sZX$4FLW6HwX0VX94~B5kSBF7SN}k_TvHl`4K=r?*RJ!4xm3C0_c~=0s7_p0sZ^|^gjsb&o=@6{>6Z"
    b"Pe-NPGUI6;#6M+8wGC;pQ6wqI90{Zh!K!1E1&@ca3KtCP?=(leN^p95O@s9=ceb>h0e+8i59}4K_rvd%?Hv{z7LjnEu4nV)Z1JI8z2K4K91Ns8)j|23}"
    b"D}a7~5TIXP0rdM<0s3D5eSm&@H=sY?4d~Z@6ri6k0R8qi1N8d~KtI0)(2q|8`tfN%KRyWPw}%4y;~N3}`X->?-URgfn}Gg&3($9Dz8=tD4+8Z2g8=<_H"
    b"=sY?4d}<a0sZ;KfPVR6K)?MdK)?P)fPVQjpkF@?=*Oo4{q|5me|{ODpI-*(*KYyz>lXt0Z#311xI8t8uoHP{638c#J48B9+Ob+WYWS1Bs5mn)GAuHjF@"
    b"W#@{sref3EIlp!p1_o0<nUdLZyP3!ixfb0&zla0$;*ULQX<E24Le8uMbHGL)h-{`uPg4pLclueuvi|@8tF8FTB1K!4t1<V*X?j*6cXBZPL!}fldaP)a}"
    b"VFzTLIj6eGz%(sn0v9&Rq|Hozwn9HbJbd(o1=IJrk85p#ms1cC{~H~02Dxe+9>)9E&q1Whl@zG1_5%j_E->sMyqn2q5cBQu6cj*Z+5L>NCfJ#DzA%aw;"
    b"Ge0qvK9FF4Q>*<!Aj{VdQzoZ_HhyH@5{pkoS#M4GSr=#FMjy-4UYv8`dMY)3e>T1=bdQhcwY;K|AI30VQ9fe8F#nQF!ScqId6#ml@0MH5{s$X5(?8Bk$"
    b"VR+9KO_PJUQkg7=cTe2@*r?3q%jlhZnGF6{vqB%<{m8T?blnH{>=FesS>2IPOW&Oc;aLs`U5kPATGg(9qWAMk@7F86zpnItzta2h5qf`L>HTq~_uFlI{"
    b"e7kP$Cci1Cmm+D`U*1RZt)ca!-Ke2puB^4mu_*Ov)#!nh;|36S})k0yMiedOsQZ!(di99?7(micKQvNGJV{z3<%gZP`^Q(T9?)hxPsZ_##_PCq6Zr+F4"
    b"0_#;M&oxL8>_*zXFvS(AYt+DVRtBD5+l>n7F|z<GxveWvd$+?6Vs%l7XHK4A~%d6wIL;a35x$S^>1-Z^8X~(uZ_^t6=&BNOq9ev8MaHfbt(yHIT6l7M?"
    b"((xo=gV$=t6>kI;Rpf=G`0Qw6J!`%(p|R~^5Ab#fo7ASDxoVS^PYP)quE!K4Yu4ELD|v`~<A309$C846M@x^F=|H82NbTaQ&-<bm{qrM>~_Hz0j*bM}O"
    b"6WK9|Y(z7=P;LpE7E?Fh*Mo^9XrW-&tKnOQ}YOFqP_|#B7`dAlcA6y^QpU7q-Tlt*XA6AB;ZlKg(F#F*8Q0gz3{qh>KKkhL5;QCPN&zb$g0bIYVTV@|z"
    b"Kl?4S53aw^gP{IT%s#k2b#22UJ5YaUI=z)fn!jNKHIn;{d|zXNxCN3<Nt^0<P=6*!V}iKVQDcHMCP-s~xV2FuwC9#ax*Bd})R-WR3DQ_q+`8!OQlOl9W"
    b"H|nfy0S)+-7Sh5=80Pq={UG0QDdLthF{;9Ao>Z(1aa%3gttkuY>E4xOps)PBoic=AeQMSIx6wflPq`=Dc9&vBIJovo<zozN}%6@`*zlc*@rY|EzyEc){"
    b"<l`N!F6Yv({iwqF~A1z6np7IMUkZiBd}ZXU*~?Ta}tCFe%9_(F#vy$=Ujb=pPs_6QY0e;l+nH)>whhub}w>n%{u=v2@5NYgs32NwStCYe_;`C)wk~(@n"
    b"}dlBtqRmBfP4Y<?fT54ewQ#U5Enj7gI?v1JltCh=91`I0Os$%1k|!0hvt*u6;rDar9_?j~`gq|ievHwhOd+t(%TXA&h!R+VH`NrFR(b(5GkNi;V}(&W~"
    b"v)2xGLFBo=smK{8@GjlpKr$bkCR8dD2byQI&58K(RzEeonDJ1J;S~^Z+XMO3cFP-Vr3Bz{st7lQ=UH%uIszXThumF_rg^TFuqs|=ac!Qm^X{Va3;{<l9"
    b"gF19nCq~mDA3B>wcP3ItDfLFlEXz%&%Sk65(@BDMyu6O-+p&E+v*|5_zrPdVA2$d;7r2k`&nv<oSA>6F5q{2r%|9Xh;QCY{JR$s;*Nop2!Vmcme9yAfD"
    b"LCuQwT{`-QC^+3slzIEOy|yo>)1Y>7)hsva0lM)%(@P3&<SI93P(D+tOFW!te~@l$)EfpxS<ZW+tF&Bv_oeSc2=%V&Y_cX=*+~9e(U5LI)-*9+t9I$I;"
    b"des({(ZpuW<bQ2Xz6kg#)HwFhvK8+W;sS%+rA>KFBZ(ChNc+AD{#S<7r@&UtoS-!J)$u4zh-W0LY*ca<Kjl461>a9Aph|h<;w-x4;7pc%VTTWKf(ku(W"
    b"QlelCDR!$cow)4^;X)zX1yY(GFg^#epN2QJ<~0xp0*Z}78_g@L($(}o|{5+s{A$zYAWLH+p?$Q)$ohWF=BNOOFH3-k|xU-*-OMQz`Z|NIGf4svk8|AF}"
    b"#Y?S&_4M1`M;QQ7s3D~!V09*hfosj6I8h{J%DA;p(U<TZj1i<X`%%P74rojMFzNrfU+-Ja01OpgpU|9~Z<pGiOR&hYN76;60aR7hv+@2K&a98(>13>th"
    b"Dx^b3$G0VTGdj0Hi1nr}0Lq^VerV^xdN7EyUP=OZ1*A`;bzq^~R0HseCj-YYSR*cl0F(sq9gs_dNb98rfR8ZZ*e`?X<_rGM8w@Pq!oZRlRQ(Lp(_qOM)"
    b"W#1g%mzB@0{!!@PCCyG!)D+!U3h;ee+GgjW3Xfln1q4jG>Fj*Oq@ZkW3co3Sk~qrlt17;lMwG|Q2RV6P#gqf23d`Pu`{rS2SL(--Wuqw3)>IO4^NK^H8"
    b"F`N>%qh|pDYCzte-akm{|ZOX3s?SC-l&S9KI0!;QHX#-~p2==t-b+V*5<$btW=>1M`FCpXcPnnVL9L69Z@>tCN(&L_#kdKWsl=jv!9LmlMKgB6O4N!X&"
    b"wHgYa{Xpa+qgN$6(cq))_U(rE97-iOKuBPWG0QDc+IKbiNFI{QhkZ<6Y}0r!FLxfg7t$)uh{BPU?aM4?T}9A9Df`5bqJbv+6BOnk6OT5l5hnHW!#x%&d"
    b"w2c^f1nkc!6UpBF&=CI2JgAH9fDVm*FRnzFu3sQdq>C?u6SP}mIMDa~#@x(Hp6tGR0+DSrh9`Pf_;69`eZBGb_XuxD<Pcrh8Fyv%<PtdywdN-Nl6SX*j"
    b"ZYHtFNmBm8=a<*`d|oj^82J+jZ(`|BROQ5So1_gUHvdFlP7MD^;$R{W6QwzcOis|7363|>oRg}|iF`~-Gk=TbuPd5AuV_BpJp?b(v#5$&M7I{X`b7!nB"
    b"Ac+#rVC+OBor3Gu7x?cir)s<jnBDIsSB052vjUo>O#sEF6bf(wy+aFK;_p9mCv_5QTh8y<wMciyTf20-v*Sk(54G*y2uDFu$;xF#0v>sM9>ys&VsmI=+"
    b"H$}b%EwA1a?t)vnZEaXwHS*xe(n&-eHj*T<FV1&~>3IFF<~I6UbjzAb(zgeEtpmA3eA*QZF6zVeEm{k@JP(TNK1Cgngw=N`Tgp_(fc0VZAOi-6D*;h_E"
    b"b_+`=_lqzxDT(E`O?=(k1UaIp$3fSrX|yQq6xECmbIwoq*g)plX=A@CW*KhrFqSCnl$vG}0$k=JJVp!C#GkV;&*<_madu~00O+`=SY;JFKWXJHpFR*S`"
    b"Iu~;n@>54@Mn1zMB$SE!Y%L|>i0QDAr*<#69EE(qmcs*Z)_FL1AFZ?3%77Jf(LGdh1=Y<};VEBOc{33D}FED(nLhfVuyh65KVEDY^8R6Y6Vnz$YdZ8~D"
    b"@$1Esu~;$|OU5GZc>Wl#m<*WM3%75PYFzk!i!kKE&R!%N7omg2YOz=?7OTY~D!DPX&j(&Xu9I)vDA!F5&t{?6EEF50XHz}5vA8!D_eR%ln4S%)w}~@s)"
    b"`-m-v58)8is`<Iz_%?A#Jml9pyOE-HYWBaoVD4ed}Cd2+|A8;uvrf_KIg`!-t@!Sgt#^ljE(oXSqe5w!DcDg*v}hGcN5UqguOPZe1qw2R)Nhbu*t)0;v"
    b"1VN*aq#{*u@*)bh7|#K!J@Ryh%cCD7}sOyCDTOvcHl2jqGpi-JK>cpyNr~Y}lTS*l)ys<GF4MUpH~HjmqDkJ)02gM&i#0l2eQj#_T3QvS9^w=km|sdoK"
    b"S1zAqn!@AC$}XK<dw_v5xZJ{O>LfH>U7>)k|aHw5lRus8heCgQ&d%WV>o8?I+#%x(fM8=2mi0UI-5PcuA&3&5~b#=42WY{YpZ&YK|2#vR^7?lu;{#sb("
    b"#@<x(3KJg|dvr+yV<-ZBcY@&G^A>Ih_M(=O*{<d2bpunb#X5$@i<aZ;#8=_}p`EIjOBo8(fG@A;Vjp%Mfcbl6+(QjPjeWa+Ejv}_@$W#gR6hVO^idTv-"
    b"cM;}3x=m4hM`BBuzWZOp{~G?+^uNTc?Sx&5eb7y56`_GrkF1#Ab;0iASL|Li`GVb-4`TNp?TcSuVE2Afr2B&1`$+-iOJ96HDF!X5R|NG6Ryn}E0DTD1H"
    b"vxJ_58s!gpLFy@e~P$X5!Wl?dPVfMh~5^_+mikw(`zODMd>d}f01}W5icl0dqrrkq`$~MoyELc5d$jr%_`>KijYAOGAIJLMF6*m?v?I*Fd<ijfl7Bin3"
    b"ya5NM(wTck%Hq*xiNuyX6W3d_^Rvhy)cgc17Tzh~XA7+#-fs#BhrkZW)f-aMlS16;pXd?4XDp6jOR-I1`2?1j7;nJ9Cxkw@kmq9A6PWD8dKDTwf99E5d"
    b"w5n6C)qmU*OS{T5qymFc$#2^EuoMFgQNzh(I?%Wql!mgR3TD|iL&h41|qL4+cRP(+2wa>UkC1Gn)Y;C}u^!2R=%_`WM1ZTSsvo8dn4+*{!O=u_vr&38?"
    b"9y8={Kfa(hHl=ZGc<W+oG_yIQAqoBO_vItQXA*v!oRXn$f`W>C@s<K~|{Ub46m3^pBk3#nTitty2zoPjoOqEwbqAEyKEw-r^+d%V)+Na5T+wS=*?8sXM"
    b"{;I$ql$l50^;eipua?<BS9uha_gN_KH4h@dXQ8}9014TP-3wuxXos2+wHLb=g%|rf8s=58zbf`uyC}S!^Qw}5q~NQPUWJOPP|=Z#KU(S4E`rcS;Z4dPJ"
    b"@x8vl!l`;9HrqX4GRW_D7-RWmGP>KAL;s|+g=s^tHOUr-oA<!)p4Nk7H^oqucEqjio#D(cv0OteG1dLWJbSEQTSWb-p~6KrcdD>YA-tPQ+PCL-|wULUS"
    b"BTYZZCX4@AYp{dq3~>1$M8fy<CV)h!Sn%KTvyNdf^a3Ksx{e+534>Yzykb#*!hW5=9`mcztzx9FWq{TGUdyuy`f}mcrthu+eDPb25aNY!(QpB3|$HmE|"
    b"~4mMZEUUO&9PdOXzQatIuyTtvOY>svNsKS7Ru-s`KuLmV)~0Ye-x!~vs;dMm}zo}d|Vc~NhrIF#a0ildFABfg&(qmhLPi{-+;+V&u<vJ61>2ZJL(FX}C"
    b"}8{#oGC9J{?9PNlN>aD&GvE2~c4S^YH2VkB9=@Fn8^;UjE`3<pM@du86Uevo=Bp?(R!Zcy2j64K*y;rbEz^0fX6c|E*Arxq5Lm+z*e4nhGP1q(ghEI0*"
    b"WG|4tSMbRmkiF$_VL99tvKNu}$zCA)`2w;ZFChE=LCAi7unYcr0ol(#AbUqfU3`V?h2|X@WmY-^r6G3j$SAY19hvROD6^p!j(sp#qTZImHcMe!5%n$t("
    b"^}(AYrJWVw<4Bh6WAtECeHz0?-fM7)xWKZdRKwzD(YQ@;DyYZ7Pz1XN6!esTNu+Ub!!&JG;Qxz1*X-!P0icXyiI9s5@>dB1g{sY7xh+Jo6_2p)~2+IhJ"
    b"e=#)_dn6>Ky{p>fCnVX%@IPE$!C4^P|D+0jf1oZ@X(ZOJdqVtZ8F6ZR}=AOtU1W3GX)dtZ2f!Hi87N7nJwTQ`Flov@N}J;aw>cj>7lexps9+@7(U%t$X"
    b"L)JC|^4-8&cFZR**kp0#x(c)jSncdnc^<+LfMO*xfI;V6#hohzr!;?<^{Hj81J@a_e#_s%bPeZ0Wy>odGQpW*fMPxZea@9uwJpW*fS46mPm^uKqWYcn^"
    b"CRGaXw5DZ|wz`gT)InQP6+IF4`?@GmR6u5VuYb`g+U~Fs&SnnC{T&>#Fs!a)PYE?U3g4c`7R{{De`xu^)c~nAE2~Eq?Qwg;NCSbi#z9_a9aw?%|!{$^%"
    b"vmQN=WhwQM?Trao?-|>6Ta20(qo(>a)u%Sg1gsaS7sXbeo|TV4ypU$p1F{#X7sa*=)h?QV^)j5I*jmL>Ie_&-_M+Gpt)<{-TC|oHz=-K^^vr>Qieg&;l"
    b"X}6a7o2L+)E-VXsf{-Q>pdfit^b>9Qb`^RUJ?25j41X~gJ@A~E#cG>PAy?ub7CNSW*#uAXY4nv&zt(Z*?pSbr)iOSN}<}c6R=)r{%Aq%)6@n|ZQv_d-="
    b"2Z>;|n_9uV-L=eFoO&Gq8UC0oFSv7qGrP1MA1L&i9_NjkaavscfcpuUrvF&xEMGW3n6*{n@mDJS`wkOVn~XCYGq>a!k~oGDo-|g7VIAwWshAN6$FJ)t;"
    b"&L%<Y({J##xIYEOA2j^g-?Nw<-NVAA<0OHBVpj-F|D2~W>3CSC8f>%DfPSluX=4M)#M#^mfC#eYr(g8#q&1Ad}?z5"
)
UPPER_DATA = (
    b"c-pm{$*wHPv0eYA#+hJvc>gUA9B3dwLqUT6UwbV(thy||{z*mf_{}CFBizlc*|yE%pZ=-!x#yklddBCs|M`FZ*MI-*^H0C+zVBS`Z0kLD?>*NT`#$sD`"
    b"`qVgYxQ>4v(~#$yKl~L&ijt{dB^5V&pGWct-t-=x!2uu+|^n;=k|Ba+xy+8w;bQ^dfU0{oYBtQ&-n9Me*66PZR@o4+}3a3Z$E3?*5+*Q-ud?I_vGhSn="
    b"SubCs+IC694?)|Ff%kxT3tgJ6F;g)089r@#k(^IqMv2zt6MJlj$4d<a{kxviEAg{q?V(f7<PR=DVM_|1tS2NN(rpGZ#5?k!{^f!2Jt{Jx{JMCtR8SeC4"
    b"cM-{g|sT=E#t+H0;{dYk)gtDm|4mBYA#-t*a>dGnX`?`!4Ak>%a3?TE-c&zjF2IbC0w$gI87k_nsR<Tvx*stf56hxUxNGB<N)sqTAcZhmnK|LVb9PRkp"
    b"8wLRbWkIR|Qi0JkGWbv5NoaJS4=3iPw@jkiIyVjExW=Uu3eXjhfvXd{2r=3i3mMP2K6_v)MkALHEuZPLcq^|kP^b9`dBxg77Yp@?O_qm|ipPnDw&uPzL"
    b"%JRRH-F5Dd?EFjr|L#8W`;pClM;2oYCjZUF{cGps636L1_w&p3MR?wwxAUdjZUo7>+L69CFL#@jeHJ_T-@2;*$p62qziqVkW=7`d&%1I%<6rn$E<AT|o"
    b"*Q}Hzg&8RW$z~<`s^GQwbQa^`kQ?eq26aiGqni88;N}))?<$6{)I1QM@DY)-eu3dS@s=CLpkls&t}0QM}226o_tSX{r%G48-@2|tLDI`^|QyDuRd*T#O"
    b">^?#WSK=@?HcfH#h#0AKMqXK793LHL^u+;|iZ1vB}$BVq`gU5>4~F`uMv^YdbQ1_lSmN%5Kzce<QBhX_>X$c;r6k$=1t1B6g92zir)!W@IJbWfFgx!l>"
    b"nlY}9pT?_t{a$W&%i_9(W@WMoyHl`G6e=hveCBOfoqHQoq&%S?>ME#LezcRwR}?a2gYZ=P{yq&`2J+kKTFrY{<2WZ&$yGX<HM=$tIg+c^gpo^zj^Bj=C"
    b"iohr=#!Y|gMt*lQhP<CfD`pK@z{O7P4smo+We)`NsoLGk}`OPHd|K~^eB1`$od$Xi}OdSH$vJlfNVMDK#3GZ2r6aASB?<;!0cT{Zdx#!y~6pA`8VtlfN"
    b"Ba*E4jhtrfPZVITGGf3E&dR<w%aZkYOI<dsDHir*)1R6BKl_f#kEX)BMGs}yU}qvC_rc&r9&?TVl^^{VcX00R%{t~sVkz>|xv-scKWN&BaBRp{s7{PXe"
    b"(H_!a6vR>FFWsMPR}0``Xb$X^pQ1*{W)m3cpJIt&f1`jPgeXrZ?3zc<usmSWP^8>JadD5JXw&u?)g$ah=9k24(#S;&gO}J`BC@zc8m)<?qs*eVnpA(Z!"
    b"ThUA(6ODO<$~X<|ZyhnUVkO5B`fYdC!aHxVZ|1`{aOZwy5=(z}UYSp-c)M7TYqqzF~8mN6ckZSDdn6<T85!$<5A<>oQ^nvgacRQA0ag_Kp~eY~!pG{z8"
    b"<-n6vC3PE0Ini?qf-Ws60GV`Hxd;a@pa{d{97qltbsEwOa@<xFn-%lyOL`MK+njS-EQ?R@|4Q%)9f&TVCvwqG>W?a=}MUi-5BZYjR3Q<UCm?|=4W|9H|"
    b"kCYh&L&h}qD=YQZgX9WMf{r~qb{xef}qByh5|ITe#S^FroX!AcU?icktw6XE)pMO~RZvq1xxwii@{`}cLY>jN8D1xZ=zdO~Bki^}L>dV#raanZ%Jr4DK"
    b"q6ZuI@XK#3^z+STzkm0E(;H2dAB#;Ne>&Z4Xs;-&d;fet(NnpVSkLEAx2mrdJ(V4TMg7wm2VR9X>(7%H4U`QQHQN7SQw)?r)c4%y&-WX15F^lX<e%=hM"
    b"eciClGgs=e&Z@(I|+jBQGfi8|MtH*XV$jGVyOHhUo+=vpN98;*M~^x(=vk}BC1am(fnWnKaqv|iQalYF?#b8pZt7Ie7sMr?D)j@$zhn6oMCXDH-Xou#U"
    b"jo8jcfOb)a<;U>B@KFeCPYv@cfNV{zNh78e^#PQ-mYy^Jex&{vQ6mxZH0nNB)jzr%x`M??m^WPu#oJa=mezJ~19S^NZ!l-`x8rYCi&mo;#mdtvf#Pke`"
    b";nah*Rs<{|G#&E=abD(lm6<3Gf_d56XS^cx%ciARxR(U9juAo%9*iNBC#oBfmRkZ)$Yob^c*koY;T6UfE;8TlJ0Cx2rA#wSYUS((n~&3xiSeB!-l$!Ba"
    b"}{vEaXd?vn5{>D-I;BDk@^mE>cH<fQj^|udZYvpgk!B70?+yxO$-s$lgJ`45xVH4*4g&s>3xAIQni2fm<%RABc?UOajwMByRE4yV+e`2(=xcFN8voq!S"
    b"_w<_y0kiU%pZ62Tx$*a$92@(zKe27Se-81~=R|+Lh)2GEi2gn&>-BsveED}|Ht*xxe$H9^jh_=CN>Kbnp5pp^F246CH@fqFy!!VOmpoT~@q9m#`mA-l<"
    b"J{@Rp@{%S2qJ;;vG)hJZ$_pQt=|Y$Y-)bHarTiR7CiEntIhJ@Y9jD)e<z3MXY(otW-0Kg4)UDXImb2ZEz%tiHp7gn&X7&XX9-OB=BZavCpk+zuH0shju"
    b"vG<#1+kuJIbl!-`-r{JM(FVcoe*er<)<OpR>dg<bJb*dZs%+9)~5v8^fKUGgFzU;hPD6axIZVeki7u-9~83H{<B$7jhIEF($v|oAF(IGm%P8JqD&T7kN"
    b"6LIkoYnvoar?gNNhpjReIW#%amWPy_KF<Kle)S{%mZk|MLrOZ*ouKB^2YFmo;rj~|q8W`(%FxYwL4LYqz662@~8F*-d{z@6~Tyvq<R#&FmaD1NRp!BKl"
    b"qA*iX`7RIZ^+f$?T7ZnsAw>c#4%P=<!j$z`s%}&kkc$kUYEVmhPis(h###3duNDuKLZ`RCXUOEGc0g#1zh;ScXO(Z&+%&R^Lb9gh(2?w0l!}CM=^`j=p"
    b"kiaWSFJ4tX%l+_XOdG;*F)j=nfllnlsSW?ok}vZaub#UFuj8}1C&w*<m<*eH&vxb_5`ZyvQ57$TYhn@u#i}q2?l$+D8H^F>%OU$aL*$iL;3lZ$=Qg!-n"
    b"+$QCGsJi2ReWkb8@X?WtaS!rRfb4A18ODH@OBQ!DSHNDD+U%kLnbdn{1HwTMG-p$z`<9d0DN^DW+9>KW!O=RFUspMMEWvtr3_KW42Q$BXF6}<`)3&0hz"
    b"yaY47ni;&Rm`|K`Cz%A!Z=9V_+F$jT*O-n;cw30xVwLY~0wWxXz8?a7X+^E-5cLAlmHZvn=Ccz~m9WG09A4XNaU>>9UbBWZ`&|U?IctT3#^9n89c{tYM"
    b"std=@vAJIa|O8qp&toeXTlEFOC-pG+<(_AR<6;*q8J7!o-|7(e*COyp31Mmr6@nMq=e5=?SsQ8`>0ejjg6OcziLzkr*cla1rW15>=1=$CVXTporS@s7q"
    b"j1H%oVl3{pdiTzlI%>T=A+bfHZV%!t3W8GspSk0KS?!exB!3J~A?EM&mm@yA0(Bjo#9|7`ZBLMC4>kF0gAuQwqV|KZBFoj%aM8U5_W9IOfMWi6RFDfCc"
    b"k$*8HIM1LHnITbRhTgd8*h^+2E@m8=3<HVG!K`$=rNQA-ArfNGuo8?hIOSW7iPIH5kzugzpzU}zQ5w984&t+e*3Yo6pB*lKU-#yYzThm0@HybtsbinHm"
    b"gu8gS<b~q$o}TkN9&&fot0rMKbwemEc)xK6%+ZM+G>E;zB<Ft4igep8PAWQ4!FJ5Fn@j3ZhiCTxbe$bc3s)7OUe>Bbgyjc);;6+>*J}*Z4Phq7u>Kp2W"
    b"QFU>AhY>BU6A(WI~QZ@6JoBSNKJ4v6@ehi!d-*Bmo#&a~)#RT@Kf8do5Wir6BL|=Gt5}0Jdw}5$`CC;exAl0M@6%z%Jf^yXCd|s=H#jJw*yzm0@_6t~Z"
    b"Og@y+a2K6~rbZ7C?Ndn*Jn3{z=+S_$+<G{6TRg#B{wcz}4$2PYB}+-h4e1@RQ!BxDTSIj<XNunnV~5Qf<4$3acIfM6L&UAzDp{A^4LyQ)+PNGykE{n+6"
    b"#K`4RSeHB??haX%c@<$v;+5&a42Iriy9lVOagt~~7q9FP`4#X!>ESo8q7!kBhoE%ip<~E~eS-2=Cv|?6|J)PK&ojTaKD6-`%pc#hOZ{{{%6rg7jlSM0L"
    b"UD1(~YZ;Gn)-QfIZZF~;>yEtSFs8MOO=Ngj%>=uCGf@@Cb<fiEf}+b$Dfr9pMTGeEH%=*r;V2<*S<0*jdph$owIqofwJVyCSUiTf1P{aWU{D@BoxJyG@"
    b"$>}1*$|>wJZ3OAgh0njL}xYf2$;`?T8j>Uw6_oY{Q)V)Tq{f2ueuJg2n26q`(|J4#>^Ok^58q-Rv^$3j2CZ|L>8|$p-?XN7<%Sbc-1GqX-=#g1MZKb^x"
    b"!Y$d#gOF%_|f=&KJfe0*?#=XyAAr+)^DnJUOy%ID7dIUvU{6WH;(0_FE3*(n-YG*T=j%p8ilQ9sWFSLBmsBx}k}2a9EjFT-(|4cjKbqC!;9vg}bi?dax"
    b"1Z;UF`4c+?B8c|<qjf^S0W?8uk<Bg@LGPPCUrIlAuAe5WF6T>f2AHrNf}0E(pn{qiR8Ct<|oGqmGFq%k-yvfm6w*iOVZxWu@CL_J6MmD_E^IS+nv&W-;"
    b"GAVbvi;1l7lGIbCBIdRqFkjt$I>=KnFI7@_<*d#F<`X{kMZZYe>K@K<#In9x1kR;zBQJJ_A*Zv@7AMDeUICH$jpK-7gk?yGEXe#2;hj<mkorqUgci~@r"
    b"2;}o`klYUlbNi4+P2@~2HIX)(Cc>U+8aHk_QF;vJh|XEW^O^SCSp+@NQ_j#yUw{#0<0bOSHTQDv5)GkkU;Ps|O&7Cx@Qhn6(aLoZTp?YrGaHBSa$mUw;"
    b"^1hX!z#DWHzw%w?S#4CDAXr!@MB*s*%z-i-^nlMg1-^N-1C>c@P5AJ1oCxUz<mGpyx&)Sn)6MLBad`5xJ|yfr7YHWJSf@k$S%t_Nl7zoHrqEdlePO2p)"
    b"w4_=sV3$f1@Ph@_ZxpnWS%g;gxf)nC<++($s#*bWiSpfbN_5_00%DzIpJKGYrh)_o#rsaZaLuzn3&ihKc{1TaN+GZIau27^505BUXa(pwYjC>W$B{F*t"
    b"LicRtLSVH9)MFh3aup)&5_WM;CtgzTAkOpFR(#=|cC66`<B_89oEAfFiRjF)idn{B+9xrDt=K_cDGLIMjs{LT`(_>x&Z9LK=-BEF5!H<=v91K5(~Y|Hb"
    b"<NA^ClExg`@h>P<^El$2iqLk~+oVotlCCyQLknwEp|7F7>5eekE|4atP{EJaw9bXn6!HEz@lp{doS{b`SgTQXi6HCi7Vgk9}m*g$q!-wI0C?iUqF<!=t"
    b"rv9Q$y$;g)oIjrAi)d~FIL6rU_pjNt=kr@k#_x!9jDB=yQ~+!a@z8%8yqxGRV_w~9QN0Uz`2b!%z-G?}2F7Ot0VI--IwG`;k^%w}K*~-PtQiHp2&ACT2"
    b"9%g)m;!QvRk-NYy|p^CqI0Z$j5cBF!S!PISDa^nhMVyiCv9CE!ti)a%gADs`;Hr}mzixeK6o5a5$yqz)H&$Rbb?vn%xEbf%xsq2EZ{>lTQ)Ri0q_zN(?"
    b"Qr&WKnGoYG$DDfiNE+%y_>7yis|B(0>?>;s)if!QI$^qvP}!b%{S5!--0TgzzDezCSbToWG=&@)u`$Moj}@qWEF~b8XXmoH1%WnlE7wsu}R|L53o~`F_"
    b"Nz17w01Wnxh4xu7=!5?A<>KoE5gBj5v}Cf_{BXB2j%a>H!^$c)X#I~K@10GWhoQAEI*6W}b$?+Rqj0x~f$7$owO{exS0J~+k$AhQc(X0GB|M4uAjt{AF"
    b"=p<-KqYL8~UV;;zw?GLG0fJ|WESaw7#iy9LcwF{gHV0<SrR+a_RNR~fhNchUsVm}`?8ip1l5=UNG6VDzKt1zMx#WM@mjQ2goGyUdi9(Nynhr&!6?;edf"
    b"U>>L=Tc+!>v_i77_FY)>9R+I&d1gl3To-pO_rpec3wV2BHnCx*m}O)UJacsXgBPxf=qB#PyS*`jHokfEhF<kbBR`Ml0`P|eqstOgy9GHro>CMN?qQG3V"
    b"c6}_4SLEO5_F6h4Y5vvu;J#5xfBi^qT;#B!L`IF;j2W8vCku^+!(nYeX-|xet|p>Uzud0@Y<GmX2*?afERpa66)jT;ViNZ`RtITz!SvNU61!pUf}919&"
    b";d<v&8)4B`)3OOn|subkWr1bXv0yxXoDBDdgGD`@4_2OIO8N69<jGA+a*`f;XTEp6(G9-Tnf&fmkO_4NHrJ94sAfGf{6t-n+iEPBe)=blg$Z6|jiVgNm"
    b"L4Krhf&tduZ#M0N^fV%}i{UX>%e95c+X$A36Km?h5sDgZS5wVQl09yo<=k}4;1;F4bUgF4n2G23iAuqEHx7I48(x6e2tkrQ1n<%h#{RU^7M(FBTyD7ml"
    b"pM@)04nme~bNEEB^82xav*3`^k`9?-KqA!tm0gLE;{PZrcXbd&+d;u20VL-k$3b;f7iyp9zt1-+B*$xg!a-5d#?_Gosp9u@{nq_-6?F?qdUVgt|M)Ac~"
    b"Xd|GwHlDyywFBBHN;%1U`F+!C#{(dbFc^L&Ml-~`jVXvl*@BKj5?CZ`T4eGq?2)jQTm^%0C`5*1xI2U(1$^R9h*@s@bHY`@$|LmEud_SgBobaD-mhc`h"
    b"RYNT7!-u%-pVlV0fz~A1h=&j)we<-Zy}MS0EGdDJ~|<7eCxpw%>uMAdLaxh>Lj7YU}QVZO#)CbyR+c5NEztLLQjEqh+2U6fNyjGtr%PLlF<wTDMkpfTg"
    b"*iCrSQlRqlrH$vh+NHL4|;Aaxw%K<dMLAZh=8!h*58q>^y}fiDb=!8P{OJ6QhYeZc)+S!9zjLi2N=*tP7HzE&fJY6#R{~#dJ83OUXb`04K*+@9;AY$)G"
    b"p>l7Z$deF+fuf*G@b;DkCA8L*Kr9zSOp_)d{8cL&5oz8QPSaS=LSxw)cry5GE>Y$;$;Z5_Pom@!{<4<M1`;5joP%VGE#&Yi=q;c=*QVi-7Xdt9&IBfMr"
    b"1iG;N3MO+WZ^mt`YU8k43>v9Dhb1NvMIES7yo{(Q@PfdXrG0d|Zc!dmt#>6y_Gw3&Ur${x|Q0IiG=K|nh9uv`|zQtBwGcrdPoAnzGwE#`T?X;(W+Fela"
    b"D5RB?CNj|kjSB~bLncPr3wjpnK5Y~_eM-&*E4KjCHsBT99ttMc8Mh1lx!H%xu6XotTBCEgYQPnPX<SRf5kdHNMYRiR+og0iR57;<2gI16d!QOEcNO=r0"
    b"J+&}wNs;{WC`F%WK$~8(FAT$@|_IM^@_G)hrcT0MY7f;14?JXw{`cMmAIZ|Rt6}sIKP0p;1y)MkI>u_x*X~k@%A}PV?-oOaTsE}c+Y&Z;f6<9DNFNtnB"
    b"4&n3w<VD3z-rHn2pM?NLRnm{hC@4lQsG&#R-~&{$&3Rc;@KVQ7Gk7HEUs`jL&s=xZ7+WE-CJox*YTgl|Blk1Tr(@#8(QSf3N8Qh-K!ja0@Xg8mXG=T)h"
    b"^klVJv)^i>qgYr5>w)R{kwU%}ntvP{D#b9NI*AU1VyM{x+t`gRVF8_O@mTpN4oyJ6Uov+NC1jM3?)Cf)Dk4NYQ}L-3fqzR-nDj4u5U0Eu`dtQf9}X;Kq"
    b"b0Fr*z$UL;dEE;$uUJ#T*JR}(c+1fZ?(Eb@-vYzCWMH>M-amBLq_-8mZ@zx|Q?069SBSL_C*96`o?6{ib=9>xeuCI7-+F({M-N|w;F`o@KG)^gs38xfz"
    b"gn5h<#BY_D5b5l?w#)>i9gZ951U%y@5{doPdB!6nw+l-7m^zR2Fd=y2t2hX}>OjvCHr$GagfxA9lF)2%qXKzAk;TVIyBiKX%kbk!Fu<uL;K(_}9`z&h9"
    b"Yd3c^~+v_F#`4|q&ED8r~K9jx&w?50{jix;1X$mpf|oSOEw|e0B<}fkHj<C6$grV0zNWXr2Z2uUO+3tL>Ms0*%s|3*+S5X!h!*ue<uceVBX}GR^#6oto"
    b"ebk44Vf}A%6}?M0NvVG|&WW;)LD&7AhZ((T1ONNCqU7kG#g{XN{T9g#Hgf51JXBfyBPxRr;R2hyw-*71GEuAto>wMdF|m<t(GPEy87>cmmSj$VvW9X^H"
    b"Tf=oEWekZbVe{2<UycGwm<0^q{k+TuCjdN^rdjQGnLh8R_cbDZHKm*41-Nd7l*81Us-_X;)Qq<^O?4AhuO{zhhj_Tbj$WYKhhgliCld>174&zD`XfEpK"
    b"{Wr+YmVfg2`1U8)IQ0bFl0x5rC-hwJ}XBoP`eqnWI$i#uDK00(?Wa@Q<r^;MC1o%LVo-z6cXXFcE&gsEH5^AhlL)?M7gcvyv@AwEYV$XpXw@@G$&Jbcm"
    b"O?{~{5Q3!6h3^rO^Eqh*j-T>^zS-~IE-vjB5I!|-_8a5q{?3kG7FvAB8)nS9aQ?)EFULdv7g~JlI^vfIFlR@#DYW>Ef)-mrjdAz7&>}oPphXNm&?4!2p"
    b"~Wf02$x@IkpK>8aSJ)-c9yR<X{|3d$@5r^!MMqGeq;ao7E%<C|B?`Vg%V9wXY6p9zPQy#Nbx~4fAJ@TKx2o1&B-G#&U>UUWZZytk<~c*eE$xdLyJC`4_"
    b"N#Nc$f3f7(a~HtsvwMgOT?W=5jq9BR3hNdCxxsWr7a?bH-(YiS#R!+5a*maXPRDa&bQsD%{8Hjl>?KDBPb9ARCkn{B3eCNC>k_`W4Is;EMbT$UQ=hlR?"
    b"l=>gW_a^}%1gONdDj31zy4g;crH*wEG{kI*RQ&R`RknkfKfNDg}?gJD<->yXX`dVzHU0+J8~1WgVOV<>bW=V@qDP5((d!ZgbZ+LC<GYO-*24w_6F9EwL"
    b"$%tyQtzeJBk8jG|Q{2yaN{&h?Q>uycqR@5dgAWnkZhGn#-AGxJ~IL{{A^-xXTpW?#8k=8xdf7Zdq1J`}$&#X9r&;a*)i{$bWK;RhE7&{rX$Z+sfzx>(1"
    b"f4~vO0Jxk7pG}XZqBRK{y7;)fKdwK2T2VN}ktHn{66$vwKT2THbH+t}b%~h+llJe=ya-CqS>CBUTk+~ov8fC&yZ)lSqYEI5Nyxxdv5U6^N?6cSNnsXQV"
    b"%n74h8!RkUHToKPB+zBTtGY*@pfcw%UqP<h>L+B5$ZQw?-E;JH3D{E&IC~(mW%W=_(yi%hp<Y({1F|&dHIk}QXyk4KwiJV_upZ*3uCb`iyKRZC-#NDf_"
    b"0eMfKi%WeZJJ%kLe#i1;+U5-F{_Cekt5TLt^<}V2x-w(=k&`$d!JTBrGU8#UvM~O8x?Fd@29TU$~qxsOa%djuE2yL;jAd8h&%A)dv~tZ#F1@uX#KcBPM"
    b"ohVL3BYP0TD4F@c$L#~ej@Oa6jpewS${=u-JhnDCXe{VjXH(FL))-1Q~}{oUU0!K3_AQbm#vtqbKB^Gmw$`YRWK`BEgL1!jWTD5U!M;rMb|uV?l$!j<m"
    b"3n!NVbDpbx5BvfB!>9f>liBvSoUR7kq>|Y0F&#+t?GyddLHT#J-ePuqi$ul9X$IZejG>HcS{S}*am1oz?YNhuvKSv~P+D`xJwo2M94b}5#2cM~VqlSlJ"
    b"YUI>-Uwj<1ZSZ!mkV6C6wVUHAICJWS8Dn7ll%S0<z|`$k7EVz@6Kc<zW^8K3ra9&p_GDyB(;26od#A#Q&x|I&6z3kjH;;qq&3@T_c3tvONm*jcr4X`WI"
    b"r!1RtIYDy87s0NQt5Fpr;tvUJ=ULdM$aH9FfoVeZ=9-07^+8z_)qy$-&wg`1Q$2)5VA*r(G_3n3=!2f%}5J9e}ROM?g6HbNHe>Xb}8DML?y+ieDmsF#&"
    b"mKm@h{lnI|k59Hd^Mp#c#ead-%*q<r^Ez^kidln^D1UX$?GAnC0w%Zf5sbZxDYJ#v9wheX%iu-&0A`OZB8qD$95Y#qm`Et-cgpvxO#E7xoQT2EU8XE{r"
    b"fX(2oNfu`iVcu*Qy>R|j`g&N&nQ)ZTJS!-228c6IIJ@G2|hi?%uSQckV-L0@u3wf~l$HeYk+;ut-}S8!{*?Po8(+nq)-S-o3Sgg6=GEZM8u9C$o4gOK>"
    b"kI@Dx^dgbU<wY?lm3(<YO{^n2vu(7YF=NZy4*x;{@FNGSuPobo_eAO4M8y#LqI6B(q|Ih)CpMw)S4jo)s!hVlhOSMBQNBmK~8Wo!AiLOLLMcC&4$?fQ<"
    b">)^&gBKwKM{`h-vkA@nhd7XP|7?^$650d(iBhS8p59Ir&myXOv@c2W~qtuXI@89cnUEw7-1g~;&b3dh?rd)%fW5FpnnnXBT1^~U4;u;ETjG4P1mbQ+0D"
    b"-sC_35{JAXqRexRa|(2au5#8E_9vdHHz8*hDg%y1G7&92Ey?#r8))%33uM&Bs3lSK0vnMCIGB`fw8!L5(isOLgZb&Il7KMDA}%1Rj$K)+$Ru{HOsS~3N"
    b"R`JrbgWRoK#7wYPS(D`RFc}p#ln^ho<?~AV9_RKFMtyxeeQS-1|pK-=pe2FxNEr*XuaT{eqikNX_;!K+(rFKzYkGAY+_Scpw^`I%dX~{2V-=#{G6cUB@"
    b"EgP=2lpLBweQvy?~Z1O%X+rV|D*Wh}eMBjbj9@MYVn^mBj#Q6J<7GOn&I=@OA+KAMalAVZByR22bPr`A`yLV`{Pl7XOAE55&#m+Y3hK9&n}RM0GC$XXP"
    b"_K-Pn>&->a#HwJE|_Yv(Y`f!?Z-APUIJ5jRe1^PK?%5EzrROS`EK{%@UW1DQO+N*;Sb&qG95xO_yb-sr^2pEY_8A}eR2}6!hH$$gv&Uy_lk6|o*L}Ave"
    b"p`>pL<JGCm)wqACtn~M(+18TMsYJ(4uL4KqI37TuFV$v#4qcb;uT{=p!g;|Jz(T$k%f<X;vJG5GceAetwJcL}ta~}^JAqw(H96Lx^ZBLp9YfvJvoXSrd"
    b"C#N)W__*W*3s<v<Qc7_u)31#p5!PcluZ(f84satY&>*C#-Y8U;vJ_JTEpt)tfKeHr7_PF?iIfa+=Cx5mjJ~?5A*pdi#cIpbG*F*#FL<&<2ST=eL#@oK!"
    b"7tcW@ZG!AerM)7;3<EQ*TBc99@N{Q7uB-7q5@%aO9CLGR={iP{ysk#vHK!)@vzU#;qJ=^?Qv&KaWa&`ExO^+!yJo;p?MZW^wM;C7-TKw6J=8d1A(?7qO"
    b"O^n|L+_IMD=#`&uymx!$ZdZt%jFgS|)Pz>v2GR|g-cl@rvwuQ-4tax-2+xi6&<$XSGugd{{i;ABFAGbH{|=8!S#%6jZ>JDH5f`Q2;`P`hEdWgIF~?O!k"
    b"wNsv=c6&{xJp3B#}rQgMpO31`9Zc?uCy<oX8MxuEiDi6o!>$-2zn>tz1PC}dyJBslTSrV*_RnRBd+W2cRba-RXwtRg+@IewG9pK0*hth#?<)BR(=p3Mx"
    b"xOSa9FD{<zPCB4DP7<ma%i%qUIoCmgR&0_!HjJy>M_PzDa$@<BuyNuZb^)n`QQ8@r>Ih?!0gyoX=<Z&MVt7A>#P9X;f9OKMbzWGX(-4d_0*p(b=`Z;-e"
    b"`h@;yuMIi(Q{Fg@YmyQmVKxC(h%+lGiO}-b(cl~j<ojCAALlQF%O2o(uZ|{9-K1YiHo5V`9PERBl4K#wpzf&KlYr3%*L^h4N8se^Mh9#_C27a9!{f$;X"
    b"mf7Uni2;6-)MVh)+o_EYfR4AHQGO!v~(_MBh8w5B#h6!Go`(;s`&IO99MUdC2{U-GVO*4zR^_@~Fq`ekbaz+~n+QuMkSOp)2r#KdS3k|2Sl9@U8pOdCQ"
    b")JivaB0PsP3Glpi05PG}x^XcYv*h0&$Pryu2u7jcw?o6~Ds5#4d9opNO3Pl`0_QTZKgjVGM#DR6soi8}AuHhy`*!qbg^Yog-#OdZ&)WTx}4Ks=w{-YQi"
    b"W8a>p)cSv#eUHKgs&GHtt^UoAdh-#vT1!z5=jw?CPGn2g41Qw%i<s-k>noIW0N0ZSkC6e(5aczigl11tg*hfK`#r!9OL8&Pf0#*MhZQsi4_mN`q6k|uE"
    b"5R_Up%;LFe-j;kO8DU^HlA&e?k!tJH!5pnriocfS!?%Up*`acFNXc=tvSc0JC1v<gIq`@x12K;|Pp8m2e{qF68v8>>kM*H)kNR}3Gog5d5H4QcA1E6Z|"
    b"NTVWZD^gimpH{23^`XjU|wY+Nej|rhstz9CoJ>}trI5g0Hw#~f;bOpoygcc<jN*W>k~Bz)ApefYFW3us73j}k>M|H_L9Q0V2OTcQA8$<z<No6#Wo#iol"
    b"{!pBIgFL3O>Mr)=BMoXKQR2ePriiQfSmdl>jM7tOMju)|9HR$bn(?q4&w>H1cc*$o_L^we^YVTGStqb0=9uR**0mp4*1pNmctLV7;ovNJf4gid%&1MZa"
    b"A-#(eIuC&FX}$*A)8Rvt1z>xEzPxu{z3cLf^jN7C}ei-O>8t$GzzKb1p%1nJ<S`4s{St1mqK%G{&K9Z0lJ21D(!WL-RefG$zWL4KLkFzHlDLSU%fq7MQ"
    b"2R#fO$uqazZKILmW0Cn3_r6XhpaGOXFR3Qnai6nYiT1cHR1^Z*VxHr2$bQ7G7!c_3ras3LS@{u|x)0#|S<dFmtS=1_7r@uskc)AWyCQ+p^kbJ4C07xFi"
    b"Rvp&kk(D^+v$1;k=w`l~WiykC7xs7!qf6tQGH31GN2=Un^XWbX`KxTY4AG^B7gOT}Vs3dw%@<jC(tuzgO!Bfv9Q;kWoyC$|YLBL4^|99v8IpD?-H#rjn"
    b"Hd#MJ0dB6Q?e@^`z%<3DM1D56*KP=J}(7)8L&VEXuKJ9z;f6}iQ!7|B%u1(l8ga&T~en|yp+U7t1S+vOhZ<KC%f`*5qnZLkS57B1M7n0BU$(TN$0F4VW"
    b"PjKqq_r^kWkxF_bq6DDZM1KwPbo;Q#g-RMX!yaq<9`{&aK#_?!%%oOEsTiy5gb7qufqw($@7XnIAqo%siDiR=qvy<Yu`L{<sz4)=U6b42heT1h;99y;T"
    b"`tTV_%+_1&s(GfKHn4xq4G8jG|i3hONQ-ZK7s@i0vVV;qJg%U4d!R`<iKva%a+01^$xB%b4zT`BRXzcMegb7b9gX)~QLh=kyfdATfv?dHl~LSSi?Ca$8"
    b"dp*fDHTX;}a*rS<d8WeewD;tuFMl*dz-8Ok1z(t&5Y#mGj8Any_4Ydv9_SSH#6^rb(S&U6&);dgcYqQH`!?%Ae_g+$>D0c&Jfxj6uVtx3QlLoJ$TMT+7"
    b"R#`b4Z)ixmk_xvTX>zN{zys^8bRNR6iUGT9)&XR*iruw;xLz<XXO+d~Hu*}i`f9_zF+$yeia1D2Kee)+>_W*WOD^H_T44_v+rnEDfy74JEE~77D|@+Ln"
    b";{U66^)Zi+Ja7G80F55sxqHNwj-3ac-Ru;;xNKOsHQyD7jOB+n_B6r2$$k%zL6Smd3-M8sftZ1yDhOk(j&!|Nf=5yw3`jwPN{{|KAYH-R@tYF#$E;9!!"
    b"mg2ijq13#^E<kGm^k$pjnjz9g-JgM6Y>E>59aD4CYkNc`Cc9oE=jOWIczuP^)6jRZQc;+0N&&Ed=IaF<3)P`yoD4<z<k<dYe58?kgquzA}oh_*NVmOK@"
    b"nVzyaMt<_JEyRH~UcU`Xk{)<i%qpAN^)LUA-VgTz}JhB&}!%5c0g+Nv@Tr2v{Ut%*XngO$2h%!*EltivtBAdwYUwyFGi?O^$lcFj4rx!=1jzrM%H;Ct#"
    b"ik4oUyMBXDql%7w1W%;v5t(b$IrDG=g(sn1qRn9Ig4jEK{6>Kt~!Kj5;4$gJ${tVl1zNd!UYpBmi`|_1KZutx4`(ByWocgIB>h-hDi}<;ur!H{RRqyha"
    b">ux1u(?il>?z;Em&}(|?*N<iX@oE(ty1O`$2=s-n%20=IphVWei{Db#<G5Yd@6<A`T3bNr4A{7r{(B6wCUTa5nKcA8tyit2$NF~~F}_L`D&dZ5RyEWN*"
    b"TgOoNfdFxU6oen?3Fl;ByZ(f!ECBunhSFgO%`@_k)Z*W6G8(%23eqq7Gw<2vrjgHR0K#-403Ew72!vbR3%#V)Y^*Mp#oa|fd@>xgdI^%*v%>r_=6Ief2"
    b"hlH8v6XvDAk~Am(roKQZT&8=5KX}kn2DjWL4MN)x|=}dQ-)oRoxm&Rc<hOn&V0{UQ$sZs!573CUUh`$(^XLM=Q3mYXnkmBacyP+d6g(o(({Xm;AVk=?b"
    b"FOe`FLNxBc1{+S4{+YeK4f!n2C|KP8wPs{|~2fnO}?m^G7gvE&zP@z!&H8l2eF;Od;%hLPdb{_Wzh(72hwt~Jz=@#au}LPWfp-7><nI<UAZ;GQx%<jxG"
    b"69nlQoXxQoJ1(IVsm*U1_tr>=t6B<f4yTPEd=!t6=geB?bG0+7=$1Ayn&jbwisoCl!_>3|ZrS|qwJrTP1*SlK3zur-AQnShb$uAx#0r~T|O_EfY>}wTE"
    b"ul5Jlt#my{+8<aTW5bcRT4F%)wSUj8_6I+;H?~F~BErivuM~gK0#XX+?R!A;sHoXfJ&2A(mLm)3f%$GHBij_sB{nc-IjquUfU~-Nl%zGe4QadtUn&X-r"
    b"<=}|c5$*p*R>&zE~Y#gtH`QQo@?*=<y-e$-UaOs>?k!!>QS;~0oQ9ks{>i^^OG<%R3Mtz76Wc8d+DD8C3p|JO~Jmm{lT(sEXO^fAdr<89gc}?ieEhS{1"
    b"@$m2!#wumq<R9|IHA}60uoi<p{nF4}M2krsT1`D@f!1sJx>Te%lI+662pP2-hwM_9`QuAT}grMWiSbS@#@vkgvw}Gg^-meeP4Fp=)ck^BArg6jB*T3_G"
    b"w~q^Ir71{_Qz3=OQ={fl6Ez10li2S8%V5sg!kH&J=5N=yv_Y8II2I`?J7{@TMWo)|cRFnTNwUG8Xu3@;g60q2^6WUvSN+kc{cv-&pXr1&(auhNcV(};+"
    b"C&W7fzverwX>mx>zy-V+x`-z@<DVrscMIPaT!9)_5@<?Xm+F5XXrh#DG^lXnw6!bw&j1K_B^Pym4e}*N!bUnPE@nG`0I98V-O=p2aVKT5>Q~%#l3RoT)"
    b"WthZ8_8XZc_(OE92<qYh$PLYZK}~X7V4k#||8%;DG+Pju)Ouy>3=`(d^lv2>*r#0%fz*JRee>53G0tzaU9g4cPbc?_r~kk~d2M_8Z`GH(AKz+xrfK7%0"
    b"NhB%(0~17T9ppQAMfeFp~i|!NJlgj-Bwa2|Gzf*fP4ns*G_q}dPdlp<f&TBX1uN9SgIXk(q;YLu(;09wJe*28=|NpHWu!v*`4B!fAh}39V5(SgWHErzg"
    b"e|T;Lr!vRh@c(tSN|Kf+)LSz%=cW3Zmda86T|Yc(CAf76f<1HILT}9ywr-!rZZ(oPRHIN_x7|5ffQ5Wjh~cU<%kzHx-m-q!BJ_L>q>yG4!OVP$ZTv8<U"
    b"n-7LwEB12*T<*;#D;kI!yE+6Rau!OI$O$RM=kJ0hUCGwlO{b?G58Kpep@6UXG7)lzU%yONznDj5Jbe+hT<7hfR)8aay-LN5{^6|hE%#L@eoL!%V9w>cZ"
    b"26g>xMZAGOx@&T>nn6!Z}c0N%~Ad!drA{~-l@Zjv+Ms?98l1HGjMpudm2+O3lAyRp5KXtjF&oxNDbomx#?AAmGl|8S8AlcfWKMy%^P)3M1pyPl}Buw~<"
    b"S^4az?r<qypr87w;(;Ue^4fHv(4S`AQ4@wkRjw)|ml_=7vel;jT0t%jR`sm(#}sUYSpG2!fokp`8JH8a>8lu`vtWh-u~=22POw2X3Vv94q8|xGe_KJ`?"
    b"SUz_O9gqg$+QvY9~I=&(s2vr`<0$L>|;i~i_}x9?W$X5*&}S+FxqV<+cjC30tiBU<yy!C+-iNzu<xzJWXMG7y8(9!=+S;bGK#R2)0&-92v>7Po7ej*^t"
    b"i1V7dy-pYlPja&3^bO4-IYgM}Sbv8u6eLp~r2dQCp&n0$^f}82#bp@{EJW?nr)<?5%}LSFq6)i_H>OY*zk|FV*F!D)D~RTEkYKWVrB3R&{FHSdsWIQ!c"
    b"oPHJ(WERzVdrcxgNJvF;hPu-m!wT4aLd=lAH`Z`UYA>K-rf-nYuR=*~%17ZJ+Cwb_D-IQ1zc;~4@raUcjWo^sY7T0HB}b=^AwhNl{)Q7VZ8DfRcYJ(Ae"
    b"r_`wdR*r9E-B!tlC)za}*@ZzR?gN9pG-*&5U<Zkxll34vpXU1W*$s-06XVx&DZpVC9Pz(O9&A)`8UI`-aPeIUYmnsrA#9Y}%1t=a3gse&`=1zIrHYw|t"
    b"*ixr`t4{m1PTRI*%PGh%+76U~(Y4Z3%MYZJi8Y9icN>L-@6AJUZk1~rDhNJ|QSAI#P1vTZLjGqPaLio|QMSQI*)UDkgn?!~WOa12`g*>W=EkQmzg7j|b"
    b"Yc)tw13@Pg(NOZq{y9&KSHQ;g&wa#Xe@>;?pigKtiIQaifdvuLA5oisU(e}u&B=263r&?dqfLw)t*)<X<a<ezz`oiRl&Ln5$rbm>q=dO&5D8o12!$eYz"
    b"|qdpMBFJkOraqT0eWlAa()J#4yz-aaCon^~mj79`I8N+-+mW!(W~%FSacC@c?s*6gLaFEj!PhlGamL$tfraOl}Grh<rU(XWU2ezV?kKo)vqdeS$EBh>K"
    b"dvE?FXN1?JTLV^52m*oXC+mjpNy09)2@+*M%J-@q}*@>c2GLU_c2^d|wbevl}^D!T(-qYxfwM7s2`qz%p-N!7<RHVJRs*T<@r497QZr9dk~Qmc=RTRTB"
    b"Huli$0aj_ZV(}&|QB@AQ$V46R?8n5kp<Ouc0u4mXNoUNyPt4G&}_FP_sC4`;YW{#WSyPX;~zd}iU=Mgv7Fc4jLnsfT<t<SpO<T*_Yb(Xa}=UV>WLg_Hn"
    b"S76I9bk72~$#6Y&-O3_@W_WuIZ@oF{E1t7b*g)jfY2Cx?s)aiF^<x)yYI(UbD;bw<)E=oW783hIl=pCd)2|RE_s2{OQ&985{$rL-&6(evh(7bVovg>}9"
    b"Q3g!p;A*m{dJozvPKqDb+hMLKQ9o~$3T9p({SJA2e#_~&z#yqm<+F%OX7-Q*Q?=7KrBGc>NxJ2p({3KG_zd0u+f5!tHAyq^DDRN*RRw#u*y}UUr2B(1k"
    b"$X@t)2$7q!4Ue9x!c!aP4>v>B25`!#bQ>>Yj*%!>gd^QZ??rbvL#`)}eg6!$obMR)tAw#d9se0)ybyG2d}`j*=x$7AaYit6~u*v>OQMqWB;!>M5A|X=b"
    b"1b>Xv`;=%hjfOP{^f@O4*bS=&!;3q@&SVU^RdlzZ>O`KrCfu0{^@WU}#qW{_^Ym2~mA>XA&3fm=O&1^+Bm+D~;!y`{^~)dtudK6)M^>`QcJ#;E!aOu=_"
    b"rOPFvH8Cq4>zl3k<$wU|%vC4TZ>Y5f8W0s01Qf&d2CHy=p4U;v5mFH;MxWe6d+{(3AfHv;2dTaQE7z*B28PjEBQvv<4MDod%o8!}<Kti=i0Q=8&&ySr~"
    b"#N?v;G5Uq9_dV?oy;Q2Cr|m1f9{Da}zaT9(FSYe8`_Q&AVyZT?u(OOF3lEIJjWH46qrmWVY;TKGbnFL!5dHML0p79+x8NTRFHV%r5oxs}Y**cXnry{a;"
    b"upS~{Y`kP)lZXg+mXYjAbV_6^FAt?Z`EI@dKMMz15U1wY4*RKIS~1^uJPLKq+Q!nk`KS-%pO}l+Jz~)bc)G|b@BW_)9}X*0O|>R=w=51`^Rk_wqU=eV+"
    b"Vj~Z~AVqwOe(#e_*vXp2Q@vV2H^<LbYptF%fj0*H8WBW9zA$>K3g*lEW;xWi$dm9z0<`fAA-tCRA;(3~3f!-su3qya2yR#t=Un2JBGUzz!+!25_4aQMy"
    b"?Snj#TNVciOMJN1Br*Kp1@3$H0q3btgDi21{2vmM!P)d2wLm}fy9D^w`}!4bFZ=owbA!W*&zkePUjAHq}HCOjLS8v)=+lzc?mh>YbFT$%>({E6(b<Cca"
    b"6xabQ=<F`hV7-xfOLJA(Ca?nf;q!WO2eU`$qr1vkow?o0E0|1W16ib-a=1fB~i-39N2OURAV|@~0$CFDeNe2L1f(*zawCl5tpH_ULq7%wu1}jpa9j+N@"
    b"_q+|9OgKMtRSR67t3aqWit>XQxww0(8C+;RBDhi(z(9w$IL8*n-}CM&5L(vlSRF=>e5+K3MJ(4M#Mcr}N-Zq)URB^AIAo!;HD=Naf5`5=xVfl*D;BM2i"
    b"1b>yNQE|hax2vm88_M8TQc~O$VdY%D9lxYPezq%E`EJtTk8<J)gp96vM>t(^h;jJ8Z5g|`n)Zx5#_bgP{d{c6E^IU@<@)dYN(DiN6)Zk1$ehurBx{A^T"
    b"4EcPPwztsftXAXCs%gS5@MAeyEUV^nb2M+{>no3=KH{UHvZ66s@`<V}EE936wu5M$&NDNp7KSuypX>8V_9ob(U1te|iGicf+oiwViFzJnV5PgP4|f!V8"
    b"iiZ8%&_LXIr4tLy%#=An$)YTAY{2AR_~Tt7Ce44)xag+5aTfS;O;#7Dx5B45?fWI&TR=O8*zB5jFbM@v~M-KQn+j6BGYw9Df0cloB~BVPx$wxFLdj&7i"
    b"Ah|%4AJn8c@RMMCPwqq3QhlE4EbB>)Zfw3l~Ahhl{K$Cdw6L%^bnh0~Mt|w-iBK$rCDD&y2aC_Q`m5%?LPM5j<1)KK+lDX(~$%A`%*4<|rp8Yg1UfBF<"
    b"T*LzbA0F9bQ8V$`Rs;GB$NXh;^PH!Fa(bXd0&9}?L}?My!W^UDCA{<OhzTVU@9G%BAA8^&Q!!8?fhmENvvm%S?7>i-33!c~%wMn}D3Mt~pAr{UiiNvSw"
    b"euJE=2|;{<#JzRpgZkx$%9~{lBqbnvX!p$e6LLjADec7my>6CU^&^<MIdvCfky&rAS|GWcG~r_+Q1yh*4doP{0tZmR)b6n+-$oXR5xu9o8wb_PCdm(5+"
    b"n~*wcTZ}E(oAiG$7PG*`wz*T@6;%ixOGgv~8^DlaGHvDR;HI1ks>$(g$G`Kd%@51_Py9E7Ze$Ac#{=j)A99p0?H2-2K>`hisC}NV5lEz&^~!R8v*SSbK"
    b"ur_kmUzadT+pEkwaeki5eJ`^W6VY$o}z2{I#*3!eHY`_U%M2?~6y5mIeF4=jRb5!=W7%KYTPWnI^!p6Npr!@uoiIbI>i$>!qDd!dw~o4bzF*Q61OM90V"
    b"G6V>jEyn+lzt2uaPP#3IxO=4DmqB#52N2yd)!KhVMAz$9)rykvT$``Z1mu}0FAYXe5oY!ve$F{TZByBQ3?W4rzt4I4>I~TCOX<*Rof!Xb3VE;&;7+tVt"
    b"cc?y>Z56utidk0U&+6rDM@$=I`uHUu_h|2_=CF%3S#9$vES5FtFOUlGxjlBTd{#9dmYVa}j-E`F9r?S+(qnztTc(U6%vDYMeKyaMC-M~iE!#;LHL8N){"
    b"?Oe~5HF9>dh2-rK6q!FR)32_*^4~+w`c4aTjE}dirOr$6>>(+zThZ|31X$EzV*a`E27BLgMRv4`Y;3I<F}epB;=@04t807?M+TpAr3k#@4sZ-f#nrOYN"
    b"&A}B@zT1sn{8@*Yizy!WM|B<X)ffS&h%Q7II=;(n8rZd7#}s(3GK87quyHdR_rn8(G<CO?HG~c@;=PnXrc&c&ZPT5c%xJJM^MiLZzH#RQE$%apO7B#$h"
    b"Qw$>Lq<KG_(>Mx0MQ7^A&~m`Z)1NBRDP5>hZ6D8E_R*AR0`@0+XWBIcB-UGQl<r$W>F6cf{nXA|2<<yMD0L%wCJc)SQ3jC2`tK6ae=*d~EIKE&pGvz{="
    b"5!u9cec3^>@0Qa&eHZspvJ>`Zcw@Sg3v$>xlRz9ox;z%9aO>WID?_*o^4yjryP?z$;V^w@akHSZ5dWk_k--OuSWc8|t^031N6C@N>|CcR=cGnX)w&m(R"
    b"Ax2t~f`YaYp_R1-x4zdiXl(BN^N^hOL&&r*qtzb}pJss`0<O)p?rFu~Y$hjoIOvi$Ww#lgc`cc0O5K#M3=hzuS8JM4-8r4l7%ZD@_Tp>~=bGSLIA+*H#"
    b"+oOZbQagM5Mcu=Kw~ek9&>Pf<e1FQU7b6Hc!ZmdwIK|GL33Ag9CyyC?7}H=J2n~rok&)6*WY`5N(9VMSdtLIsRp{dd4FM=q7^;7SZOxdnblr%DxYT-$*"
    b"go;5h}RAYC9?~jOX}zWkNN%u~VeBTYXAx$YXH`6SAvwr`T0Jd4+!cHa+#xOtBrsk98mUENT~ESGykRu7t}jm7KUPW9?MW#`Du;sCdJa!MWh=M;IjE`S3"
    b"itdRC9mw;(g0zjK~l&sHiz-(!M>ha=Tfk=m;EuMQ?ycmR@*Jd#Mg3+##ss2-n1o7=X|+3TmdzCJ$>IeO}GR=rruB5rRz*2o4(d-%|{Jqm{FwL5w}>j;Q"
    b"QdbGG5PiPa3vqe#}Bkg`pQSnA`@aow^)`9!DuFASdusbsRS2d1Y^@uZCk&4v4^#r5J>&%~o&X(fsgBT@>oAVJFTs8C5dH5hBC)sDotNBhn!AO4I^?`0v"
    b"6oEAL@(D(S!_xG8f>AxM)Py*@wwbW%s@QJ7-|Cx>{gR*8PAPE{a`8WQA$-@WvP!y@w&8g(QuLp<`XIkW+S5$f$p&h_ynSm%ZOLXgP>GJCo|-pw1hG}sj"
    b"9Fpe;Q?ATQz{Ws6M!-VFoUcu(U|R?B}fvIpUO1a8?+Lfw;ptNCD^?_2L_Y83Ja8`H|<jV+Wqc*tBbbP5gL7aT#L;SRtf@2M<bzXCUuJ|19#|ah^9gUs7"
    b"L<Qa{zli!N{x`bS(iw+p0p_$2HoLZ6BVXTDjp{&oY$BS3c2OPd;k$6L?gP4^*rWSO|y)L_V@{N`||JbHIgm7=7R3@l;E7O2F!AkoFDr8J&@qdWxisA2h"
    b"UmLv6ZGbY|Q=tLUfKgLB(Y`%s%`O`pD7P&bX&>On?k<@Y1MYF+!btwJf6$)5P-I>BpL1+~l#<H(CIT6-5K-!^em&NR#p_yS1sYcG6)G|=Vk6GE-lx;_w"
    b"N9Enfa4cyA`84h{pzSWms0!1~S>!JuyNbK&v>Tv+G8jW^q%zBaNXjvrfLjnaU(QTi)Rkdlurw}-UuVp^Ap&=SP^>AXJ?n`S?i7Z3f2M;W0g@p{cE{2x!"
    b";-JiOE6)&#d@PQj+w7pjC?4viDKddAtiFLGbZrQS*Gzy++(E^|{a~r6G=vidW<{S-E}w_Xbx=mC7iE!dOX+zO;3U|WR|dcg#aJdE0D{jNS~lvNQWYlL4"
    b"Qey3*`y$a7AG+I>@!Mg7@&hbqduU47#RK*^bg9DJ4`PUn^Ii5UF0&|8g={4Eql1z1_qLCHFuNIVRf9{{YFuBj9Yv_2x9$_Q}pvNH9;L4-yGX>*k|mqD^"
    b"jbv?CP^6!I*YE)kViXO;n@VbEer+t6N!5J<<5-_z3)XZTI2xQ@{PE$%mzr{1_$gJj}<A95znC>)H0hps0L4KEY>7@Sxd*Jtu^{=tXMhgugxZ$o?`gk+*"
    b"FW05Ny7ODGFSuY+X|C-U|Hj)HBVkj?%8*Je>Xv5abdn@ikkQ3fy6j%apJfH-=pC)&?ziK~zudp-TgN=w_))l-jVbxLa08>>lQ7L8n0nVrk}$5xep{lCQ"
    b"HdTa"
)

DEN, ANGLE_COUNT, RATIO_BINS = 128, 4096, 4096
PENALTY = F(3707, 5000)
LOWER_TARGET = F("1.40095")
UPPER_TARGET = F("1.404502384")
PURE_ORDER = 360


def LOWER_GROUPS(src, extra):
    return extra + [g for g in src if g.get("transfer")]


def finite_game_simulations(games):
    """Sample each distinct nonpolynomial adversary used in the game ceilings."""
    import cmath

    rng = random.Random(14232903)

    def normal():
        return complex(rng.gauss(0, 1), rng.gauss(0, 1)) / math.sqrt(2)

    def phase(v):
        return v / abs(v) if v else 1 + 0j

    def physical(z, w, rule):
        if abs(w) >= 6:
            return phase(w)
        return phase(z + (rule[int(abs(w) * 384)] / 1024) * phase(w))

    rows = {}
    for key, game in games.items():
        for _, (kind, data) in game:
            if kind not in ("radial", "bent"):
                continue
            base, aux, left, right = (
                data if kind == "bent" else (data[0], None, data[1], data[2])
            )
            ident = (
                kind,
                str(base),
                aux,
                tuple(left),
                0 if right == 0 else tuple(right),
            )
            rows[ident] = max(rows.get(ident, 0), int(key))
    worst = 0
    for (kind, base, aux, left, right), n in rows.items():
        if kind == "bent":
            data = (base, aux, left, right)
        else:
            data = (int(base), left, right)
        coef = [float((l + h) / 2) for l, h in radial_prefix(kind, data, n)]
        if right == 0:
            right = left
        for rho, theta in [(0.41, 0), (0.68, 1.31)]:
            if kind == "bent":
                a = float(F(base))
                p = rho * (1 - a - a * rho * rho)
                q = aux * rho
            else:
                g = int(base)
                p = (-1) ** g * rho ** (2 * g + 1)
                q = rho
            rot = cmath.exp(1j * theta)
            bank = 6000
            total = 0j
            for _ in range(bank):
                z = normal()
                w = normal()
                x = rot * (p * z + math.sqrt(1 - p * p) * normal())
                y = rot * (q * w + math.sqrt(1 - q * q) * normal())
                total += physical(x, y, left) * physical(z, w, right).conjugate()
            expect = rot * sum(c * rho ** (2 * j + 1) for j, c in enumerate(coef))
            error = abs(total / bank - expect)
            se = math.sqrt(max(0, 1 - abs(total / bank) ** 2) / bank)
            assert error < 7 * se + rho ** (2 * n + 1) + 1e-8
            worst = max(worst, error)
    print(
        "Independent finite-game simulations",
        2 * len(rows),
        "largest discrepancy",
        round(worst, 6),
        flush=True,
    )


def independent_checks(checked, games, den, na, bq):
    import cmath, bisect

    rng = random.Random(14232026)

    def normal():
        return complex(rng.gauss(0, 1), rng.gauss(0, 1)) / math.sqrt(2)

    def phase(z):
        return z / abs(z) if z else 1 + 0j

    ang = [cmath.exp(2j * math.pi * (j + 0.5) / na) for j in range(na)]

    def feature(z, w, shift):
        iz = int(abs(z) * den)
        iw = int(abs(w) * den)
        if max(iz, iw) >= 6 * den:
            return phase(w)
        d = shift[iw]
        D = 2 * den * abs(d)
        s = (2 * iz + 1) * 32768
        j = (2 * bq * D + D + s) // (2 * (D + s))
        theta = cmath.phase(z * w.conjugate()) % (2 * math.pi)
        a = ang[int(theta * na / (2 * math.pi)) % na]
        return phase(w) * phase((j if d >= 0 else -j) + (bq - j) * a)

    worst = 0.0
    tested = 0
    for kind, row, coef in checked:
        for rho, theta in [(0.29, 0.0), (0.72, 0.91), (0.81, -2.14)]:
            rot = cmath.exp(1j * theta)
            bank = 2600 if kind == "pure" else 9000
            sm = 0j
            sq = 0.0
            if kind == "phase":
                par, shifts, _, _ = row
                mix = [(float(F(p)), sign) for p, sign in zip(par[:2], par[2:])]
            else:
                p = list(map(F, row))
            for _ in range(bank):
                if kind == "pure":
                    x = y = 0j
                    for j, pp in enumerate(p):
                        if not pp:
                            continue
                        v = normal()
                        u = normal()
                        h = rho ** (2 * j + 1)
                        a = math.sqrt(float(abs(pp)))
                        x += a * rot * (h * v + math.sqrt(1 - h * h) * u)
                        y += a * (1 if pp > 0 else -1) * v
                    # An unspent part of the tensor norm uses independent padding.
                    pad = math.sqrt(max(0.0, 1 - float(sum(map(abs, p)))))
                    if pad:
                        x += pad * normal()
                        y += pad * normal()
                    obs = phase(x) * phase(y).conjugate()
                else:
                    xx = []
                    yy = []
                    for d, sign in mix:
                        # Independent grade-zero and tensor-cubic Gaussian pairs.
                        base = normal()
                        cube = normal()
                        xa = rho * base + math.sqrt(1 - rho * rho) * normal()
                        xb = rho**3 * cube + math.sqrt(1 - rho**6) * normal()
                        xx.append(rot * (math.sqrt(1 - d) * xa + math.sqrt(d) * xb))
                        yy.append(
                            sign * (math.sqrt(1 - d) * base - math.sqrt(d) * cube)
                        )
                    obs = feature(*xx, shifts) * feature(*yy, shifts).conjugate()
                sm += obs
                sq += abs(obs) ** 2
            target = rot * sum(c * rho ** (2 * j + 1) for j, c in enumerate(coef))
            error = abs(sm / bank - target)
            sig = math.sqrt(max(0.0, sq / bank - abs(sm / bank) ** 2) / bank)
            assert error < 7 * sig + rho ** (2 * len(coef) + 1) + 1e-9
            worst = max(worst, error)
            tested += 1
    print(
        "Independent Cartesian Gaussian simulations",
        tested,
        "largest discrepancy",
        round(worst, 6),
        flush=True,
    )

    # Adversarial alternating optimization of the two-term game. Estimates
    # for the two functions are taken from disjoint held-out Gaussian samples.
    def sample(k):
        vals = []
        for _ in range(k):
            z = normal()
            vals.append((z, z * (abs(z) ** 2 - 2) / math.sqrt(2), normal()))
        return vals

    def proj(bank, a):
        ss = [0j] * 3
        for row in bank:
            f = phase(sum(x * y for x, y in zip(row, a)))
            for j, z in enumerate(row):
                ss[j] += z.conjugate() * f
        return [v / len(bank) for v in ss]

    q = [1, -float(PENALTY), -float(PENALTY)]
    train = sample(2600)
    hold1 = sample(26000)
    hold2 = sample(26000)
    best = 0.0
    for init in [(1, 0.25, 0.18), (1, 0.2j, 0.09j), (1, -0.2j, 0.01), (0.2, 1, -1j)]:
        right = init
        for _ in range(14):
            left = [a * b for a, b in zip(q, proj(train, right))]
            right = [a * b for a, b in zip(q, proj(train, left))]
        est = sum(
            a * (l * g.conjugate()).real
            for a, l, g in zip(q, proj(hold1, left), proj(hold2, right))
        )
        best = max(best, est)
    assert 0.68 < best < 0.74
    print("Held-out adversarial scalar score", round(best, 7), flush=True)


def main():
    import argparse, json, base64, zlib

    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--exact-only", action="store_true", help="skip Gaussian simulations"
    )
    args = ap.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O. Exact comparisons use assertions.")
    get = lambda p: json.loads(zlib.decompress(base64.b85decode(p)))
    src = get(PRICE_DATA)
    extra = get(EXTRA_PRICES)
    witness = get(UPPER_DATA)
    games = get(GAME_DATA)
    old = dict(get(OLD_POLYS))
    for i, g in enumerate(src):
        g["polys"] = old.get(i, [])
        if g["polys"]:
            g["transfer"] = True
    start = time.monotonic()
    cubic_check()
    check_prices(src, extra)
    low = joint_lower(LOWER_GROUPS(src, extra), LOWER_TARGET)
    caps = uniform_game_caps(games)
    assert (
        caps[9] < F("1.404549")
        and caps[10] < F("1.404551")
        and caps[12] < F("1.404565")
    )
    upper, checked = upper_proof(witness, DEN, ANGLE_COUNT, RATIO_BINS)
    lo, hi = conjectured_value()
    assert low == LOWER_TARGET and low < upper < UPPER_TARGET < F(
        "1.40457593466374"
    ) < lo <= hi < F("1.40457593466375")
    if not args.exact_only:
        independent_checks(checked, games, DEN, ANGLE_COUNT, RATIO_BINS)
        finite_game_simulations(games)
    print(
        "PASS",
        str(float(low)),
        "< K_G^C <",
        str(float(UPPER_TARGET)),
        "< Haagerup conjectured value",
        flush=True,
    )
    print("Elapsed seconds", round(time.monotonic() - start, 3), flush=True)


if __name__ == "__main__":
    main()
