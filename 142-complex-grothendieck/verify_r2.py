"""Exact certificates for the Track 142 Round 2 bounds. Run with python3 -I -B.

Optional simulations use floats only after the two exact proofs finish.
"""

from fractions import Fraction as F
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


def coords(angle1, angle2):
    p, q = circle(F(angle1))
    u, v = circle(F(angle2))
    return (p * u, q * u, v)


def powers(p, q, grades):
    out = [F(0)] * (max(grades) + 1)
    for x, y, g in zip(p, q, grades):
        out[g] += x * y
    return out


def poly_sum(*terms):
    out = []
    for c, poly in terms:
        out = add(out, scale(poly, c))
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def damped_polys(l, r, c, e, p, z, grades):
    one = [F(1)]
    m, n, u, v = [powers(a, b, grades) for a, b in [(l, r), (c, e), (l, e), (c, r)]]
    j = sum(a * b for a, b in zip(l, c))
    k = sum(a * b for a, b in zip(r, e))
    D = poly_sum(((1 + p) * (1 + z), one), (-p * z, shift(product(n, n))))
    A = poly_sum(
        (1, D),
        (-p * (1 + z) * j * j, one),
        (2 * p * z * j, shift(product(n, u))),
        (-z * (1 + p), shift(product(u, u))),
    )
    B = poly_sum(
        (1, D),
        (-z * (1 + p) * k * k, one),
        (2 * p * z * k, shift(product(n, v))),
        (-p * (1 + z), shift(product(v, v))),
    )
    N = poly_sum(
        (1, product(m, D)),
        (-p * (1 + z) * j, v),
        (p * z * j * k, n),
        (p * z, shift(product(product(u, n), v))),
        (-z * (1 + p) * k, u),
    )
    return D, poly_sum((1, product(A, B))), N, shift(product(N, N))


from functools import lru_cache

# Bound a complex polynomial by evaluating on the closed upper semicircle using
# rational parametrizations of its two quadrants. Coefficients and values use
# separate roundoff budgets. The interval between adjacent nodes costs at most
# lip / nodes since |d((1+iu)/(1-iu))/du| <= 2.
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


def reflected(v):
    return (v[0], -v[1], -v[2])


def terms_for(row):
    from math import comb

    angles, gate, d, grades = row
    c = coords(*gate)
    d = F(d)
    assert d >= 0
    assert (
        len(grades) == 3
        and grades[0] == 0
        and all(type(g) is int and g >= 0 for g in grades)
    )
    m = len(angles) - 1
    return [
        (
            coords(*a),
            c,
            h * d,
            tuple(grades),
            (-1) ** (h - i) * comb(m, i) * comb(m - i, h - i),
        )
        for i, a in enumerate(angles)
        for h in range(i, m + 1)
    ]


@lru_cache(maxsize=32)
def series_weights(n):
    global COUNT
    COUNT = n
    return h_coeffs()


@lru_cache(maxsize=512)
def gram_tail(v, c, p, g, n):
    global COUNT
    COUNT = n
    box = coefficients(damped_polys(v, v, c, c, p, p, g), series_weights(n))
    mass = F(1, 1 + 2 * p)
    bound = mass - F(sum(box.a) - box.e, SCALE)
    assert bound >= 0
    return min(mass, bound)


def check_component(job):
    global COUNT
    wt, l, r, c, e, p, z, g, n = job
    polys = damped_polys(l, reflected(r), c, reflected(e), p, z, g)
    if n == 0:
        raise ValueError(n)
    COUNT = n
    ball = coefficients(polys, series_weights(n))
    while ball.e > SCALE // 10**11 and n >= 32:
        n = n * 3 // 4
        COUNT = n
        ball = coefficients(polys, series_weights(n))
    tail_bound = tail(polys, n) if max(g) <= 10 else None
    if tail_bound is None or tail_bound > F(1, 10**7):
        u = gram_tail(l, c, p, g, n) * gram_tail(r, e, z, g, n)
        gram = F(isqrt(SCALE**2 * u.numerator // u.denominator) + 1, SCALE)
        tail_bound = gram if tail_bound is None else min(gram, tail_bound)
    return wt, ball.a, F(ball.e, SCALE) + tail_bound


def upper_certificate(witness, n=182):
    from concurrent.futures import ProcessPoolExecutor

    total = sum(w for w, row in witness)
    assert total > 0 and all(type(w) is int and w > 0 for w, row in witness)
    jobs = []
    for weight, row in witness:
        terms = terms_for(row)
        w = F(weight, total)
        for i, (l, c, p, g, h) in enumerate(terms):
            for j, (r, e, z, _, k) in enumerate(terms[: i + 1]):
                order = 420 if len(terms) == 1 and max(g) <= 6 else n
                jobs.append(
                    (w * h * k * (1 if i == j else 2), l, r, c, e, p, z, g, order)
                )
    center = [F(0)] * max(job[-1] for job in jobs)
    error = F(0)
    with ProcessPoolExecutor(max_workers=4) as executor:
        for w, values, loss in executor.map(check_component, jobs):
            for j, a in enumerate(values):
                center[j] += w * a
            error += abs(w) * loss
    gain = (center[0] - sum(map(abs, center[1:]))) / SCALE - error
    print(
        "Upper certificate",
        float(1 / gain),
        "linear",
        float(center[0] / SCALE),
        "nonlinear prefix",
        float(sum(map(abs, center[1:])) / SCALE),
        "arithmetic and tail",
        float(error),
        flush=True,
    )
    return gain


def moment_rho():
    # Cubic polynomial majorants of sqrt(y^2), chosen by two rational parameters.
    for i in range(775):
        x = F(2 * i + 1, 200)
        m = 2 + x * x
        n = 6 + 9 * x * x + 50 * x**3
        u = (n - m) / (m - 1)
        v = u - m
        root = lambda a: F(isqrt(10**12 * a.numerator // a.denominator), 10**6)
        d = root(v)
        s = root(u + 2 * d)
        for x in (F(i, 100), F(i + 1, 100)):
            m = 2 + x * x
            n = 6 + 9 * x * x + 50 * x**3
            top = (
                n
                + (-2 * s * s + 3 * d) * m
                + (s**4 - s * s * d + 3 * d * d)
                + d * d * (s * s + d)
            )
            assert top <= F(489, 500) * 2 * s**3 * d


# Integer enclosure of the remaining moment and profile optimization.
LOWGRID = 10**11


def upper_grid(x):
    return ceildiv(x.numerator * LOWGRID, x.denominator)


def lower_grid(x):
    return x.numerator * LOWGRID // x.denominator


def joint_lower(data, target=F("1.40078")):
    moment_rho()
    e = F(37, 50)
    rho = F(489, 500)
    Q = LOWGRID
    ell = [F(0)] + [F(g["ell"]) for g in data]
    beta = [F(0)] + [F(g["beta"]) for g in data]
    # The normalized fourth-moment parameter is x. The physical residual is delta*r.
    # Upper round each polynomial coefficient since all its evaluated monomials are positive.
    profiles = []
    for g in data:
        d = F(g["delta"])
        pp = []
        for c in g["polys"]:
            a, b, c4, c6 = map(F, c)
            pp.append(tuple(map(upper_grid, (a, b * d * d - d, c4 * d**4, c6 * d**6))))
        profiles.append(pp)
    cuts = []
    for i in range(len(ell)):
        for j in range(1 if i + 1 == len(ell) else 12):
            v = F(j, 12)
            k = min(i + 1, len(ell) - 1)
            l = (1 - v) * ell[i] + v * ell[k]
            off = 2 * v * (1 - v) * (beta[i] - beta[k]) ** 2 / e
            cuts.append((i, k, j, lower_grid(l), lower_grid(l * l + off + 1 / target)))
    cap0 = upper_grid(e * rho**2)
    end = upper_grid(F(886227, 10**6))
    assert F(886227, 10**6) ** 2 > F(h_coeffs()[0][1], SCALE)  # nu^2=pi/4
    # R,X coordinates are gridded endpoints in units of 1/B. Monomials in J_p are bounded independently.
    B = 2**20

    def enclosure(a, b, p, q):
        # Fixed fourth moment endpoints suffice, since for fixed r each polynomial is ax^2+bx^3, b>=0.
        values = [cap0]
        for ps in profiles:
            ends = []
            for x in (p, q):
                # Need one and the same polynomial across both x endpoints: record each separately, then pair by index below.
                coeff4 = 2 * B * B + x * x
                coeff6 = 6000 * B**3 + 9000 * x * x * B + 49423 * x**3
                la = [1, a * a, a**4 * coeff4, a**6 * coeff6]
                hi = [1, b * b, b**4 * coeff4, b**6 * coeff6]
                den = [1, B**2, B**6, 1000 * B**9]
                ends.append(
                    [
                        sum(
                            ceildiv(c * (u if c >= 0 else l), k)
                            for c, l, u, k in zip(poly, la, hi, den)
                        )
                        for poly in ps
                    ]
                )
            values.append(
                min(max(v, w) + upper_grid(F(1, 10**7)) for v, w in zip(*ends))
            )
        return values

    def covers(values):
        intervals = []
        for i, k, j, l, bias in cuts:
            gap = bias - ceildiv((12 - j) * values[i] + j * values[k], 12) - 2
            if gap > 0:
                root = isqrt(gap * Q)
                intervals.append((l + 1 - root, l + root))
        hi = 0
        for l, h in sorted(intervals):
            if l > hi:
                return False
            hi = max(hi, h)
            if hi >= end:
                return True
        return False

    stack = [(0, ceildiv(489 * B, 500), 0, 31 * B // 4)]
    count = 0
    while stack:
        a, b, p, q = stack.pop()
        count += 1
        if covers(enclosure(a, b, p, q)):
            continue
        assert b - a > 1 or q - p > 1, (a, b, p, q)
        if (b - a) * 7 >= q - p and b - a > 1:
            mid = (a + b) // 2
            stack.extend([(a, mid, p, q), (mid, b, p, q)])
        else:
            mid = (p + q) // 2
            stack.extend([(a, b, p, mid), (a, b, mid, q)])
    print("Lower certificate", target, "rectangles visited", count, flush=True)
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
    e = F(37, 50)
    delta = F(g["delta"])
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
    for (node, cap, _), line in zip(g["nodes"], raw, strict=True):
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


def check_prices(data):
    import itertools, os, pathlib, subprocess, tempfile
    from concurrent.futures import ThreadPoolExecutor

    grid_cache = {}
    for g in data:
        key = g["step"], g["nt"]
        if key not in grid_cache:
            grid_cache[key] = polar_tables(g)
    # Keep compilation and all generated files local to the verifier folder.
    folder = pathlib.Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix=".round2-", dir=folder) as tmp:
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
            for g, (rows, t) in zip(data, ex.map(integrate, data), strict=True):
                price_schur(g, rows, t)
                physical_majorants(g)
    print(
        "Exact polar price and polynomial checks",
        sum(len(g["nodes"]) for g in data),
        "nodes",
        sum(len(g["polys"]) for g in data),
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


def barrier(polar, tail):
    # Conditional mean of phase(d+W) and its W coefficient, for d in [0,20].
    # The common scale in the two positive Bessel sums and exp cancels.
    G = 10**30
    S = 10**145
    J = 720
    pi0 = h_coeffs()[0]
    nul = isqrt(pi0[0] * G**2 // SCALE)
    nuh = isqrt(pi0[1] * G**2 // SCALE) + 1
    from math import factorial

    assert F(200) ** J / factorial(J) < F(1, 10**20) and 3**200 * J**2 * 10**40 < S

    @lru_cache(maxsize=None)
    def conditional(n):
        d = F(n, 256)
        t = d * d / 4
        x = t * 2

        def series(y, mode):
            v = S
            total = v
            for k in range(1, J):
                den = k if mode < 0 else k * (k + mode)
                v = v * y.numerator // (y.denominator * den)
                total += v
            return F(total, S)

        # I0 and I1 start with 1 and t respectively. All discarded and rounded
        # terms change each unnormalized sum by less than 10^-15.
        ex = series(x, -1)
        b0 = series(t * t, 0)
        b1 = t * series(t * t, 1)
        err = F(1, 10**15)
        lo = lambda y: (y.numerator * G) // y.denominator
        hi = lambda y: ceildiv(y.numerator * G, y.denominator)
        return (
            (
                lo(F(nul, G) * d * (b0 + b1) / (ex + err)),
                hi(F(nuh, G) * d * (b0 + b1 + 2 * err) / ex),
            ),
            (lo(F(nul, G) * b0 / (ex + err)), hi(F(nuh, G) * (b0 + err) / ex)),
        )

    def get(beta, gamma):
        a = [0, 0]
        h = [0, 0]
        w = [0, 0]
        for j, row in enumerate(polar):
            r = F(2 * j + 1, 200)
            d = r * (1 + beta * (r * r - 2)) / gamma
            n = max(0, min(5120, round(d * 256)))
            aa, ww = conditional(n)

            def accum(v, iv, lo, hi):
                terms = [x * y for x in iv for y in (lo, hi)]
                v[0] += min(terms)
                v[1] += max(terms)

            accum(a, aa, row[1] - 2, row[1] + 2)
            accum(h, aa, row[3] - 2 * row[1] - 6, row[3] - 2 * row[1] + 6)
            accum(w, ww, row[0] - 2, row[0] + 2)
        # Set the tail phase to phase(z). The omitted radial moments are < 10^-22.
        assert max(tail[:4]) < F(1, 10**22)

        def bounds(z):
            return F(z[0], G * POLAR) - F(1, 10**20), F(z[1], G * POLAR) + F(1, 10**20)

        def square(z):
            lo, hi = bounds(z)
            return (
                0 if lo <= 0 <= hi else min(lo * lo, hi * hi),
                max(lo * lo, hi * hi),
            )

        A = square(a)
        H = square(h)
        W = square(w)
        return A, (H[0] / 2 - W[1], H[1] / 2 - W[0])

    fixed = get(F("0.17346"), F(".1762"))
    s0 = fixed[0][0] - F(37, 50) * fixed[1][1]
    left = get(F(".16917"), F(".230"))
    right = get(F(".16917"), F(".248"))
    # Use proved upper slopes for epsilon>=0. Their two score lines intersect
    # at positive epsilon. The max of the two lines is everywhere >= this value.
    al, bl = left[0][0], left[1][1]
    ar, br = right[0][0], right[1][1]
    assert bl > 0 > br and al > ar
    value = (ar * bl - al * br) / (bl - br)
    print(
        "Two-term obstruction, fixed epsilon and optimized epsilon:",
        float(1 / s0),
        float(1 / value),
        flush=True,
    )
    assert 1 / s0 < F("1.401630") and 1 / value < F("1.402279")
    return s0, value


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


def row_prefix(row, n):
    global COUNT
    COUNT = n
    hs = h_coeffs()
    terms = terms_for(row)
    out = [0] * n
    err = 0
    for i, (l, c, p, g, h) in enumerate(terms):
        for j, (r, d, z, _, k) in enumerate(terms[: i + 1]):
            v = coefficients(
                damped_polys(l, reflected(r), c, reflected(d), p, z, g), hs
            )
            w = h * k * (1 if i == j else 2)
            for k0, cv in enumerate(v.a):
                out[k0] += w * cv
            err += abs(w) * v.e
    return [(F(a - err, SCALE), F(a + err, SCALE)) for a in out]


def determinant_crosscheck(witness):
    def determinant(m):
        a = [row.copy() for row in m]
        v = F(1)
        for i in range(len(a)):
            h = a[i][i]
            assert h > 0
            v *= h
            for j in range(i + 1, len(a)):
                c = a[j][i] / h
                for k in range(i + 1, len(a)):
                    a[j][k] -= c * a[i][k]
        return v

    cases = 0
    for _, row in witness:
        terms = terms_for(row)
        for (l, c, p, g, _), (r, e, z, _, _) in [
            (terms[0], terms[-1]),
            (terms[-1], terms[-1]),
        ]:
            r = reflected(r)
            e = reflected(e)
            polys = damped_polys(l, r, c, e, p, z, g)
            for t in (F(-2, 5), F(3, 4)):
                sigma = [[F(i == j) for j in range(6)] for i in range(6)]
                for i, k in enumerate(g):
                    sigma[i][i + 3] = sigma[i + 3][i] = t ** (2 * k + 1)
                precision = matinv(sigma)
                for i in range(3):
                    for j in range(3):
                        precision[i][j] += p * c[i] * c[j]
                        precision[i + 3][j + 3] += z * e[i] * e[j]
                cov = matinv(precision)
                D, P, N, H = [
                    sum(v * t ** (2 * i) for i, v in enumerate(q)) for q in polys
                ]
                form = lambda v, w, h, k: sum(
                    a * b * cov[i + h][j + k]
                    for i, a in enumerate(v)
                    for j, b in enumerate(w)
                )
                assert D == determinant(sigma) * determinant(precision)
                assert (
                    t * N == D * form(l, r, 0, 3)
                    and P == D * D * form(l, l, 0, 0) * form(r, r, 3, 3)
                    and H == (t * N) ** 2
                )
                cases += 1
    print("Independent rational 6 by 6 covariance checks", cases, flush=True)


def finite_barriers(witnesses):
    # Interval Gaussian elimination on the exact barycentric system.
    # Round outward on a fine grid so rational endpoint sizes stay modest.
    grid = 10**36

    def enclosure(l, h):
        return F(l.numerator * grid // l.denominator, grid), F(
            ceildiv(h.numerator * grid, h.denominator), grid
        )

    def minus(a, b):
        return enclosure(a[0] - b[1], a[1] - b[0])

    def times(a, b):
        v = [x * y for x in a for y in b]
        return enclosure(min(v), max(v))

    def divide(a, b):
        assert b[0] * b[1] > 0
        return times(a, (1 / b[1], 1 / b[0]))

    zero = (F(0), F(0))
    one = (F(1), F(1))
    out = {}
    for key, rows in witnesses.items():
        n = int(key)
        assert len(rows) == n
        cols = []
        for sign, row in rows:
            assert sign in (1, -1)
            q = row_prefix(row, n)
            cols.append(q if sign == 1 else [(-h, -l) for l, h in q])
        M = [[one for j in range(n)] + [one]] + [
            [cols[j][i] for j in range(n)] + [zero] for i in range(1, n)
        ]
        for i in range(n):
            k = max(range(i, n), key=lambda j: min(abs(v) for v in M[j][i]))
            M[i], M[k] = M[k], M[i]
            pivot = M[i][i]
            M[i] = [divide(x, pivot) for x in M[i]]
            for j in range(n):
                if j == i:
                    continue
                f = M[j][i]
                M[j] = [minus(x, times(f, y)) for x, y in zip(M[j], M[i])]
        weights = [row[-1] for row in M]
        assert min(x[0] for x in weights) > 0
        gain = sum(times(w, c[0])[0] for w, c in zip(weights, cols))
        out[n] = 1 / gain
        print(
            "Uniform reciprocal-game ceiling for",
            n,
            "terms:",
            float(1 / gain),
            flush=True,
        )
    assert out[3] < F("1.403839") and out[4] < F("1.404195") and out[8] < F("1.404565")
    return out


def stress(witness):
    import cmath

    rng = random.Random(14222026)

    def normal():
        return complex(rng.gauss(0, 1), rng.gauss(0, 1)) / math.sqrt(2)

    def phase(v):
        return v / abs(v) if v else 1

    table = []
    for weight, row in witness:
        angles, gate, d, grades = row
        V = [tuple(map(float, coords(*a))) for a in angles]
        C = tuple(map(float, coords(*gate)))
        prefix = row_prefix(row, 23)
        table.append(
            (V, C, float(F(d)), grades, [float((l + h) / 2) for l, h in prefix])
        )

    def feature(a, c, d, x):
        n = len(a) - 1
        v = math.exp(-d * abs(sum(k * z for k, z in zip(c, x))) ** 2)
        return sum(
            math.comb(n, j)
            * (v**j)
            * (1 - v) ** (n - j)
            * phase(sum(t * z for t, z in zip(order, x)))
            for j, order in enumerate(a)
        )

    worst = 0.0
    samples = 6500
    for rho, theta in [(0.2, 0), (0.68, 0.87), (0.85, 2.1)]:
        rot = cmath.exp(1j * theta)
        bank = [
            ([normal() for _ in range(3)], [normal() for _ in range(3)])
            for _ in range(samples)
        ]
        for a, c, d, g, coef in table:
            vals = [rho ** (2 * k + 1) for k in g]
            sd = [math.sqrt(1 - v * v) for v in vals]
            s = 0j
            sq = 0.0
            for y, u in bank:
                x = [rot * (v * yi + t * ui) for v, t, yi, ui in zip(vals, sd, y, u)]
                v = feature(a, c, d, x) * feature(a, c, d, reflected(y)).conjugate()
                s += v
                sq += abs(v) ** 2
            pred = rot * sum(v * rho ** (2 * j + 1) for j, v in enumerate(coef))
            err = abs(s / samples - pred)
            se = math.sqrt(max(0, sq / samples - abs(s / samples) ** 2) / samples)
            assert err < 6 * se + rho**47 + 1e-8
            worst = max(worst, err)
    print(
        "Independent upper Gaussian simulation, maximum absolute discrepancy",
        round(worst, 6),
        flush=True,
    )

    # Alternating phase maximization from free complex coefficients on independent
    # training and held-out samples. Features span the entire first two graded blocks.
    def basis(n):
        out = []
        for _ in range(n):
            v = normal()
            out.append((v, v * (abs(v) ** 2 - 2) / math.sqrt(2), normal()))
        return out

    def project(samples, rule):
        sums = [0j] * 3
        for row in samples:
            y = phase(sum(c * v for c, v in zip(rule, row)))
            for i, v in enumerate(row):
                sums[i] += y * v.conjugate()
        return [v / len(samples) for v in sums]

    q = [1, -0.74, -0.74]
    tr = basis(2600)
    test1 = basis(26000)
    test2 = basis(26000)
    best = -1
    for initial in [(1, 0.25, 0.18), (1, 0.2j, 0.09j), (1, -0.2j, 0.01), (0.2, 1, -1j)]:
        r = initial
        for _ in range(13):
            l = [a * b for a, b in zip(q, project(tr, r))]
            r = [a * b for a, b in zip(q, project(tr, l))]
        v = project(test1, l)
        u = project(test2, r)
        best = max(best, sum(t * (a * b.conjugate()).real for t, a, b in zip(q, v, u)))
    print(
        "Independent held-out, two-term phase-ascent score", round(best, 7), flush=True
    )
    assert 0.68 < best < 0.74


UPPER_ROWS = [
    [
        42018533710928,
        [
            [
                ["38175145113/250000000000", "0"],
                ["154026424861/1000000000000", "0"],
                ["155738842421/1000000000000", "0"],
                ["39122509621/250000000000", "0"],
                ["156792547157/1000000000000", "0"],
            ],
            ["-616333/20000000", "0"],
            "156401/156250",
            [0, 1, 0],
        ],
    ],
    [
        281256024790,
        [
            [
                ["17999683/125000000", "8081267/62500000"],
                ["157261457/1000000000", "136443259/1000000000"],
            ],
            ["133543091/1000000000", "-16283779/250000000"],
            "25759329/10000000",
            [0, 3, 1],
        ],
    ],
    [
        29923582680,
        [
            [
                ["28288473/62500000", "0"],
                ["91077349/200000000", "0"],
                ["457534119/1000000000", "0"],
            ],
            ["99499937/1000000000", "0"],
            "399393/1000000",
            [0, 1, 0],
        ],
    ],
    [57299686789, [[["40021347/1000000000", "0"]], ["0", "0"], "0", [0, 1, 0]]],
    [51609185, [[["470780527/1000000000", "0"]], ["0", "0"], "0", [0, 3, 0]]],
    [
        26581503783,
        [[["16056953/100000000", "50677509/250000000"]], ["0", "0"], "0", [0, 1, 3]],
    ],
    [
        19528406953,
        [
            [["796116429/1000000000", "125655137/1000000000"]],
            ["0", "0"],
            "0",
            [0, 1, 3],
        ],
    ],
    [
        13697181091,
        [[["796116429/1000000000", "50677509/250000000"]], ["0", "0"], "0", [0, 1, 3]],
    ],
    [
        57400224600428,
        [
            [
                ["152560139491/1000000000000", "0"],
                ["38564852527/250000000000", "0"],
                ["155995242819/1000000000000", "0"],
                ["6257127323/40000000000", "0"],
                ["78506688079/500000000000", "0"],
            ],
            ["-20823478459/500000000000", "0"],
            "9997166129/10000000000",
            [0, 1, 0],
        ],
    ],
    [
        31684572,
        [[["680940069/1000000000", "675191/800000"]], ["0", "0"], "0", [0, 5, 3]],
    ],
    [
        38495289058,
        [[["186477/1562500", "39112383/250000000"]], ["0", "0"], "0", [0, 3, 3]],
    ],
    [
        3594115231,
        [[["124825419/1000000000", "339719081/500000000"]], ["0", "0"], "0", [0, 3, 1]],
    ],
    [
        68365582011,
        [[["158348801/500000000", "85312059/250000000"]], ["0", "0"], "0", [0, 1, 1]],
    ],
    [
        1602077996,
        [[["428334853/500000000", "5716429/40000000"]], ["0", "0"], "0", [0, 1, 3]],
    ],
    [
        147318319,
        [[["220816513/250000000", "208338541/250000000"]], ["0", "0"], "0", [0, 1, 3]],
    ],
    [
        15207322239,
        [[["113221033/500000000", "61490541/200000000"]], ["0", "0"], "0", [0, 1, 3]],
    ],
    [
        2312795181,
        [[["138040381/500000000", "18922113/200000000"]], ["0", "0"], "0", [0, 1, 9]],
    ],
    [
        2054401302,
        [[["42531981/125000000", "71076461/500000000"]], ["0", "0"], "0", [0, 1, 9]],
    ],
    [
        21004055263,
        [[["421394599/1000000000", "85998457/200000000"]], ["0", "0"], "0", [0, 1, 1]],
    ],
    [
        89052204,
        [[["486942697/500000000", "158027201/1000000000"]], ["0", "0"], "0", [0, 3, 1]],
    ],
]

GAME_ROWS = {
    3: [
        [1, [[["0", "0"]], ["0", "0"], "0", [0, 1, 0]]],
        [
            1,
            [
                [
                    ["148100599/1000000000", "0"],
                    ["160492917/1000000000", "0"],
                    ["8341899/50000000", "0"],
                    ["170986157/1000000000", "0"],
                ],
                ["77896253/500000000", "0"],
                "2434427/2500000",
                [0, 1, 0],
            ],
        ],
        [
            1,
            [
                [
                    ["18485487/125000000", "0"],
                    ["5009413/31250000", "0"],
                    ["10414927/62500000", "0"],
                    ["21345983/125000000", "0"],
                ],
                ["77890157/500000000", "0"],
                "4870533/5000000",
                [0, 1, 0],
            ],
        ],
    ],
    4: [
        [
            1,
            [
                [["99920399/100000000", "0"], ["99920399/100000000", "0"]],
                ["28758021/200000000", "0"],
                "510041/625000",
                [0, 1, 0],
            ],
        ],
        [
            1,
            [
                [
                    ["14348753/100000000", "0"],
                    ["74580707/500000000", "0"],
                    ["30686183/200000000", "0"],
                    ["31405219/200000000", "0"],
                ],
                ["4980611/500000000", "0"],
                "2075241/2000000",
                [0, 1, 0],
            ],
        ],
        [
            1,
            [
                [
                    ["72460571/500000000", "0"],
                    ["150657019/1000000000", "0"],
                    ["77420291/500000000", "0"],
                    ["31672791/200000000", "0"],
                ],
                ["7845311/500000000", "0"],
                "5165251/5000000",
                [0, 1, 0],
            ],
        ],
        [
            1,
            [
                [
                    ["73771069/500000000", "0"],
                    ["153835559/1000000000", "0"],
                    ["157490279/1000000000", "0"],
                    ["160454779/1000000000", "0"],
                ],
                ["1805827/250000000", "0"],
                "4481473/2500000",
                [0, 1, 0],
            ],
        ],
    ],
    8: [
        [
            1,
            [
                [
                    ["38175145113/250000000000", "0"],
                    ["154026424861/1000000000000", "0"],
                    ["155738842421/1000000000000", "0"],
                    ["39122509621/250000000000", "0"],
                    ["156792547157/1000000000000", "0"],
                ],
                ["-616333/20000000", "0"],
                "156401/156250",
                [0, 1, 0],
            ],
        ],
        [
            1,
            [
                [
                    ["146030117/250000000", "0"],
                    ["11989771/20000000", "0"],
                    ["303331389/500000000", "0"],
                ],
                ["570477109/1000000000", "0"],
                "3001069/2500000",
                [0, 3, 0],
            ],
        ],
        [
            1,
            [
                [
                    ["30606559/200000000", "0"],
                    ["157096869/1000000000", "0"],
                    ["159372851/1000000000", "0"],
                    ["15931883/100000000", "0"],
                ],
                ["-77751003/1000000000", "0"],
                "2036537/2000000",
                [0, 1, 0],
            ],
        ],
        [
            1,
            [
                [
                    ["712221559/1000000000", "0"],
                    ["712054093/1000000000", "0"],
                    ["142326591/200000000", "0"],
                ],
                ["4704639/500000000", "0"],
                "3295373/10000000",
                [0, 1, 0],
            ],
        ],
        [
            1,
            [
                [
                    ["150077493/1000000000", "0"],
                    ["153165271/1000000000", "0"],
                    ["77794241/500000000", "0"],
                    ["155871227/1000000000", "0"],
                ],
                ["-3052747/100000000", "0"],
                "1250607/1250000",
                [0, 1, 0],
            ],
        ],
        [
            1,
            [
                [
                    ["354808103/500000000", "0"],
                    ["17733659/25000000", "0"],
                    ["708837107/1000000000", "0"],
                ],
                ["2349931/250000000", "0"],
                "3309939/10000000",
                [0, 1, 0],
            ],
        ],
        [
            1,
            [
                [
                    ["151520297/1000000000", "0"],
                    ["301679/1953125", "0"],
                    ["31314337/200000000", "0"],
                    ["78741777/500000000", "0"],
                ],
                ["-43104593/500000000", "0"],
                "32299/31250",
                [0, 1, 0],
            ],
        ],
        [-1, [[["989261537/1000000000", "0"]], ["0", "0"], "0", [0, 2, 0]]],
    ],
}

# Compressed JSON contains only the ten rational profile witnesses and integer price polynomials.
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


def main():
    import argparse, base64, json, zlib

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--exact-only",
        action="store_true",
        help="skip the two numerical falsification checks",
    )
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O. Exact comparisons use assertions.")
    started = time.perf_counter()
    data = json.loads(zlib.decompress(base64.b85decode(PRICE_DATA)))
    cubic_check()
    check_prices(data)
    lower = joint_lower(data)
    grid, _, _, rad_tail = polar_tables({"step": ".01", "nt": 256})
    barrier(grid, rad_tail)
    finite_barriers(GAME_ROWS)
    determinant_crosscheck(UPPER_ROWS)
    gain = upper_certificate(UPPER_ROWS)
    upper = 1 / gain
    assert upper < F("1.404592370") and lower > F(4000, 2857)
    # Haagerup's integral in a positive binomial series about 2.
    from math import comb

    a, b = atan_bound(5)
    c, d = atan_bound(239)
    P = (F(16 * a - 4 * d, SCALE), F(16 * b - 4 * c, SCALE))
    R = isqrt(2 * SCALE * SCALE)
    w = lambda j: F(comb(2 * j, j), 4**j)
    part = sum(w(j) * w(j + 1) / 2**j for j in range(70))
    lo = P[0] * part * SCALE / (2 * (R + 1))
    hi = P[1] * (part + F(2, 2**70)) * SCALE / (2 * R)
    assert (
        lower < F("1.40457593466374") < 1 / hi <= 1 / lo < F("1.40457593466375") < upper
    )
    if not args.exact_only:
        stress(UPPER_ROWS)
    print("PASS  1.40078 < K_G^C < 1.404592370")
    print("Elapsed seconds", round(time.perf_counter() - started, 3))


if __name__ == "__main__":
    main()
