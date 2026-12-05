"""Exact integer enclosures for quadratic twists in complex Gaussian phase rounding."""

from fractions import Fraction as F
from itertools import zip_longest
from math import isqrt, lcm, sqrt, cos, sin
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


def kernel_polynomials(row):
    # x=t, y=t*q(t^2). Numerators of cross covariances have t taken out.
    q = [F(x) for x in row["q"]]
    assert sum(map(abs, q)) <= 1
    a0, a1 = circle(F(row["a"]))
    b0, b1 = circle(F(row["b"]))
    k, l = F(row["k"]), F(row["l"])
    xx = [0, 1]
    yy = shift(product(q, q))
    xy = shift(q)
    dx = sub([1], xx)
    dy = sub([1], yy)
    det = add(
        add([1 + k * k + l * l], scale(xy, 2 * k * l)),
        scale(product(dx, dy), (k * l) ** 2),
    )
    va = add([1], scale(add(scale(dx, a0 * a0), scale(dy, a1 * a1)), l * l))
    vb = add([1], scale(add(scale(dx, b0 * b0), scale(dy, b1 * b1)), k * k))
    sym = add(
        scale(sub([1], scale(product(q, dx), k * l)), a0 * b0),
        scale(sub(q, scale(dy, k * l)), a1 * b1),
    )
    skew = add(
        scale(add(scale(q, k), [l]), a0 * b1), scale(add([k], scale(q, l)), -a1 * b0)
    )
    num = add(sym, skew)
    rev = sub(sym, skew)
    return det, product(va, vb), num, shift(product(num, rev))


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


def coefficients(row, h):
    d, p, num, arg = kernel_polynomials(row)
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


def min_real(poly, r):
    # Re sum p_j R^(2j) exp(ij*theta) is a real Chebyshev polynomial
    # on [-1,1]. Bound its derivative by sum j^2 |p_j| R^(2j).
    p = [F(c) * r ** (2 * j) for j, c in enumerate(poly)]
    lip = sum(j * j * abs(a) for j, a in enumerate(p))
    m = 256
    co = [x.numerator * SCALE // x.denominator for x in p]
    least = None
    for u in range(-m, m + 1):
        t0, t1 = 1, u
        den = m
        v = co[0]
        if len(p) > 1:
            v += co[1] * u // m
        for j in range(2, len(p)):
            t0, t1 = t1, 2 * u * t1 - m * m * t0
            den *= m
            v += co[j] * t1 // den
        least = v if least is None else min(least, v)
    return F(least - 2 * len(p), SCALE) - lip / (2 * m)


def analytic_tail(row):
    d, p, num, H = kernel_polynomials(row)
    for den in [9, 13, 16, 20, 25, 32, 40, 60, 90]:
        r = 1 + F(1, den)
        dm = d[0] - sum(abs(v) * r ** (2 * j) for j, v in enumerate(d) if j)
        if dm <= F(1, 4):
            continue
        bm = min(min_real(p, r), min_real(sub(p, H), r))
        if bm <= F(1, 100):
            continue
        nm = sum(abs(v) * r ** (2 * j + 1) for j, v in enumerate(num))
        # pi/4 < 1 and sqrt(bm)>1/10.
        bound = 10 * nm / dm * r ** (-2 * COUNT - 1) / (1 - r**-2)
        return ceildiv(bound.numerator * SCALE, bound.denominator)
    return SCALE


# All numbers in the witness are integers or rational strings.
WITNESS = [
    {
        "w": 337956812202,
        "a": "59879096221/100000000000",
        "b": "-59879096221/100000000000",
        "k": "-95235783/50000000000",
        "l": "-95235783/50000000000",
        "q": ["0", "1"],
    },
    {
        "w": 427717998129,
        "a": "38923851483/50000000000",
        "b": "-38923851483/50000000000",
        "k": "-686053/4000000000",
        "l": "-686053/4000000000",
        "q": ["0", "227192987461/250000000000", "0", "18245610031/200000000000"],
    },
    {
        "w": 154953055134,
        "a": "-45297/100000000000",
        "b": "45297/100000000000",
        "k": "21113/50000000000",
        "l": "21113/50000000000",
        "q": [
            "10202278129/1000000000000",
            "1049571797/20000000000",
            "7012323431/1000000000000",
            "616063287129/1000000000000",
            "2327382879/50000000000",
            "184011636183/1000000000000",
            "60279/1000000000000",
            "60279/1000000000000",
            "83684107137/1000000000000",
        ],
    },
    {
        "w": 630931235074037,
        "a": "393194783/2500000000",
        "b": "-393194783/2500000000",
        "k": "-7/2500",
        "l": "-7/2500",
        "q": ["0", "1"],
        "frequency": "13/10",
        "eps": "1/200",
    },
    {
        "w": 99603039521735,
        "a": "393194783/2500000000",
        "b": "-393194783/2500000000",
        "k": "-7/2500",
        "l": "-7/2500",
        "q": ["0", "1"],
        "frequency": "12/5",
        "eps": "-1/200",
    },
    {
        "w": 67467942302,
        "a": "6882626803/10000000000",
        "b": "-6882626803/10000000000",
        "k": "-5085401/500000000",
        "l": "-5085401/500000000",
        "q": ["0", "1"],
        "frequency": "2/5",
        "eps": "7/200",
    },
    {
        "w": 18337497009,
        "a": "920249741/1000000000",
        "b": "-920249741/1000000000",
        "k": "311479159/10000000000",
        "l": "311479159/10000000000",
        "q": ["0", "1"],
        "frequency": "2/5",
        "eps": "-3/25",
    },
    {
        "w": 1141885304945,
        "a": "4662619381/10000000000",
        "b": "-4662619381/10000000000",
        "k": "78309271/10000000000",
        "l": "78309271/10000000000",
        "q": ["0", "1"],
        "frequency": "2/5",
        "eps": "-1/50",
    },
    {
        "w": 192217426446566,
        "a": "1536761457/10000000000",
        "b": "-1536761457/10000000000",
        "k": "-28328991/10000000000",
        "l": "-28328991/10000000000",
        "q": ["0", "1"],
        "frequency": "4/5",
        "eps": "1/200",
    },
    {
        "w": 53638087291916,
        "a": "1536761457/10000000000",
        "b": "-1536761457/10000000000",
        "k": "-28328991/10000000000",
        "l": "-28328991/10000000000",
        "q": ["0", "1"],
        "frequency": "13/10",
        "eps": "1/200",
    },
    {
        "w": 15620864181126,
        "a": "1568491199/10000000000",
        "b": "-1568491199/10000000000",
        "k": "-40021147/10000000000",
        "l": "-40021147/10000000000",
        "q": ["0", "1"],
        "frequency": "4/5",
        "eps": "1/200",
    },
    {
        "w": 5841028874900,
        "a": "307993093/2000000000",
        "b": "-307993093/2000000000",
        "k": "-34039563/1250000000",
        "l": "-34039563/1250000000",
        "q": ["0", "0", "0", "1"],
        "frequency": "2/5",
        "eps": "3/50",
    },
]


def check(data, N=185):
    global COUNT
    COUNT = N
    terms = defaultdict(F)
    assert all(type(row["w"]) is int and row["w"] > 0 for row in data)
    assert all(
        all(F(v) >= 0 for v in row["q"]) and sum(map(F, row["q"])) <= 1 for row in data
    )
    total = sum(x["w"] for x in data)
    for row in data:
        w = F(row["w"], total)
        if "eps" in row:
            e = F(row["eps"])
            f = F(row["frequency"])
            mod = [e * e / 8, -e / 2, 1 - e * e / 4, e / 2, e * e / 8]
            for i, u in enumerate(mod):
                for j, v in enumerate(mod):
                    aa, bb = sorted(
                        [F(row["k"]) + (i - 2) * f, F(row["l"]) + (j - 2) * f]
                    )
                    assert F(row["a"]) == -F(row["b"]) and row["k"] == row["l"]
                    terms[row["a"], row["b"], aa, bb, tuple(row["q"])] += (
                        w * u * v / (1 + e**4 / 4)
                    )
        else:
            terms[row["a"], row["b"], F(row["k"]), F(row["l"]), tuple(row["q"])] += w
    dirs = [0] * N
    err = F(0)
    bulk = F(0)
    cache = {}
    hcache = {}

    def setup(n):
        global COUNT
        COUNT = n
        if n not in hcache:
            hcache[n] = h_coeffs()
        return hcache[n]

    def selftail(a, k, q, n):
        key = (a, k, tuple(q), n)
        if key not in cache:
            side = dict(a=a, b=a, k=k, l=-k, q=q)
            val = coefficients(side, setup(n))
            value = SCALE - sum(val.a) + val.e
            assert value >= 0
            if value > SCALE // 9 and n >= 36:
                value = min(value, selftail(a, k, q, n // 2))
            cache[key] = min(SCALE, value)
        return cache[key]

    for key, w in sorted(terms.items(), key=lambda z: -abs(z[1])):
        a, b, k, l, q = key
        row = dict(a=a, b=b, k=k, l=l, q=q)
        if abs(w) < F(1, 10**8):
            bulk += abs(w) * SCALE
            continue
        freq = max(abs(k), abs(l))
        n = N if freq < F(1, 3) else (130 if min(abs(k), abs(l)) < F(1, 3) else 65)
        if abs(w) < F(1, 10**5) and freq > 1:
            n = min(n, 58)
        while True:
            val = coefficients(row, setup(n))
            if val.e <= SCALE // 10**8 or n <= 12:
                break
            n = n // 2
        if val.e > SCALE // 10**8:
            bulk += abs(w) * SCALE
            continue
        t = analytic_tail(row)
        if t >= SCALE // 10**11:
            qq = tuple(str(abs(F(z))) for z in q)
            t = min(t, math.isqrt(selftail(a, k, qq, n) * selftail(b, -l, qq, n)) + 1)
        err += abs(w) * (val.e + t)
        for j, s in enumerate(val.a):
            dirs[j] += w * s

    gain = (dirs[0] - sum(map(abs, dirs[1:])) - err - bulk) / SCALE
    print(
        "components",
        len(terms),
        "linear",
        float(dirs[0] / SCALE),
        "prefix",
        float(sum(map(abs, dirs[1:])) / SCALE),
        "tail+arith",
        float(err / SCALE),
        "discard",
        float(bulk / SCALE),
        "upper",
        float(1 / gain),
        flush=True,
    )
    assert gain > 0 and 1 / gain < F("1.404686634")
    return gain


def conjecture_check():
    # Expand (1+sin^2 theta)^(-1/2) about 2; all terms are positive.
    from math import comb

    low, high = atan_bound(5)
    lower239, upper239 = atan_bound(239)
    pi_lo, pi_hi = F(16 * low - 4 * upper239, SCALE), F(16 * high - 4 * lower239, SCALE)

    def wallis(j):
        return F(comb(2 * j, j), 4**j)

    M = 70
    partial = sum(wallis(j) * wallis(j + 1) / 2**j for j in range(M))
    root = isqrt(2 * SCALE * SCALE)
    lower = pi_lo * partial * SCALE / (2 * (root + 1))
    upper = pi_hi * (partial + F(2, 2**M)) * SCALE / (2 * root)
    assert F("1.40457593466374") < 1 / upper <= 1 / lower < F("1.40457593466375")
    return 1 / upper, 1 / lower


def elementary_checks():
    global COUNT
    COUNT = 12
    h = h_coeffs()
    row = dict(a="0", b="0", k="0", l="0", q=["0", "1"])
    result = coefficients(row, h)
    assert all(lo - result.e <= c <= hi + result.e for c, (lo, hi) in zip(result.a, h))
    # Recompute the signed packed convolution using ordinary integer sums.
    a = [(-1) ** i * (SCALE // (i + 1) + 7 * i) for i in range(37)]
    b = [(-1) ** (i // 2) * (SCALE // (i + 2) - 3 * i) for i in range(41)]
    assert convolution_center(a, b, 47) == [u // SCALE for u in product(a, b)[:47]]
    conjecture_check()


def prefix_signs():
    """Independent, unpruned short expansion for every rounding row."""
    global COUNT
    COUNT = 12
    h = h_coeffs()
    mix = [F(0)] * COUNT
    mix_error = F(0)
    cache = {}
    signs = []
    total = sum(row["w"] for row in WITNESS)
    for row in WITNESS:
        eps = F(row.get("eps", "0"))
        freq = F(row.get("frequency", "0"))
        m = [eps**2 / 8, -eps / 2, 1 - eps**2 / 4, eps / 2, eps**2 / 8]
        vals = [F(0)] * COUNT
        error = F(0)
        for i, wi in enumerate(m):
            for j, wj in enumerate(m):
                if not wi * wj:
                    continue
                k = F(row["k"]) + (i - 2) * freq
                l = F(row["l"]) + (j - 2) * freq
                key = (row["a"], row["b"], k, l, tuple(row["q"]))
                if key not in cache:
                    cache[key] = coefficients(dict(row, k=k, l=l), h)
                val = cache[key]
                w = wi * wj / (1 + eps**4 / 4)
                for d, v in enumerate(val.a):
                    vals[d] += w * v
                error += abs(w) * val.e
        signs.append(
            "".join("+" if v > error else "-" if v < -error else "?" for v in vals)
        )
        for d, v in enumerate(vals):
            mix[d] += F(row["w"], total) * v
        mix_error += F(row["w"], total) * error
    combined = "".join(
        "+" if v > mix_error else "-" if v < -mix_error else "?" for v in mix
    )
    print("Exact prefix signs, rows then mixture", *signs, combined, sep="  ")
    assert all("?" not in x for x in signs) and "?" not in combined
    return combined


def scalar_prediction(row, r):
    # Independent floating implementation of the closed integral. This is
    # only a simulation check. The certificate above uses integer intervals.
    a0, a1 = map(float, circle(F(row["a"])))
    b0, b1 = map(float, circle(F(row["b"])))
    y = r * sum(float(F(v)) * r ** (2 * i) for i, v in enumerate(row["q"]))
    fr = float(F(row.get("frequency", "0")))
    e = float(F(row.get("eps", "0")))
    m = [e * e / 8, -e / 2, 1 - e * e / 4, e / 2, e * e / 8]
    res = 0.0
    for i, wi in enumerate(m):
        for j, wj in enumerate(m):
            if wi * wj == 0:
                continue
            k = float(F(row["k"])) + (i - 2) * fr
            l = float(F(row["l"])) + (j - 2) * fr
            det = (
                1
                + k * k
                + l * l
                + 2 * k * l * r * y
                + (k * l) ** 2 * (1 - r * r) * (1 - y * y)
            )
            va = 1 + l * l * (a0 * a0 * (1 - r * r) + a1 * a1 * (1 - y * y))
            vb = 1 + k * k * (b0 * b0 * (1 - r * r) + b1 * b1 * (1 - y * y))
            u = a0 * b0 * (r - k * l * y * (1 - r * r)) + a1 * b1 * (
                y - k * l * r * (1 - y * y)
            )
            v = a0 * b1 * (k * y + l * r) - a1 * b0 * (k * r + l * y)

            def integrand(theta):
                return cos(theta) ** 2 / sqrt(
                    va * vb - (u * u - v * v) * sin(theta) ** 2
                )

            step = math.pi / 128
            integral = step * sum(integrand((j + 0.5) * step) for j in range(64))
            res += wi * wj * (u + v) * integral / det
    return res / (1 + e**4 / 4)


def stress_rounding():
    rng = random.Random(1422026)

    def normal():
        return complex(rng.gauss(0, 1), rng.gauss(0, 1)) / sqrt(2)

    def cp(x):
        return complex(cos(x), sin(x))

    def feature(z1, z2, v, k, f, e):
        z = v[0] * z1 + v[1] * z2
        area = 2 * (z1.conjugate() * z2).imag
        t = e * sin(f * area)
        amp = complex(1 - 0.5 * t * t, t) / sqrt(1 + e**4 / 4)
        return (z / abs(z) if z else 1) * cp(k * area) * amp

    worst = 0.0
    for r, theta in [(0.2, 0), (0.72, 0.83), (0.86, 2.4)]:
        rot = cp(theta)
        samples = [(normal(), normal(), normal(), normal()) for _ in range(5200)]
        for row in WITNESS:
            a = tuple(map(float, circle(F(row["a"]))))
            b = tuple(map(float, circle(F(row["b"]))))
            k = float(F(row["k"]))
            l = float(F(row["l"]))
            f = float(F(row.get("frequency", "0")))
            e = float(F(row.get("eps", "0")))
            y = r * sum(float(F(v)) * r ** (2 * i) for i, v in enumerate(row["q"]))
            du, dv = sqrt(1 - r * r), sqrt(1 - y * y)
            total = 0j
            for y1, y2, p1, p2 in samples:
                x1, x2 = rot * (r * y1 + du * p1), rot * (y * y2 + dv * p2)
                total += (
                    feature(x1, x2, a, k, f, e)
                    * feature(y1, y2, b, -l, f, -e).conjugate()
                )
            worst = max(
                worst, abs(total / len(samples) - rot * scalar_prediction(row, r))
            )
    assert worst < 0.045, "Numerical Gaussian falsification check failed."
    print("Seeded Gaussian cross-check, maximum discrepancy", round(worst, 6))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O; exact comparisons use assertions.")
    started = time.perf_counter()
    elementary_checks()
    prefix_signs()
    gain = check(WITNESS)
    assert 1 / gain < F("1.404898554746")
    assert conjecture_check()[1] < 1 / gain
    print("Exact rational upper bound", 1 / gain)
    stress_rounding()
    print("PASS  K_G^C < 1.404686634")
    print("Elapsed seconds", round(time.perf_counter() - started, 3))
