"""R2 geometric stress tests. All reported area bounds use exact rationals."""

from fractions import Fraction as Q
from math import isqrt
from itertools import combinations

# Generate the test directions independently from integer triples.
HALVES = [
    (1, 20),
    (1, 10),
    (4, 29),
    (1, 6),
    (3, 16),
    (1, 5),
    (3, 14),
    (5, 22),
    (6, 25),
    (1, 4),
    (5, 19),
    (3, 11),
    (2, 7),
    (3, 10),
    (4, 13),
    (8, 25),
    (1, 3),
    (17, 50),
    (7, 20),
    (4, 11),
    (3, 8),
    (5, 13),
    (2, 5),
    (7, 17),
]
TRIPLES = [(b * b - a * a, 2 * a * b, a * a + b * b) for a, b in HALVES]
TRIPLES += [(s, c, h) for c, s, h in reversed(TRIPLES)]
ANGLES = [(Q(c, h), Q(s, h)) for c, s, h in TRIPLES]
from r2_cert import T


def check(test, msg):
    if not test:
        raise ValueError(msg)


def root(poly, a, b, bits=72):
    a, b = Q(a), Q(b)
    check(poly(a) < 0 < poly(b), "root bracket")
    for _ in range(bits):
        m = (a + b) / 2
        if poly(m) < 0:
            a = m
        else:
            b = m
    return a, b


def atan_pair(x):
    terms = [(-1) ** k * x ** (2 * k + 1) / (2 * k + 1) for k in range(22)]
    return sum(terms), sum(terms[:-1])


def decimal_floor(v, n=12):
    a = v * 10**n
    q = a.numerator // a.denominator
    return f"{q // 10**n}.{q % 10**n:0{n}d}"


# Narrow rational intervals for Romik's algebraic translations.
UNIT = 2**76


class I:
    def __init__(self, a, b=None):
        a, b = Q(a), Q(a if b is None else b)
        self.lo = Q((a * UNIT).__floor__(), UNIT)
        self.hi = Q((b * UNIT).__ceil__(), UNIT)
        check(self.lo <= self.hi, "reversed interval")

    def __add__(self, v):
        v = interval(v)
        return I(self.lo + v.lo, self.hi + v.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, v):
        return self + (-interval(v))

    def __rsub__(self, v):
        return interval(v) + (-self)

    def __mul__(self, v):
        v = interval(v)
        values = [a * b for a in (self.lo, self.hi) for b in (v.lo, v.hi)]
        return I(min(values), max(values))

    __rmul__ = __mul__

    def __truediv__(self, v):
        v = interval(v)
        check(v.lo > 0 or v.hi < 0, "division across zero")
        return self * I(1 / v.hi, 1 / v.lo)

    def __rtruediv__(self, v):
        return interval(v) / self

    def sqrt(self):
        check(self.lo >= 0, "negative radicand")
        a = isqrt((self.lo * UNIT**2).__floor__())
        b = isqrt((self.hi * UNIT**2).__ceil__()) + 1
        return I(Q(a, UNIT), Q(b, UNIT))


def interval(a):
    return a if isinstance(a, I) else I(a)


def romik_inputs():
    y = root(lambda x: 4 * x**3 + 3 * x - 1, 0, 1)
    x = root(lambda x: x * x * (x + 3) - 8, 1, 2)
    lower = x[0] + atan_pair(y[0])[0]
    upper = x[1] + atan_pair(y[1])[1]
    check(
        Q("1.64495521842543") < lower < upper < Q("1.64495521842545") < T, "Romik area"
    )
    tb = I(*y)
    cb = 1 / (1 + tb * tb).sqrt()
    sb = tb * cb
    a = 1 / (4 * sb)
    length = 8 * a / 3
    h = I(2).sqrt() - 1
    C = ((1 + cb) / 2).sqrt()
    S = ((1 - cb) / 2).sqrt()
    f = 4 * a * cb / (3 * (C - h * S))
    check(Q("1.20293890815") < f.lo < f.hi < Q("1.20293890817"), "phase constants")
    inner = []
    for c, s in ANGLES:
        if s / c < tb.lo:
            u, v = a * c - 1, a * s - Q(1, 2)
            offset = 1 - a
        elif c / s < tb.lo:
            u, v = a * c - Q(1, 2), a * s - 1
            offset = 1 - 5 * a / 3
        else:
            check(s / c > tb.hi and c / s > tb.hi, "unresolved phase")
            C = ((1 + I(c)) / 2).sqrt()
            S = ((1 - I(c)) / 2).sqrt()
            u, v = f * (C - h * S) - 1, f * (h * C + S) - 1
            offset = 1 - 4 * a / 3
        # Romik (SOL1, SOL6, SOL5), then shift left endpoint to zero and reflect y.
        X = offset + c * u - s * v + length - 1
        Y = 1 - (Q(1, 2) + s * u + c * v)
        p = s * X + c * Y - 1
        q = c * (length - X) + s * Y - 1
        check(0 < p.lo <= p.hi < c and 0 < q.lo <= q.hi < s, "Romik wall offset")
        inner.append((p, q))
    return lower, upper, length, inner


def lines(d, offsets, outward=None):
    """Four wall lines of each upward corridor, y=m*x+b; independent native units."""
    walls = []
    for (c, s), (p, q) in zip(ANGLES, offsets):
        if outward is None:
            op = ip = p
            oq = iq = q
        elif outward:
            op, ip = p.lo, p.hi
            oq, iq = q.lo, q.hi
        else:
            op, ip = p.hi, p.lo
            oq, iq = q.hi, q.lo
        # The right-hand intercept contains -c*d; take its directed bound.
        dlow, dhigh = (d.lo, d.hi) if isinstance(d, I) else (d, d)
        do = dhigh if outward is not False else dlow
        di = dlow if outward is not False else dhigh
        walls.append(
            (
                (-s / c, op / c),
                (c / s, (oq - c * do) / s),
                (-s / c, (ip + 1) / c),
                (c / s, (iq + 1 - c * di) / s),
            )
        )
    return walls


def combine_graph(left, right, upper):
    """Merge two piecewise affine graphs with exact intersections."""
    i = j = 0
    out = []
    while i < len(left) and j < len(right):
        a, b, m, v = left[i]
        c, d, n, w = right[j]
        l = max(a, c)
        r = min(b, d)
        if l < r:
            cuts = [l, r]
            if m != n:
                cross = (w - v) / (m - n)
                if l < cross < r:
                    cuts.insert(1, cross)
            for x, y in zip(cuts, cuts[1:]):
                mid = (x + y) / 2
                slope, intercept = (
                    (m, v) if ((m - n) * mid + v - w >= 0) == upper else (n, w)
                )
                if out and out[-1][2:] == (slope, intercept):
                    out[-1] = (out[-1][0], y, slope, intercept)
                else:
                    out.append((x, y, slope, intercept))
        if b <= d:
            i += 1
        if d <= b:
            j += 1
    return out


def deficit(walls, d):
    line = lambda m, b: [(Q(0), d, m, b)]
    envelope = line(Q(0), Q(0))
    for L, R, U, V in walls:
        u = line(-U[0], 1 - U[1])
        v = line(-V[0], 1 - V[1])
        for graph in (line(*L), line(*R), combine_graph(u, v, False)):
            envelope = combine_graph(envelope, graph, True)
    return envelope


def measure(walls, d):
    floor = deficit(walls, d)
    widths = combine_graph(
        [(l, r, -2 * m, 1 - 2 * b) for l, r, m, b in floor],
        [(Q(0), d, Q(0), Q(0))],
        True,
    )
    area = Q(0)
    started = finished = False
    for l, r, m, b in widths:
        value = (r - l) * (b + m * (l + r) / 2)
        if value > 0:
            check(not finished, "disconnected positive slabs")
            started = True
        elif started:
            finished = True
        area += value
    check(started, "empty test region")
    return area


def deficit_graph(d, offsets, upper):
    def directed(m, b):
        return (m.hi, b.hi) if upper else (m.lo, b.lo)

    simple = []
    for (c, s), (p, q) in zip(ANGLES, offsets):
        m = -s * d / c
        v = c * d / s
        l = directed(m, p / c)
        r = directed(v, (q - c * d) / s)
        u = directed(-m, 1 - (p + 1) / c)
        w = directed(-v, 1 - (q + 1 - c * d) / s)
        simple.append((l, r, (-u[0], 1 - u[1]), (-w[0], 1 - w[1])))
    return deficit(simple, Q(1))


def cell_means(d, offsets, n, upper):
    pieces = deficit_graph(d, offsets, upper)
    out = [Q(0)] * n
    for l, r, m, b in pieces:
        i = (l * n).__floor__()
        while l < r:
            y = min(r, Q(i + 1, n))
            out[i] += n * (y - l) * (b + m * (l + y) / 2)
            l = y
            i += 1
    return out


WIDTH = 23412294
LEFT = [
    559206,
    1060222,
    1397960,
    1628255,
    1780479,
    1865922,
    1957806,
    2036161,
    2107979,
    2160898,
    2225712,
    2269557,
    2324528,
    2378897,
    2405623,
    2444402,
    2481222,
    2497722,
    2519898,
    2545230,
    2562230,
    2573697,
    2586287,
    2591558,
    2592685,
    2592495,
    2585922,
    2578356,
    2565673,
    2545084,
    2526238,
    2511856,
    2478226,
    2441846,
    2416577,
    2363510,
    2308857,
    2264766,
    2198270,
    2143595,
    2068204,
    1984912,
    1885295,
    1791289,
    1619883,
    1352820,
    957933,
    491561,
]


def areas():
    rl, ru, d, off = romik_inputs()
    low = measure(lines(d, off, False), d.lo)
    high = measure(lines(d, off, True), d.hi)
    w = Q(WIDTH, 10**7)
    p = [Q(a, 10**7) for a in LEFT]
    witness = measure(lines(w, zip(p, reversed(p))), w)
    return rl, ru, d, off, low, high, witness


def angle_reduction():
    for c, s in ANGLES:
        check(c * c + s * s == 1 and min(c, s) > 0, "unit angle")
    # alpha is tan(theta/2), strictly increasing on the relevant circle arc.
    half = [s / (1 + c) for c, s in ANGLES]

    def sincos(t):
        return 2 * t / (1 + t * t), (1 - t * t) / (1 + t * t)

    def cross(path, t):
        return any(min(a, b) <= t <= max(a, b) for a, b in zip(path, path[1:]))

    tested = set()
    bins = [0, 2, 4, 7, 10, 13, 16, 17]
    for mi in range(len(bins)):
        m = len(half) - 1 - bins[mi]
        for ei in range(len(bins)):
            e = bins[ei]
            next_m = len(half) - 1 - bins[mi - 1] if mi else None
            prev_e = bins[ei - 1] if ei else None
            beta = (half[m] + (half[next_m] if mi else Q(1))) / 2
            beta2 = beta + Q(1, 1000)
            end = (half[e] + half[prev_e]) / 2 if e else -Q(1, 7)
            for b1, b2 in ((beta, beta2), (beta2, beta)):
                leg1 = [0, Q(1, 4), -Q(1, 10), b1]
                leg2 = [b2, b2 + Q(1, 30), b2 - Q(1, 25), end]
                for k, v in enumerate(half):
                    if k <= m:
                        check(cross(leg1, v), "first-turn crossing")
                    if e <= k <= m:
                        check(cross(leg2, v), "second-turn crossing")
                if mi:
                    s, c = sincos(min(b1, b2))
                    check(
                        ANGLES[next_m][0] / ANGLES[next_m][1]
                        <= c / s
                        <= ANGLES[m][0] / ANGLES[m][1]
                        and 1 / s <= 1 / ANGLES[m][1],
                        "partial middle strip",
                    )
                if e:
                    s, c = sincos(end)
                    check(
                        -ANGLES[e][1] / ANGLES[e][0]
                        <= -s / c
                        <= -ANGLES[prev_e][1] / ANGLES[prev_e][0]
                        and 1 / c <= 1 / ANGLES[e][0],
                        "nonzero exit strip",
                    )
                tested.add((m, e))
    check(len(tested) == 64, "orientation coverage")
    # A genuine overshoot past 90 degrees can occur between a partial first
    # middle pose and a negative exit. Only the smaller middle angle is common.
    b1, b2 = Q(4, 5), Q(5, 4)
    check(sincos(b1)[1] > 0 > sincos(b2)[1], "middle poses straddle a right angle")
    for k, t in enumerate(half):
        if t <= b1:
            check(cross([0, -Q(1, 8), b1], t), "partial first leg with overshoot")
        check(
            cross([b2, Q(4, 3), Q(2, 3), Q(7, 8), -Q(1, 3)], t),
            "nonmonotone second leg",
        )
    for k, t in enumerate(half):
        check(cross([0, t], t) and cross([1, t], t), "equality at a bin endpoint")
    # Width at both angle barriers in units sqrt(2), independently of the vertical offset.
    for y in (Q(-13), Q(-1, 4), Q(0), Q(1, 2), Q(5, 3), Q(27)):
        left = min(-y, y - 1)
        right = min(1 - y, y)
        check(right - left == 1, "over-rotation barrier slice")
        check((-left) - (-right) == 1, "half-turn and reflected barriers")
        for halfturn in (1, -1):
            for opposite in (False, True):
                sign = halfturn * (-1 if opposite else 1)
                # Reflecting a translated L2 into L1 absorbs its (1,1) offset.
                yy = sign * y
                lo, hi = min(-yy, yy - 1), min(1 - yy, yy)
                if sign < 0:
                    lo, hi = -hi, -lo
                for xx in (lo - Q(1, 64), lo, (lo + hi) / 2, hi, hi + Q(1, 64)):
                    U, W = halfturn * (xx + y), halfturn * (-xx + y)
                    if opposite:
                        U, W = 1 + U, 1 + W
                    inside = (
                        (U >= 0 and W <= 1 and (U <= 1 or W >= 0))
                        if opposite
                        else (U <= 1 and W >= 0 and (U >= 0 or W <= 1))
                    )
                    check(inside == (lo <= xx <= hi), "direct barrier arm membership")

    # A continuous lift reaching either exterior orientation crosses a barrier.
    root2 = I(2).sqrt()
    check(
        -Q(1, 2) < 1 - root2.hi < 1 - root2.lo < 0
        and 1 < 1 + root2.lo < 1 + root2.hi < 3,
        "barrier crossing",
    )
    for t in (Q(-1, 7), Q(0), Q(1, 5), Q(3, 8)):
        s, c = sincos(t)
        check(1 / c <= Q(2789, 1700) < T, "small first turn")
    for t in (Q(2, 5), Q(1, 2), Q(7, 8)):
        s, c = sincos(t)
        check(1 / s <= Q(2789, 1700) < T, "large exit turn")


def local_geometry():
    # Rectangles degenerating to a point or a segment, deliberate asymmetric offsets,
    # and direct membership in the original coordinates for each wall formula.
    for c, s in ANGLES:
        for shift in ((Q(7, 19), Q(-2, 3)), (Q(-5, 7), Q(13, 17))):
            a, b = shift
            for x in (Q(-1, 3), Q(0), Q(4, 9), Q(7, 6), Q(2)):
                for y in (Q(0), Q(1, 10000), Q(1, 3), Q(1)):
                    U = c * (x - a) - s * (y - b)
                    W = s * (x - a) + c * (y - b)
                    original = U <= 1 and W >= 0 and (U >= 0 or W <= 1)
                    upper = 1 + c * a - s * b
                    lower = s * a + c * b
                    p = lower
                    q = 2 * c - upper
                    lo = max((p - s * x) / c, (q - c * (2 - x)) / s)
                    hi = max((p + 1 - s * x) / c, (q + 1 - c * (2 - x)) / s)
                    check(original == (lo <= y <= hi), "asymmetric slice")
                    # (X,Y) -> (1-X,1-Y) maps the original corridor to the other.
                    X, Y = 1 - U, 1 - W
                    check(
                        original == (X >= 0 and Y <= 1 and (X <= 1 or Y >= 0)),
                        "opposite corridor",
                    )
    # Two opposite notches overlap on an open set. The shared cap is the square
    # [-3/2,3/2]^2 in (U,W); the origin is in both removed quadrants.
    # An entire small connected lobe around (1,1) remains in H and both halls.
    for U in (Q(-1, 4), Q(1, 4), Q(15, 16), Q(17, 16)):
        for W in (Q(-1, 4), Q(1, 4), Q(15, 16), Q(17, 16)):
            h = Q(1, 2) - Q(3, 5) * U + Q(4, 5) * W
            if abs(U) <= Q(1, 4) and abs(W) <= Q(1, 4):
                check(
                    0 < h < 1
                    and U < Q(1, 2)
                    and W > Q(-1, 2)
                    and U > Q(-1, 2)
                    and W < Q(1, 2),
                    "niche overlap",
                )
            if min(U, W) > Q(1, 2):
                check(
                    0 < h < 1 and U < Q(3, 2) and W < Q(3, 2),
                    "feasible lobe beside overlap",
                )
    # Points, horizontal segments, and thin rectangles have the correct area upper bound.
    for w, h in ((0, 0), (1, 0), (Q(4, 5), Q(1, 10000))):
        check(
            w * h < T
            and all(s * w + c * h <= 1 and c * w + s * h <= 1 for c, s in ANGLES),
            "thin case",
        )


def row_calibration(model, d, offsets, rl, ru, means_by_n, single=False):
    from r2_cert import GRID, SCALE

    n = model.n
    if n not in means_by_n:
        lower = cell_means(d, offsets, n, False)
        upper = cell_means(d, offsets, n, True)
        means_by_n[n] = [I(l, r) / d for l, r in zip(lower, upper)]
    means = means_by_n[n]
    x = [1 / d] + means + means
    for side in range(1 if single else 2):
        for k in model.ids:
            p, q = offsets[k]
            x.extend((p / d, q / d))
    brackets = []
    for h, v in model.apex:
        a = h + sum((x[k] * v0 for k, v0 in v.items()), I(0))
        brackets.append(((a.lo * GRID).__floor__() - 1, (a.hi * GRID).__ceil__() + 1))
    rows = model.matrix(brackets)
    # In Romik phase 1, (SOL1) simplifies to q=s/2. Its complementary
    # phase gives p=c/2. Both normalized offsets are rational multiples of z.
    # Combine their coefficients before enclosing z to preserve exact contacts.
    beta = root(lambda t: 4 * t**3 + 3 * t - 1, 0, 1)
    linked = {}
    for kk, (_, c, s) in enumerate(model.v):
        pos = 1 + 2 * n + 2 * kk
        if s / c < beta[0]:
            linked[pos + 1] = s / 2
        if c / s < beta[0]:
            linked[pos] = c / 2

    def residual(row, upper):
        coeff, rhs = row
        zz = sum(a * (1 if j == 0 else linked.get(j, 0)) for j, a in coeff)
        terms = [(j, a) for j, a in coeff if j and j not in linked]
        terms.append((0, zz))
        return (
            sum(
                a
                * (
                    (x[j].hi if a > 0 else x[j].lo)
                    if upper
                    else (x[j].lo if a > 0 else x[j].hi)
                )
                for j, a in terms
            )
            - rhs
        )

    # Some outer-wall rows have exact coefficients and exact equality on an entire cell.
    # Their validity follows directly from the independently integrated maximum of lines.
    supports = set()
    for k, (side, c, s) in enumerate(model.v):
        p = 1 + 2 * n + 2 * k
        for i in range(n):
            t = Q(2 * i + 1, 2 * n)
            j = 1 + side * n + i
            for coeff, rhs in [
                ({p: 1 / c, j: -1}, s * t / c),
                ({p + 1: 1 / s, j: -1}, c * (1 - t) / s),
            ]:
                if all((v * SCALE).denominator == 1 for v in [*coeff.values(), rhs]):
                    supports.add(
                        (
                            frozenset((i, int(v * SCALE)) for i, v in coeff.items()),
                            int(rhs * SCALE),
                        )
                    )
    count = 42 if single else 44
    for terms, rhs in rows[count:]:
        if residual((terms, rhs), True) > 0:
            check(
                (frozenset(terms), rhs) in supports,
                "structural row violates Romik calibration",
            )
    check(any(residual(row, False) > 1 for row in rows[:count]), "false area threshold")
    true = I(rl, ru)
    z = x[0]
    for t in (
        [Q(k, 200) for k in range(40, 123, 2)]
        if single
        else [Q(k, 100) for k in range(19, 63)]
    ):
        val = (2 * true * t - 1) * z + 2 * sum(means, I(0)) / n - true * t * t
        check(val.hi < 0, "true Romik area tangent")
    for v, (lo, hi) in zip(x, model.bounds):
        check(lo <= v.lo <= v.hi <= hi, "Romik variable range")
    return len(rows) - count


WITNESS = Q(
    32343564893974361739352672441304427540684979840253630105328959395012295990950038566958573119701703395934933389004467841136368738512047421,
    19632731681720194269582925541439769078277330314938175252291669682244764940445408622682389838673560062161687271466406744110000000000000000,
)


def averages(graph, cells):
    out = []
    for a, b in cells:
        val = Q(0)
        for l, r, m, v in graph:
            lo, hi = max(a, l), min(b, r)
            if lo < hi:
                val += (hi - lo) * (v + m * (lo + hi) / 2)
        out.append(val / (b - a))
    return out


def check_core(model, d, off, graphs):
    z = 1 / d
    M = model.M
    inds = [ANGLES.index(a) for a in model.angs]
    x = [z]
    alias = {}
    tb = root(lambda t: 4 * t**3 + 3 * t - 1, 0, 1)
    for i, k in enumerate(inds):
        c, s = ANGLES[k]
        P, R = off[k]
        x.extend((P * z / c, R * z / s))
        alias[2 + 2 * (M - 1 - i)] = 1 + 2 * i
        if c / s < tb[0]:
            alias[1 + 2 * i] = (0, Q(1, 2))
    t = model.tmin
    if not (x[1].hi < t / 4 and x[2 * M].hi < t / 4):
        raise ValueError("clipping prerequisite")

    def avg(cells):
        l, h = [averages(g, cells) for g in graphs]
        return [I(a, b) * z for a, b in zip(l, h)]

    x += avg(model.wcells)
    x.extend((x[1] * x[1] / (2 * t), x[2 * M] * x[2 * M] / (2 * t)))
    if hasattr(model, "extra_cells"):
        no = (model.midbase - model.extra_base) // 2
        out = [(Q(i, 4 * no), Q(i + 1, 4 * no)) for i in range(no)]
        # Ordinary outer rows are interleaved by variable block, not by cell.
        x += avg(out) + avg([(1 - b, 1 - a) for a, b in out]) + avg(model.extra_cells)

    def refidx(j):
        jj = alias.get(j, j)
        if isinstance(jj, int) and jj != j:
            jj = alias.get(jj, jj)
        return jj if isinstance(jj, tuple) else (jj, 1)

    def val(terms):
        coeff = {}
        for j, a in terms:
            if j < 0:
                coeff[j] = coeff.get(j, 0) + a
                continue
            k, s = refidx(j)
            coeff[k] = coeff.get(k, 0) + s * a
        # Avoid rounding every sum; dyadic x endpoints permit exact residuals.
        return (
            sum(
                a if k < 0 else a * (x[k].lo if a >= 0 else x[k].hi)
                for k, a in coeff.items()
            ),
            sum(
                a if k < 0 else a * (x[k].hi if a >= 0 else x[k].lo)
                for k, a in coeff.items()
            ),
        )

    if hasattr(model, "wvar"):
        el = I(*val(model.ell.items()))
        delta = I(*val(model.delta.items()))
        x.extend(
            (
                2 * z * el + model.K * z * z,
                1
                + x[1] * x[1] / (2 * t)
                + x[2 * M] * x[2 * M] / (2 * t)
                - delta * delta / (4 * t),
            )
        )
    box = []
    for f in model.forms:
        l, h = val(f.items())
        box.append(((l * 10**6).__floor__() - 1, (h * 10**6).__ceil__() + 1))
    rows = model.matrix(box)
    bad = []
    for i, (ts, b) in enumerate(rows):
        l, h = val(ts)
        if h > b:
            bad.append((i, float((h - b) / 10**11), float((l - b) / 10**11)))
    check(len(x) == len(model.bounds), "complete calibrated variable vector")
    for xx, (lo, hi) in zip(x, model.bounds):
        check(lo <= xx.lo <= xx.hi <= hi, "ordered core calibrated box")
    return len(rows), bad


def partial_strip_controls(n):
    """Check each conditional strip-row block on bodies satisfying that strip."""
    from r2_cert import Model, CUTS

    halves = [Q(a, b) for a, b in HALVES]
    total = 0
    cases = [(m, e) for m in range(8) for e in range(8) if m or e]
    for m, e in cases:
        model = Model(m, e, n, [])
        interval = []
        for index, sg in ((m, 1), (e, -1)):
            if not index:
                continue
            l, r = halves[CUTS[index - 1]], halves[CUTS[index]]
            interval.append((sg, l, r))
        start = 1 + 2 * n
        striprows = model.rows[-2 * n * len(interval) :]
        for j, (sg, a, b) in enumerate(interval):
            rows = striprows[2 * n * j : 2 * n * (j + 1)]
            for t in (a, (a + b) / 2, b):
                k = sg * 2 * t / (1 - t * t)
                z = Q(1, 2)
                width = z * (1 + t * t) / (1 - t * t)
                slope = max(-z / 2, min(z / 2, k))
                h = min(z - abs(slope), width - abs(k - slope)) / 4
                check(h > 0, "synthetic strip body has interior")
                intercept = (z - h - slope) / 2
                lower = intercept + min(0, slope - k)
                check(
                    all(
                        lower <= intercept + (slope - k) * x + y <= lower + width
                        for x in (0, 1)
                        for y in (0, h)
                    ),
                    "direct strip containment",
                )
                means = [intercept + slope * Q(2 * i + 1, 2 * n) for i in range(n)]
                vals = {0: z, start + 2 * j: lower, start + 2 * j + 1: k}
                vals.update({1 + i: v for i, v in enumerate(means)})
                vals.update({1 + n + i: z - v - h for i, v in enumerate(means)})
                check(
                    all(
                        sum(q * vals[i] for i, q in coeff) <= rhs for coeff, rhs in rows
                    ),
                    "conditional strip rows",
                )
            total += len(rows)
    return total


def ordered_integral_controls():
    """Exhaust an independent arrangement of all arms on small exact instances."""
    from random import Random
    from r2_cert import optimal, ordered_tangent

    directions = [ANGLES[k] for k in (3, 12, 21, 32, 43)]
    left, right = Q(1, 4), Q(3, 4)
    t = [s / c for c, s in directions]
    n = [c / s for c, s in directions]

    def oracle(b, c):
        lines = [(a, -v) for a, v in zip(t, b)]
        lines += [(-a, a - v) for a, v in zip(n, c)]
        points = {left, right}
        for (m, q), (v, w) in combinations(lines, 2):
            if m != v:
                x = (w - q) / (m - v)
                if left < x < right:
                    points.add(x)
        points = sorted(points)

        def heights(x):
            return [min(a * x - u, g * (1 - x) - v) for a, g, u, v in zip(t, n, b, c)]

        prev = heights(left)
        totals = [Q(0)] * len(b)
        for a, z in zip(points, points[1:]):
            nxt = heights(z)
            totals = [
                max(totals[i:]) + (z - a) * (x + y) / 2
                for i, (x, y) in enumerate(zip(prev, nxt))
            ]
            prev = nxt
        nodes = sorted(list(zip(t, b)) + list(zip([-v for v in n], c)))
        energy = sum(
            (v - w) ** 2 / (2 * (h - l)) for (l, w), (h, v) in zip(nodes, nodes[1:])
        )
        return max(totals), max(totals) + energy

    rng = Random(134)
    refs = [([Q(0)] * len(t), [Q(0)] * len(t))]
    # All peaks coincide, first at a boundary and then at an interior point.
    for at in (left, Q(1, 2), right):
        refs.append(([a * at for a in t], [v * (1 - at) for v in n]))
    for _ in range(24):
        refs.append(tuple([Q(rng.randrange(-7, 17), 16) for _ in t] for _ in range(2)))
    for i, (b, c) in enumerate(refs):
        v, e = oracle(b, c)
        check(
            optimal(t, n, b, c, left, right)[0] == v,
            "ordered optimum vs all arm crossings",
        )
        h, gb, gc = ordered_tangent(directions, b, c, left, right)
        dot = lambda g, x: sum(a * u for a, u in zip(g, x))
        check(h + dot(gb, b) + dot(gc, c) == e, "support is exact at its reference")
        u, w = refs[(i + 7) % len(refs)]
        _, f = oracle(u, w)
        _, mid = oracle(
            [(a + x) / 2 for a, x in zip(b, u)], [(a + x) / 2 for a, x in zip(c, w)]
        )
        check(
            2 * mid <= e + f and h + dot(gb, u) + dot(gc, w) <= f,
            "ordered convexity and support",
        )
    # Removing the quadratic energy breaks convexity even for one tent.
    single = lambda b, c: optimal([Q(1)], [Q(1)], [Q(b)], [Q(c)], Q(0), Q(1))[0]
    check(
        2 * single(0, 0) > single(Q(1, 4), Q(-1, 4)) + single(Q(-1, 4), Q(1, 4)),
        "bare tent must fail convexity",
    )
    return len(refs)


def negatives(witness):
    from r2_cert import Model, PARTIAL_LEVELS, Core, REFERENCE, verify_core

    check(witness > Q("1.64743"), "impossible finite-angle upper escaped")
    m = Model(7, 7, 24, PARTIAL_LEVELS[0])
    rows = m.matrix(m.initial())
    for bad in ([len(rows), 1], [0, -1], [0, 1, 0, 1], [0]):
        try:
            m.upper(rows, bad)
        except (ValueError, TypeError, IndexError):
            pass
        else:
            raise ValueError("bad multiplier accepted")
    pm = Core(2, T, 8, REFERENCE)
    box = pm.initial()
    rows = pm.matrix(box)
    check(pm.upper(rows, [], {}) == 0, "empty dual cannot contradict")
    for trace in ([["end", []]], [["split", 0, box[0][0]]], []):
        try:
            verify_core(pm, trace)
        except ValueError:
            pass
        else:
            raise ValueError("malformed proof accepted")
    # The envelope merger is challenged with crossing, coincident and disjoint tents.
    f = [(Q(0), Q(1), Q(2), Q(0))]
    g = [(Q(0), Q(1), Q(-2), Q(2))]
    check(
        len(combine_graph(f, g, True)) == 2 and combine_graph(f, f, False) == f,
        "crossing controls",
    )


def main():
    import gzip, json
    from pathlib import Path
    from r2_cert import ANGLES as production_angles, Model

    check(ANGLES == production_angles, "independent 48-angle reconstruction")
    rl, ru, d, off, low, high, wit = areas()
    check(
        Q("1.647371148557455172") < low <= high < Q("1.647371148557455173"),
        "Romik finite-pose enclosure",
    )
    check(wit == WITNESS and ru < low < high < wit < T, "rational connected witness")
    means_by_n = {}
    geometric = row_calibration(
        Model(0, 0, 64, list(range(48))), d, off, rl, ru, means_by_n
    )
    graphs = [deficit_graph(d, off, sg) for sg in (False, True)]
    with gzip.open(Path(__file__).with_name("r2_proofs.json.gz"), "rt") as stream:
        data = json.load(stream)
    import r2_cert as prod

    # For each grid used by a partial proof, each angular list in a motion
    # case is a contiguous sublist of its respective full-turn list.
    # This calibrates all its unconditional row families on the same Romik poses.
    grids = {
        (e[1], e[2])
        for trace in data["partial"].values()
        for e in trace
        if e[0] != "split"
    }
    for level, n in sorted(grids):
        geometric += row_calibration(
            Model(0, 0, n, prod.PARTIAL_LEVELS[level]), d, off, rl, ru, means_by_n
        )
    conditional = sum(partial_strip_controls(n) for n in {n for _, n in grids})
    # Use a rational hypothesis strictly below the independently enclosed
    # continuous area so every area-dependent structural inequality applies.
    calibration = prod.Core(
        data["skip"], Q("1.64495521842543"), data["core_grid"], prod.REFERENCE
    )
    count, bad = check_core(calibration, d, off, graphs)
    check(not bad, "true-area ordered core or structural row fails")
    geometric += count
    false = prod.Core(data["skip"], T, data["core_grid"], prod.REFERENCE)
    count, bad = check_core(false, d, off, graphs)
    check(
        any(lo > 0 for idx, hi, lo in bad),
        "false area accepted by all ordered core rows",
    )
    angle_reduction()
    local_geometry()
    negatives(wit)
    ordered_checks = ordered_integral_controls()
    print(
        f"PASS 96 Romik corridor poses, {geometric} Romik rows, {conditional} conditional strip rows, all 64 motion cases, {ordered_checks} ordered-integral controls and negative controls"
    )
    print(
        f"Romik finite enclosure (1.647371148557455172, 1.647371148557455173); connected witness {decimal_floor(wit, 18)}..."
    )
    print(f"Certificate minus witness < {decimal_floor(T - wit + Q(1, 10**15), 15)}")


# Exact half-angle tangents for the ten comparison schedules in the proof.
# Running this optional table uses the same outward enclosure as the chosen schedule.
SCHEDULES = {
    (
        24,
        "uniform",
    ): "3/95 6/95 7/74 12/95 13/82 17/89 19/85 19/74 25/86 13/40 9/25 19/48",
    (24, "phase"): "3/62 3/31 7/48 5/29 1/5 22/97 14/55 24/85 23/74 18/53 31/84 2/5",
    (
        32,
        "uniform",
    ): "1/42 1/21 1/14 2/21 11/92 14/97 16/95 16/83 5/23 8/33 26/97 27/92 31/97 9/26 22/59 2/5",
    (
        32,
        "phase",
    ): "3/82 3/41 11/100 11/75 1/6 3/16 16/77 8/35 1/4 23/85 7/24 21/67 33/98 5/14 19/50 31/77",
    (
        40,
        "uniform",
    ): "1/52 1/26 5/87 1/13 5/52 3/26 12/89 15/97 4/23 19/98 3/14 11/47 15/59 25/91 13/44 25/79 26/77 14/39 8/21 27/67",
    (
        40,
        "phase",
    ): "1/34 1/17 7/79 11/93 5/34 8/49 16/89 11/56 10/47 14/61 17/69 5/19 23/82 25/84 23/73 1/3 34/97 7/19 29/75 32/79",
    (
        48,
        "uniform",
    ): "1/62 3/94 4/83 5/78 7/87 8/83 8/71 4/31 9/62 16/99 13/73 15/77 11/52 21/92 13/53 16/61 19/68 19/64 11/35 1/3 7/20 32/87 17/44 17/42",
    (
        48,
        "phase",
    ): "2/81 4/81 2/27 9/91 12/97 9/61 5/31 11/63 10/53 17/84 8/37 23/100 21/86 23/89 3/11 27/94 19/63 31/98 33/100 28/81 22/61 35/93 34/87 37/91",
    (
        64,
        "uniform",
    ): "1/83 2/83 2/55 3/62 2/33 4/55 5/59 3/31 6/55 9/74 13/97 13/89 13/82 7/41 11/60 19/97 5/24 19/86 18/77 18/73 7/27 3/11 2/7 20/67 24/77 13/40 23/68 19/54 34/93 11/29 35/89 35/86",
    (
        64,
        "phase",
    ): "1/54 1/27 1/18 7/94 4/43 11/98 11/84 13/88 3/19 16/95 17/95 7/37 1/5 21/100 15/68 3/13 22/91 25/99 5/19 23/84 27/95 13/44 19/62 20/63 23/70 18/53 20/57 25/69 34/91 37/96 23/58 29/71",
}


def schedule_table():
    global ANGLES
    chosen = ANGLES
    try:
        for (m, kind), half in SCHEDULES.items():
            angles = [
                ((1 - t * t) / (1 + t * t), 2 * t / (1 + t * t))
                for t in map(Q, half.split())
            ]
            ANGLES = angles + [(b, a) for a, b in reversed(angles)]
            check(len(ANGLES) == m, "comparison schedule length")
            _, _, d, off = romik_inputs()
            lo = measure(lines(d, off, False), d.lo)
            hi = measure(lines(d, off, True), d.hi)
            a, b = decimal_floor(lo, 12), decimal_floor(hi, 12)
            check(a == b, "comparison schedule precision")
            print(f"{m:2d} {kind:7s} {a}...")
    finally:
        ANGLES = chosen


if __name__ == "__main__":
    import sys

    if sys.argv[1:] == ["--schedules"]:
        schedule_table()
    else:
        check(len(sys.argv) == 1, "usage: r2_stress.py [--schedules]")
        main()
