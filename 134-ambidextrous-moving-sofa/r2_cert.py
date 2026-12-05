"""Exact integer verifier for the R2 moving-sofa upper bound."""

from fractions import Fraction as F
import gzip
import json
from pathlib import Path

T = F("413/250")
PARTIAL_T = F(16499, 10000)
SCALE = 10**9
WEIGHT = 10**8
GRID = 10**5
MAX_Z = F(61, 100)
HALF = [
    F(x)
    for x in (
        "1/20",
        "1/10",
        "4/29",
        "1/6",
        "3/16",
        "1/5",
        "3/14",
        "5/22",
        "6/25",
        "1/4",
        "5/19",
        "3/11",
        "2/7",
        "3/10",
        "4/13",
        "8/25",
        "1/3",
        "17/50",
        "7/20",
        "4/11",
        "3/8",
        "5/13",
        "2/5",
        "7/17",
    )
]
ANGLES = [((1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)) for t in HALF]
ANGLES += [(s, c) for c, s in reversed(ANGLES)]
M = len(ANGLES)
# Each endpoint bin may contain unsampled switching locations and additional test angles.
CUTS = [0, 2, 4, 7, 10, 13, 16, 17]
FULL = ANGLES


def require(test, message):
    if not test:
        raise ValueError(message)


def ceil(x):
    return -((-x.numerator) // x.denominator)


def integer_row(coeff, bound):
    """Outward round a*x <= b, using |x_j| <= 2."""
    terms = []
    error = 0
    for j, value in coeff.items():
        v = value * SCALE
        a = v.numerator // v.denominator
        if a:
            terms.append((j, a))
        if v.denominator != 1:
            error += 2
    return tuple(terms), ceil(bound * SCALE) + error


def hinge(l, r, a):
    if a <= l:
        return (l + r) / 2 - a
    if a >= r:
        return F(0)
    return (r - a) ** 2 / (2 * (r - l))


class Model:
    def __init__(self, m, e, n, ids):
        require(0 <= m < len(CUTS) and 0 <= e < len(CUTS) and 1 <= n <= 512, "bad case")
        self.m, self.e, self.n, self.ids = m, e, n, ids
        self.v = [(0, *FULL[i]) for i in ids if i < len(FULL) - CUTS[m]] + [
            (1, *FULL[i]) for i in ids if CUTS[m] <= i < len(FULL) - CUTS[e]
        ]
        self.apex = []
        self.rows = []
        self.cells = tuple((F(i, n), F(i + 1, n)) for i in range(n))

        def row(c, b=0):
            self.rows.append(integer_row(c, b))

        base = 1 + 2 * n
        nv = base + 2 * len(self.v)
        self.bounds = [(F(1, 5), MAX_Z)] + [(F(0), MAX_Z)] * (nv - 1)
        target = PARTIAL_T
        for k in range(19, 63):
            z0 = F(k, 100)
            row(
                {0: 2 * target * z0 - 1, **{j: F(1, n) for j in range(1, base)}},
                target * z0 * z0,
            )
        for i in range(n):
            row({1 + i: 1, 1 + n + i: 1, 0: -1})
        for k, (side, c, s) in enumerate(self.v):
            p = base + 2 * k
            q = p + 1
            row({p: 1, 0: -c})
            row({q: 1, 0: -s})
            self.apex.append((c * c, {0: s - c, p: s, q: -c}))
            for i, (l, r) in enumerate(self.cells):
                t = (l + r) / 2
                j = 1 + i + side * n
                row({p: 1 / c, j: -1}, s / c * t)
                row({q: 1 / s, j: -1}, c / s * (1 - t))
        for side in (0, 1):
            for pq in (0, 1):
                group = []
                for k, (sid, c, s) in enumerate(self.v):
                    if sid == side:
                        if pq:
                            c, s = s, c
                        group.append((s / c, c, base + 2 * k + pq))
                group.sort()
                for (t, c, i), (u, b, j) in zip(group, group[1:]):
                    row({j: 1 / (u * b), i: -1 / (t * c)})
                    row({i: 1 / c, j: -1 / b})
                    row({j: 1 / b, i: -1 / c}, u - t)
                for (t, c, i), (u, b, j), (v, a, k) in zip(group, group[1:], group[2:]):
                    row({i: (v - u) / c, k: (u - t) / a, j: -(v - t) / b})
        for k, (side, c, s) in enumerate(self.v):
            for j, (sid, b, a) in enumerate(self.v):
                if side == 0 and sid == 1:
                    row({base + 2 * k: 1 / c, base + 2 * j: 1 / b, 0: -1})
                    row({base + 2 * k + 1: 1 / s, base + 2 * j + 1: 1 / a, 0: -1})
        strips = []
        if m:
            c, s = FULL[-1 - CUTS[m]]
            b, a = FULL[-1 - CUTS[m - 1]]
            strips.append((b / a, c / s, 1 / s))
        if e > 0:
            c, s = FULL[CUTS[e]]
            b, a = FULL[CUTS[e - 1]]
            strips.append((-s / c, -a / b, 1 / c))
        for low, high, thickness in strips:
            b, k = len(self.bounds), len(self.bounds) + 1
            self.bounds.extend([(F(-2), F(2)), (low, high)])
            for i, (l, r) in enumerate(self.cells):
                t = (l + r) / 2
                row({b: 1, k: t, 1 + i: -1})
                row({b: -1, k: -t, 0: 1 - thickness, 1 + n + i: -1})
        # Use a common fixed-point denominator for the residual box as well.
        self.ibounds = [
            ((l * GRID).__floor__(), ceil(u * GRID)) for l, u in self.bounds
        ]
        self.static = len(self.rows)
        self.first_hinge = self.static + 2 * len(self.v)
        self.cache = {}
        self.affine = {}
        self.cnt = 0

    def initial(self):
        box = []
        for _, c, s in self.v:
            lo = s - c - c * s
            hi = s - c + c * s
            a = c * c + min(lo / 5, MAX_Z * lo)
            b = c * c + max(hi / 5, MAX_Z * hi)
            box.append(((a * GRID).__floor__(), ceil(b * GRID)))
        return box

    def block(self, k, lo, hi):
        key = k, lo, hi
        if key in self.cache:
            return self.cache[key]
        h, w = self.apex[k]
        a, b = F(lo, GRID), F(hi, GRID)
        require(a < b, "empty or singleton apex interval")
        side, c, s = self.v[k]
        p = 1 + 2 * self.n + 2 * k
        # If the whole cell is on one side of every possible apex, the
        # corresponding arm is affine everywhere on it and independent of the box.
        if k not in self.affine:
            pieces = []
            for i, (l, r) in enumerate(self.cells):
                t = (l + r) / 2
                j = 1 + i + (1 - side) * self.n
                pieces.append(
                    (
                        integer_row({0: 1 - 1 / c, p: -1 / c, j: -1}, -s * t / c),
                        integer_row(
                            {0: 1 - 1 / s, p + 1: -1 / s, j: -1}, -c * (1 - t) / s
                        ),
                    )
                )
            self.affine[k] = pieces
        entries = []
        for i, (l, r) in enumerate(self.cells):
            if (i + 1) * GRID <= lo * self.n:
                entries.append(self.affine[k][i][0])
                continue
            if i * GRID >= hi * self.n:
                entries.append(self.affine[k][i][1])
                continue
            mid = (l + r) / 2
            left = hinge(l, r, a)
            slope = (hinge(l, r, b) - left) / (b - a)
            alpha = slope / (s * c)
            j = 1 + i + (1 - side) * self.n
            coeff = {0: 1 - 1 / c, p: -1 / c, j: -1}
            for var, v in w.items():
                coeff[var] = coeff.get(var, 0) - alpha * v
            entries.append(
                integer_row(coeff, -s / c * mid + left / (s * c) + alpha * (h - a))
            )
        boundrows = [
            integer_row(w, b - h),
            integer_row({j: -v for j, v in w.items()}, h - a),
        ]
        result = boundrows, entries
        self.cache[key] = result
        return result

    def matrix(self, box):
        chunks = [self.block(k, *interval) for k, interval in enumerate(box)]
        rows = (
            self.rows
            + [r for b, _ in chunks for r in b]
            + [r for _, g in chunks for r in g]
        )
        if self.m == 0 and self.e == 0:
            # Reflection in x sends the central apex sum on each side to 2 minus
            # that sum. Reflection in y interchanges the sides.
            for signs, bound in [((1, -1), 0), ((1, 1), 2)]:
                w = {}
                h = F(0)
                for side, sign in enumerate(signs):
                    for k in (len(self.ids) // 2 - 1, len(self.ids) // 2):
                        c, v = self.apex[len(self.ids) * side + k]
                        h += sign * c
                        for j, b in v.items():
                            w[j] = w.get(j, 0) + sign * b
                rows.append(integer_row(w, bound - h))
        return rows

    def upper(self, rows, dual, objective=None):
        """Exact upper bound for objective dot x; result in SCALE*WEIGHT*GRID units."""
        resid = [0] * len(self.bounds)
        value = 0
        if objective:
            # objective is outward rounded independently, as objective*x <= rounded*x + error.
            terms, err = integer_row({j: -v for j, v in objective.items()}, 0)
            for j, v in terms:
                resid[j] = -v * WEIGHT
            value = err * WEIGHT
        require(len(dual) % 2 == 0, "malformed dual")
        last = -1
        for n in range(0, len(dual), 2):
            idx, weight = dual[n], dual[n + 1]
            require(
                type(idx) is int
                and last < idx < len(rows)
                and type(weight) is int
                and weight > 0,
                "bad dual entry",
            )
            last = idx
            terms, rhs = rows[idx]
            value += weight * rhs
            for j, v in terms:
                resid[j] -= weight * v
        result = value * GRID
        for v, (lo, hi) in zip(resid, self.ibounds):
            result += v * (hi if v >= 0 else lo)
        self.cnt += 1
        return result


def check_romik_comparison():
    # Romik's X and Y are the positive roots of two increasing cubics.
    denominator = 10**17
    xl = F(135530139760811990, denominator)
    xu = xl + F(1, denominator)
    yl = F(29803581899166076, denominator)
    yu = yl + F(1, denominator)
    require(xl * xl * (xl + 3) < 8 < xu * xu * (xu + 3), "Romik X bracket")
    require(yl * (4 * yl * yl + 3) < 1 < yu * (4 * yu * yu + 3), "Romik Y bracket")

    def atan_sum(q, terms):
        return sum((-1) ** k * q ** (2 * k + 1) / (2 * k + 1) for k in range(terms))

    lower = xl + atan_sum(yl, 20)
    upper = xu + atan_sum(yu, 21)
    require(
        F("1.64495521842543") < lower < upper < F("1.64495521842545") < T,
        "Romik area comparison",
    )


def angleset(half):
    return sorted(set(half) | {M - 1 - i for i in half})


PARTIAL_LEVELS = [
    angleset([0, 2, 4, 8, 12, 17, 20, 23]),
    angleset([0, 1, 2, 3, 4, 6, 8, 10, 12, 15, 17, 19, 21, 23]),
    list(range(M)),
]


def vvkeys(m, e, ids):
    return [(0, i) for i in ids if i < M - CUTS[m]] + [
        (1, i) for i in ids if CUTS[m] <= i < M - CUTS[e]
    ]


def verify_vertical(case, events, metrics):
    m, e = case
    grids = {}
    stream = iter(events)

    def grid(level, n):
        require(
            type(level) is int and 0 <= level < len(PARTIAL_LEVELS),
            "invalid angular grid",
        )
        require(type(n) is int and 1 <= n <= 512, "invalid integration grid")
        if (level, n) not in grids:
            ids = PARTIAL_LEVELS[level]
            model = Model(m, e, n, ids)
            grids[level, n] = model, vvkeys(m, e, ids), model.initial()
        return grids[level, n]

    def visit(state):
        for step in stream:
            tag = step[0]
            if tag == "split":
                _, side, k, cut = step
                key = side, k
                require(key in state and type(cut) is int, "unknown apex")
                l, r = state[key]
                require(l < cut < r, "bad split")
                left = state.copy()
                right = state.copy()
                left[key] = l, cut
                right[key] = cut, r
                return visit(left) + visit(right)
            require(tag in ("bound", "end"), "unknown operation")
            _, level, n, proof = step
            model, keys, initial = grid(level, n)
            box = [state.get(k, v) for k, v in zip(keys, initial)]
            matrix = model.matrix(box)
            if tag == "end":
                require(model.upper(matrix, proof) < 0, "terminal contradiction failed")
                return 1
            new = state.copy()
            for k, sign, b, dual in proof:
                require(
                    type(k) is int
                    and 0 <= k < len(keys)
                    and type(sign) is int
                    and sign in (-1, 1)
                    and type(b) is int,
                    "bad update",
                )
                h, w = model.apex[k]
                val = model.upper(matrix, dual, {j: sign * v for j, v in w.items()})
                require(
                    val <= (F(sign * b, GRID) - sign * h) * SCALE * WEIGHT * GRID,
                    "invalid bound",
                )
                l, r = new.get(keys[k], box[k])
                if sign == 1:
                    r = min(r, b)
                else:
                    l = max(l, b)
                require(l < r, "invalid nonterminal box")
                new[keys[k]] = l, r
            state = new
        raise ValueError("incomplete proof tree")

    leaves = visit({})
    require(next(stream, None) is None, "extra proof nodes")
    metrics[0] += leaves
    metrics[1] += sum(model.cnt for model, _, _ in grids.values())


# A rational reference for the supporting planes of the ordered integral.
REFERENCE = (
    23412294,
    [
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
    ],
)


def optimal(t, n, b, c, L, R):
    """Maximize the integral over nonincreasing sequences of tent labels."""
    M = len(t)
    ap = [(n[i] - c[i] + b[i]) / (t[i] + n[i]) for i in range(M)]

    def primitive(i, x):
        # Integral up to x (the additive constant cancels).
        return (
            t[i] * x * x / 2 - b[i] * x - (t[i] + n[i]) * max(F(0), x - ap[i]) ** 2 / 2
        )

    # Incoming switch records specify the best prefix and the start of the final label.
    records = [[(L, F(0), ())] for i in range(M)]
    best = None
    for i in reversed(range(M)):
        choices = sorted((x, v - primitive(i, x), path) for x, v, path in records[i])
        outs = [(R, -1)]
        for j in range(i):
            x = (n[i] - c[i] + b[j]) / (n[i] + t[j])
            if L < x < R and ap[i] <= x <= ap[j]:
                outs.append((x, j))
        pos = 0
        prefix = None
        for x, j in sorted(outs):
            while pos < len(choices) and choices[pos][0] <= x:
                left, val, path = choices[pos]
                if prefix is None or val > prefix[0]:
                    prefix = val, path, left
                pos += 1
            if prefix is None:
                continue
            val, path, left = prefix
            value = val + primitive(i, x)
            path = path + ((left, x, i),)
            if j < 0:
                if best is None or value > best[0]:
                    best = value, path
            else:
                records[j].append((x, value, path))
    return best


def ordered_tangent(angles, b, c, L, R):
    """Return one global affine lower bound for the convex energy D+I."""
    M = len(b)
    t = [s / c0 for c0, s in angles]
    n = [c0 / s for c0, s in angles]
    value, path = optimal(t, n, b, c, L, R)
    gb = [F(0)] * M
    gc = gb.copy()
    for lo, hi, i in path:
        ap = (n[i] - c[i] + b[i]) / (t[i] + n[i])
        left = min(hi, max(lo, ap)) - lo
        gb[i] -= left
        gc[i] -= hi - lo - left
    for k in range(M - 1):
        for gr, vs, ts, i, j in [(gb, b, t, k, k + 1), (gc, c, n, k + 1, k)]:
            dx = ts[j] - ts[i]
            db = vs[j] - vs[i]
            v = db / dx
            value += db * v / 2
            gr[j] += v
            gr[i] -= v
    v = (b[0] - c[-1]) / (t[0] + n[-1])
    value += (b[0] - c[-1]) * v / 2
    gb[0] += v
    gc[-1] -= v
    return (
        value - sum(g * x for g, x in zip(gb, b)) - sum(g * x for g, x in zip(gc, c)),
        gb,
        gc,
    )


A = 10**11
D = 10**8
G = 10**6


def scale(v, a):
    return {j: v * b for j, b in a.items() if v * b}


def lin(*args):
    out = {}
    for v, a in args:
        for j, b in a.items():
            out[j] = out.get(j, 0) + v * b
    return {j: b for j, b in out.items() if b}


def cn(x):
    return {-1: F(x)}


def vr(i):
    return {i: F(1)}


def ir(a):
    """Round an affine expression <= 0 outwards on a nonnegative box."""
    return tuple(
        (j, (s * A).__floor__()) for j, s in a.items() if j >= 0 and (s * A).__floor__()
    ), (-A * a.get(-1, 0)).__ceil__()


def plane(angles, reference, L, R):
    d, ps = reference
    b = [(p / c + 1 / c - 1) / d for (c, s), p in zip(angles, ps)]
    q = [(p / s + 1 / s - 1) / d for (c, s), p in zip(angles, reversed(ps))]
    return ordered_tangent(angles, b, q, L, R)


class Core:
    def __init__(self, skip, T, n, reference, limits=(F(41, 100), F(59, 100))):
        self.target = F(T)
        self.angs = ANGLES[skip : len(ANGLES) - skip]
        M = len(self.angs)
        self.M = M
        self.n = n
        L, R = limits
        width, whole = reference
        p = [F(i, 10**7) for i in whole[skip : len(whole) - skip]]
        h, gb, gc = plane(self.angs, (F(width, 10**7), p), L, R)
        self.rows = []
        self.cache = {}
        self.cnt = 0
        self.bounds = [(F(1, 5), F(61, 100))] + [(F(0), F(61, 100))] * (
            2 * M + 2 * n + 2
        )
        z = vr(0)
        bv = [vr(1 + 2 * k) for k in range(M)]
        cv = [vr(2 + 2 * k) for k in range(M)]
        pf = 1 + 2 * M
        wing = [vr(pf + i) for i in range(2 * n)]
        fl, fr = vr(pf + 2 * n), vr(pf + 2 * n + 1)
        tt = [s / c for c, s in self.angs]
        ns = [c / s for c, s in self.angs]
        ff = [1 / c - 1 for c, s in self.angs]
        gg = [1 / s - 1 for c, s in self.angs]
        tmin = tt[0]
        self.tmin = tmin
        require(tmin == ns[-1], "asymmetric core angles")

        def row(e):
            self.rows.append(ir(e))

        for b in bv + cv:
            row(lin((1, b), (-1, z)))
        for b, t in [(bv, tt), (cv[::-1], ns[::-1])]:
            for i in range(M - 1):
                diff = lin((1, b[i + 1]), (-1, b[i]))
                row(scale(-1, diff))
                row(lin((1, diff), (-1, cn((t[i + 1] - t[i]) / 4))))
                row(lin((1 / t[i + 1], b[i + 1]), (-1 / t[i], b[i])))
            for i in range(M - 2):
                row(
                    lin(
                        (t[i + 2] - t[i + 1], b[i]),
                        (t[i] - t[i + 2], b[i + 1]),
                        (t[i + 1] - t[i], b[i + 2]),
                    )
                )
        # Huber prefix cost, exactly the maximum over these tangents if all
        # slopes in [0,1/4] are used. A finite set gives a lower bound.
        for b, v in [(bv[0], fl), (cv[-1], fr)]:
            for j in range(33):
                t = F(j, 128)
                row(lin((t, b), (-1, v), (-1, cn(tmin * t * t / 2))))
        delta = lin((1, bv[0]), (-1, cv[-1]))
        row(scale(-1, delta))
        ell = {}
        N = F(0)
        for b, t, f in [(bv, tt, ff), (cv[::-1], ns[::-1], gg[::-1])]:
            for i in range(M - 1):
                df = f[i + 1] - f[i]
                coef = df / (t[i + 1] - t[i])
                N += df * coef
                ell = lin((1, ell), (coef, b[i + 1]), (-coef, b[i]))
        K = N - self.target
        require(K > 0, "nonpositive scalar coefficient")
        require(
            (4 + K) * MAX_Z**2 < 20 and tmin > F(1, 10) and MAX_Z**2 < 4 * tmin,
            "auxiliary variable ranges",
        )
        self.K = K
        self.ell = ell
        self.H = lin((1, ell), (K, z))
        self.delta = delta
        tangent = cn(h)
        zcoef = F(0)
        for k in range(M):
            tangent = lin((1, tangent), (gb[k], bv[k]), (gc[k], cv[k]))
            zcoef += gb[k] * ff[k] + gc[k] * gg[k]
        tangent = lin((1, tangent), (zcoef, z))
        self.wcells = [
            (a + (b - a) * j / n, a + (b - a) * (j + 1) / n)
            for a, b in [(F(1, 4), L), (R, F(3, 4))]
            for j in range(n)
        ]
        first_area_test = lin(
            (2, tangent),
            (2, fl),
            (2, fr),
            (-1, z),
            *[(2 * (r - l), v) for (l, r), v in zip(self.wcells, wing)],
        )
        self.apex = [
            lin(
                (1, cn(ns[k] / (tt[k] + ns[k]))),
                (1 / (tt[k] + ns[k]), bv[k]),
                (-1 / (tt[k] + ns[k]), cv[k]),
                ((ff[k] - gg[k]) / (tt[k] + ns[k]), z),
            )
            for k in range(M)
        ]
        # Wing integration may use a subset. Its angular supports are also
        # used for the ordinary slice test. The central integral uses all M.
        self.kept = sorted(
            {0, M - 1, *range(2, M, 4), *(M - 1 - i for i in range(2, M, 4))}
        )
        self.nf = len(self.kept)
        self.forms = [self.apex[k] for k in self.kept] + [self.H, delta]
        # A second valid area test on the same restricted supports strengthens the initial box.
        no = 12
        nc = 24
        self.extra_cells = [
            (L + (R - L) * j / nc, L + (R - L) * (j + 1) / nc) for j in range(nc)
        ]
        self.extra_base = len(self.bounds)
        self.bounds += [(F(0), F(61, 100))] * (2 * no + nc)
        ol = [vr(self.extra_base + i) for i in range(2 * no)]
        self.midbase = self.extra_base + 2 * no
        for i in range(no):
            mid = F(2 * i + 1, 8 * no)
            for k in self.kept:
                row(lin((1, bv[k]), (-1, cn(tt[k] * mid)), (-1, ol[i])))
                row(lin((1, cv[k]), (-1, cn(ns[k] * mid)), (-1, ol[i + no])))
        losses = lin(
            *[(F(1, 2 * no), v) for v in ol],
            *[(2 * (r - l), v) for (l, r), v in zip(self.wcells, wing)],
            *[
                (2 * (r - l), vr(self.midbase + i))
                for i, (l, r) in enumerate(self.extra_cells)
            ],
        )
        for k in range(20, 62):
            v = F(k, 100)
            row(
                lin(
                    (1, losses),
                    (2 * self.target * v - 1, z),
                    (-1, cn(self.target * v * v)),
                )
            )
        allcells = self.wcells + self.extra_cells
        mesh = sorted(set(x for pair in allcells for x in pair))
        missing = wing + [vr(self.midbase + i) for i in range(len(self.extra_cells))]
        self.hands = [first_area_test]
        dref = F(width, 10**7)
        b0 = [(pp / co + 1 / co - 1) / dref for pp, (co, si) in zip(p, self.angs)]
        c0 = [
            (pp / si + 1 / si - 1) / dref
            for pp, (co, si) in zip(reversed(p), self.angs)
        ]
        for shift, fac in [
            (F(0), F(3, 4)),
            (F(0), F(5, 4)),
            (F(-1, 30), F(1)),
            (F(1, 30), F(1)),
            (F(0), F(1)),
        ]:
            xL = min(mesh, key=lambda v: abs(v - (F(1, 2) + shift - F(1, 10) * fac)))
            xR = min(mesh, key=lambda v: abs(v - (F(1, 2) + shift + F(1, 10) * fac)))
            br = [fac * b + t * ((1 - fac) / 2 + shift) for b, t in zip(b0, tt)]
            cr = [fac * b + t * ((1 - fac) / 2 - shift) for b, t in zip(c0, ns)]
            h2, g1, g2 = ordered_tangent(self.angs, br, cr, xL, xR)
            a = lin(
                (1, cn(h2)),
                (
                    sum(u * v for u, v in zip(g1, ff))
                    + sum(u * v for u, v in zip(g2, gg)),
                    z,
                ),
                *[(x, b) for x, b in zip(g1, bv)],
                *[(x, b) for x, b in zip(g2, cv)],
            )
            hand = lin(
                (2, a),
                (2, fl),
                (2, fr),
                (-1, z),
                *[
                    (2 * (r - l), v)
                    for (l, r), v in zip(allcells, missing)
                    if r <= xL or l >= xR
                ],
            )
            self.hands.append(hand)
        self.forms.extend([z, ell, bv[0], cv[-1]])
        self.wvar = vr(len(self.bounds))
        self.pvar = vr(len(self.bounds) + 1)
        self.bounds.extend([(F(0), F(20)), (F(0), F(2))])
        self.ibounds = [
            ((a * G).__floor__(), (b * G).__ceil__()) for a, b in self.bounds
        ]

    def initial(self):
        ans = []
        for f in self.forms:
            lo = hi = f.get(-1, 0)
            for i, v in f.items():
                if i < 0:
                    continue
                l, r = self.bounds[i]
                lo += min(v * l, v * r)
                hi += max(v * l, v * r)
            ans.append(((lo * G).__floor__(), (hi * G).__ceil__()))
        ans[self.nf + 1] = (0, ans[self.nf + 1][1])
        return ans

    def block(self, k, ab):
        key = k, *ab
        if key in self.cache:
            return self.cache[key]
        a, b = [F(v, G) for v in ab]
        c, s = self.angs[k]
        t = s / c
        n = c / s
        f = self.apex[k]
        out = []
        for j, (l, r) in enumerate(self.wcells + self.extra_cells):
            mid = (l + r) / 2
            Dvar = vr(
                1 + 2 * self.M + j
                if j < len(self.wcells)
                else self.midbase + j - len(self.wcells)
            )
            if r <= a:
                e = lin(
                    (1, cn(t * mid)),
                    (-1, vr(1 + 2 * k)),
                    (1 - 1 / c, vr(0)),
                    (-1, Dvar),
                )
            elif l >= b:
                e = lin(
                    (1, cn(n * (1 - mid))),
                    (-1, vr(2 + 2 * k)),
                    (1 - 1 / s, vr(0)),
                    (-1, Dvar),
                )
            else:
                h = hinge(l, r, a)
                alpha = (hinge(l, r, b) - h) * (t + n) / (b - a)
                e = lin(
                    (1, cn(t * mid - (t + n) * h + alpha * a)),
                    (-1, vr(1 + 2 * k)),
                    (1 - 1 / c, vr(0)),
                    (-alpha, f),
                    (-1, Dvar),
                )
            out.append(ir(e))
        self.cache[key] = out
        return out

    def matrix(self, box):
        rows = self.rows.copy()
        for f, (a, b) in zip(self.forms, box):
            rows.extend(
                [ir(lin((1, f), (-1, cn(F(b, G))))), ir(lin((-1, f), (1, cn(F(a, G)))))]
            )
        (la, ua), (ld, ud), (lz, uz), (ll, ul), (lb, ub), (lc, uc) = [
            (F(a, G), F(b, G)) for a, b in box[self.nf :]
        ]
        zz = vr(0)
        bv = vr(1)
        cv = vr(2 * self.M)
        fl = vr(1 + 2 * self.M + 2 * self.n)
        fr = vr(2 + 2 * self.M + 2 * self.n)
        # pvar = 1 + prefix loss minus (B_1-C_M)^2/(4t_min).
        rows.append(
            ir(
                lin(
                    (1, fl),
                    (1, fr),
                    (-1, self.pvar),
                    (1, cn(1 + ld * ud / (4 * self.tmin))),
                    (-(ld + ud) / (4 * self.tmin), self.delta),
                )
            )
        )

        def negative_excess(lo, hi, B):
            q = self.tmin / 4
            v = max(F(0), lo - q) ** 2
            u = max(F(0), hi - q) ** 2
            s = (u - v) / (hi - lo) if lo < hi else F(0)
            return lin(
                (-s / (2 * self.tmin), B), (-1 / (2 * self.tmin), cn(v - s * lo))
            )

        alt = lin(
            (-1, self.pvar),
            (1, cn(1)),
            (1, negative_excess(lb, ub, bv)),
            (1, negative_excess(lc, uc, cv)),
        )
        for j in range(17):
            t = lb + lc + (ub + uc - lb - lc) * j / 16
            rows.append(
                ir(
                    lin(
                        (1, alt),
                        (t / (2 * self.tmin), bv),
                        (t / (2 * self.tmin), cv),
                        (-1, cn(t * t / (4 * self.tmin))),
                    )
                )
            )
        for j in range(13):
            v = ll + (ul - ll) * j / 12
            rows.append(
                ir(
                    lin(
                        (1, self.wvar),
                        (-(la + ua) / self.K, self.H),
                        (2 * v / self.K, self.ell),
                        (1, cn((la * ua - v * v) / self.K)),
                    )
                )
            )
        for zs, es in [(lz, ul), (uz, ll)]:
            rows.append(
                ir(
                    lin(
                        (1, self.wvar),
                        (-2 * zs, self.ell),
                        (-2 * es - self.K * (lz + uz), zz),
                        (1, cn(2 * zs * es + self.K * lz * uz)),
                    )
                )
            )
        for hand in self.hands:
            rows.append(
                ir(
                    lin(
                        (1, hand),
                        (-2, fl),
                        (-2, fr),
                        (2, self.pvar),
                        (-1, cn(2)),
                        (-1, self.wvar),
                    )
                )
            )
        for j, k in enumerate(self.kept):
            rows.extend(self.block(k, box[j]))
        return rows

    def upper(self, rows, weights, ob):
        res = [0] * len(self.bounds)
        v = (ob.get(-1, 0) * A).__ceil__() * D
        for i, a in ob.items():
            if i >= 0:
                res[i] = (a * A).__ceil__() * D
        last = -1
        if len(weights) % 2:
            raise ValueError("malformed dual")
        for i, w in zip(weights[::2], weights[1::2]):
            if (
                type(i) is not int
                or not last < i < len(rows)
                or type(w) is not int
                or w <= 0
            ):
                raise ValueError("invalid dual")
            last = i
            ts, b = rows[i]
            v += w * b
            for j, a in ts:
                res[j] -= w * a
        self.cnt += 1
        return v * G + sum(
            a * (hi if a > 0 else lo) for a, (lo, hi) in zip(res, self.ibounds)
        )


def verify_core(m, events):
    stream = iter(events)

    def visit(box):
        for ev in stream:
            tag = ev[0]
            if tag == "split":
                _, k, b = ev
                require(
                    type(k) is int and 0 <= k < len(box) and type(b) is int,
                    "invalid partition",
                )
                l, u = box[k]
                require(l < b < u, "partition outside box")
                left = box.copy()
                right = box.copy()
                left[k] = l, b
                right[k] = b, u
                return visit(left) + visit(right)
            require(tag in ("bound", "end"), "unknown operation")
            rows = m.matrix(box)
            if tag == "end":
                require(m.upper(rows, ev[1], {}) < 0, "missing terminal contradiction")
                return 1
            new = box.copy()
            for k, sign, b, weights in ev[1]:
                require(
                    type(k) is int
                    and 0 <= k < len(box)
                    and type(sign) is int
                    and sign in (-1, 1)
                    and type(b) is int,
                    "invalid contraction",
                )
                v = m.upper(rows, weights, {j: a * sign for j, a in m.forms[k].items()})
                require(v <= sign * b * A * D, "failed contraction")
                lo, hi = new[k]
                new[k] = (max(lo, b), hi) if sign < 0 else (lo, min(hi, b))
                require(new[k][0] < new[k][1], "empty contracted box")
            box = new
        raise ValueError("unfinished")

    leaves = visit(m.initial())
    require(next(stream, None) is None, "unconsumed proof nodes")
    return leaves, m.cnt


def run():
    check_romik_comparison()
    require(
        M == 48 and all(c * c + s * s == 1 and min(c, s) > 0 for c, s in ANGLES),
        "angle data",
    )
    require(
        all(b / a > s / c for (c, s), (a, b) in zip(ANGLES, ANGLES[1:])), "angle order"
    )
    require(ANGLES == [(s, c) for c, s in reversed(ANGLES)], "complement symmetry")
    c, s = ANGLES[CUTS[-1]]
    require(
        T >= PARTIAL_T > 1 / s
        and PARTIAL_T**2 > 2
        and (1 + c + s) / (c * s) < 5
        and MAX_Z >= 1 / PARTIAL_T,
        "motion reduction",
    )
    with gzip.open(Path(__file__).with_name("r2_proofs.json.gz"), "rt") as stream:
        data = json.load(stream)
    require(data["version"] == 2 and F(data["threshold"]) == T, "payload threshold")
    skip = data["skip"]
    n = data["core_grid"]
    require(
        type(skip) is int and skip == 2 and type(n) is int and n == 18,
        "invalid core grid",
    )
    pieces = data["partial"]
    cases = [(i, j) for i in range(len(CUTS)) for j in range(len(CUTS))]
    required = {f"{i},{j}" for i, j in cases if max(i, j) >= 2}
    require(
        all(
            set(range(skip, M - skip)).issubset(
                {k for side, k in vvkeys(i, j, range(M)) if side == s}
            )
            for i, j in cases
            if max(i, j) < 2
            for s in (0, 1)
        ),
        "common core angle coverage",
    )
    require(set(pieces) == required, "missing motion case")
    stats = [0, 0]
    for key in sorted(required):
        i, j = map(int, key.split(","))
        verify_vertical((i, j), pieces[key], stats)
    model = Core(skip, T, n, REFERENCE)
    require(not data["references"], "unexpected external planes")
    l, c = verify_core(model, data["core"])
    print(
        f"PASS C_41b <= {T}, 64 orientation cases, {1 + len(required)} proof roots, {stats[0] + l} terminal boxes, {stats[1] + c} exact dual checks"
    )


if __name__ == "__main__":
    run()
