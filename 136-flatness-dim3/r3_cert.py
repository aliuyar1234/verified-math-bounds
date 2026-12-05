"""Rational proof of the Track 136 third-round bound. Run with python3 -IBS.

The embedded strings select subdivisions and lattice vectors. Every strict
exclusion is recomputed using integer halfplanes and outward rational bounds.
"""

import base64
import json
import zlib
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd, lcm

H = F(2154701, 10**6)
X = F(1817121, 10**6)
ONE = F(1)
HALF = F(1, 2)
PAIRS = ((0, 1), (1, 2), (2, 0))


def d(m):
    return F(1, 4) + 3 * (m - HALF) ** 2


def slab(width_lo, width_hi, m_lo, m_hi, mx, dm):
    """Lower penalties with zero, one or two competing slabs."""
    peak = min(m_hi, max(m_lo, HALF + 1 / (6 * width_lo)))
    q = peak - width_lo * d(peak)
    if q < 0:
        return None
    zero = (0, 0, 0)
    if m_lo == HALF:
        return zero
    p = q / (width_lo * (2 * m_lo - 1))
    g = 1 - m_hi - p
    if g <= 0:
        return zero
    E = (3 * q + max(0, 1 - 3 * width_lo * (2 * m_lo - 1)) * p) / g
    if E >= 1:
        return zero
    A = min(ONE, 3 * m_hi * width_hi / (4 * (1 - E)))
    di = 2 - R + width_lo
    solo = di * (1 - A)
    if width_lo * min(2 * m_lo, 1 - p) <= mx:
        return (solo, 0, 0)
    c = min(ONE, width_lo * d(m_lo) / (m_hi + p))
    b, r = width_lo * min(2 * m_lo - 1, g) / 2, width_lo * m_lo / 2
    if not 0 <= b < r or r <= dm:
        return (solo, 0, 0)
    loss = 1 - c + c * max(0, dm - b) ** 2 / (2 * dm * (r - b))
    return (solo, max(0, solo - di * dm * loss / 2), max(0, solo - di * dm * loss))


def scalar_cells():
    """Integer endpoints in thousandths. Deficits rounded down on a 10^6 grid."""
    step = 2
    parameter_grid = 1000
    a = R - H
    mx = 6 / a**2
    assert a > 1 and mx < 2 and X < R and 3 * (H - 1) ** 2 > 4 and X**3 > 6
    scale = 1000000
    base = (1000 * (R - mx)) // step * step
    last = int((1000 * H) // step * step)
    grid = range(base, last + 1, step)
    cost = {}
    n = 0
    for i in grid:
        width_lo = F(i, 1000)
        width_hi = min(H, F(i + step, 1000))
        if width_lo <= 2:
            cost[i] = (0, 0, 0)
            continue
        vals = [ONE, ONE, ONE]
        # d is increasing, and m-l*d(m) is decreasing to the right of its peak.
        for t in range(parameter_grid // 2, parameter_grid):
            j, k = F(t, parameter_grid), F(t + 1, parameter_grid)
            n += 1
            q = slab(width_lo, width_hi, j, k, mx, 2 - a)
            if q is None:
                if j >= HALF + 1 / (6 * width_lo):
                    break
            else:
                vals = list(map(min, vals, q))
                if not any(vals):
                    break
        cost[i] = tuple(int(z * scale) for z in vals)
    # Product comparisons use widths in thousandths, including outward final bin.
    r = int(R * 1000)
    assert r == R * 1000
    possible = []
    boxes = 0
    for i in grid:
        if F(i + step, 1000) < R - X:
            continue
        for j in grid:
            if j > i:
                break
            if (r - i - step) * (r - j - step) ** 2 > 6 * 10**9:
                continue
            for k in grid:
                if k > j:
                    break
                boxes += 1
                prod = (r - i - step) * (r - j - step) * (r - k - step)
                if prod > 6 * 10**9:
                    continue
                dc = [cost[q] for q in (i, j, k)]
                cut = max(
                    max(v[0] for v in dc),
                    sum(sorted(v[1] for v in dc)[1:]),
                    sum(v[2] for v in dc),
                )
                if prod <= 6000 * (scale - cut):
                    possible.append((i, j, k))
    return possible, n, boxes


def representatives():
    # Flip x and y to put the first joint corner at (0,0), then z to put
    # the z-coordinate of the second joint corner at 0.
    return product((0, 1), (0, 1, 4, 5), range(8))


DIRS = tuple(
    v for v in product((-1, 0, 1), repeat=3) if next((x for x in v if x), 0) == 1
)


# All contact parameters and all physical or normalized lengths in this routine
# have the indicated fixed denominator. Lower endpoints round down, upper up.
G = 100000


def ceildiv(n, d):
    assert d > 0
    return -((-n) // d)


@lru_cache(None)
def band_window(level, band):
    """Outer enclosures for one minimum-parameter band in the contact triangle."""
    s = F(level, 1000)
    result = [[G, 0] for _ in range(4)]
    span = G
    orientation = 3 * G
    joint = [10 * G] * len(CUTOFFS)
    amin = bmin = G
    amax = bmax = 0
    boxes = 0

    def border(Xl, Xh, Yh, Uh, ul, uh, vl, kh, Hd):
        da = min(Xh - G, ceildiv((Yh - G) * G, ul))
        left = ceildiv(da * (ceildiv(G * G, vl) - ul), G)
        rx = min(Xh - G, ceildiv((Hd - G) * G, G - uh))
        bottom = min(Yh - G, ceildiv((Xh - G) * G, vl))
        base = ul * max(G, Xl - rx) // G
        lo = max(0, G - Yh + base, (base - bottom) * G // Yh)
        return min(G, left), lo, min(G, Uh + ceildiv(kh * rx, G))

    for j in range(M_BANDS[band], M_BANDS[band + 1], 50):
        k = j + 50
        peak = min(F(k, G), max(F(j, G), HALF + 1 / (6 * s)))
        q = peak - s * d(peak)
        if q < 0:
            continue
        assert j > G // 2
        pm = q / (s * (2 * F(j, G) - 1))
        pmax = ceildiv(pm.numerator * G, pm.denominator)
        qgrid = ceildiv(q.numerator * G, q.denominator)
        orientation = min(orientation, level * min(2 * j, G - pmax) // 1000)
        for spread_band in range(20):
            p0 = pmax * spread_band // 20
            p1 = ceildiv(pmax * (spread_band + 1), 20)
            for ratio in range(5):
                al = p0 * ratio // 10
                ah = ceildiv(p1 * (ratio + 1), 10)
                bl = p0 * (9 - ratio) // 10
                bh = ceildiv(p1 * (10 - ratio), 10)
                lo = (j, j + al, j + bl)
                hi = (k, k + ah, k + bh)

                def determinant(t):
                    a, b, c = t
                    return G * G - G * (a + b + c) + a * b + a * c + b * c

                dl = level * (
                    G * G - 3 * G * j + 3 * j * j + (2 * j - G) * p0 + al * bl
                )
                dh = min(level * determinant(hi), k * G * 1000)
                if dl > dh:
                    continue
                factor = 1000 * G * G
                spans_hi = []
                for idx, eta in enumerate((0, ratio + 1, 10 - ratio)):
                    slope = eta * 1000 * G - level * 10 * (2 * j - G)
                    gap = (
                        qgrid
                        + ceildiv(slope * (p1 if slope >= 0 else p0), 10000 * G)
                        - level * al * bl // (1000 * G)
                    )
                    spans_hi.append(
                        min(
                            ceildiv(hi[idx] * factor, dl), G + ceildiv(gap * factor, dl)
                        )
                    )
                for a, b, c in PERMS:
                    boxes += 1
                    Xl = lo[c] * factor // dh
                    Xh = spans_hi[c]
                    Yl = lo[a] * factor // dh
                    Yh = spans_hi[a]
                    if min(Xh, Yh) < G:
                        continue
                    Hd = spans_hi[b]
                    if Hd < G:
                        continue
                    Uh = ceildiv((hi[a] + hi[c] - G) * factor, dl)
                    Vh = ceildiv((G - lo[b]) * factor, dl)
                    ul = G - ceildiv((G - lo[a]) * G, lo[c])
                    uh = G - (G - hi[a]) * G // hi[c]
                    vl = (G - hi[b]) * G // hi[a]
                    vh = ceildiv((G - lo[b]) * G, lo[a])
                    kh = ceildiv((G - lo[c]) * G, lo[c] + lo[b] - G)
                    ih = ceildiv((hi[b] + hi[c] - G) * G, G - hi[c])
                    assert 0 < ul <= uh < G and 0 < vl <= vh < G
                    Ulo = (lo[a] + lo[c] - G) * factor // dh
                    Vlo = (G - hi[b]) * factor // dh
                    amin = min(amin, G - Yh + Ulo)
                    amax = max(amax, Uh)
                    bmin = min(bmin, G - Xh + Vlo)
                    bmax = max(bmax, Vh)
                    wr = G + max(
                        Ulo - ceildiv((Xh - G) * G, vl), Vlo - ceildiv((Yh - G) * G, ul)
                    )
                    assert wr < 10 * G  # Reserved for an empty class of non-edges.
                    ge = level * max(lo[a] + 2 * lo[c] - G, G + lo[a] - hi[b]) // 1000
                    for idx, cap in enumerate(CUTOFFS):
                        if ge <= cap:
                            joint[idx] = min(joint[idx], wr)
                    lx, rx, tx = border(Xl, Xh, Yh, Uh, ul, uh, vl, kh, Hd)
                    ly, ry, ty = border(Yl, Yh, Xh, Vh, vl, vh, ul, ih, Hd)
                    for bound, (lower, upper) in zip(
                        result, ((0, lx), (rx, tx), (0, ly), (ry, ty))
                    ):
                        bound[0] = min(bound[0], lower)
                        bound[1] = max(bound[1], upper)
                    span = max(span, Xh, Yh, Hd)
    if not boxes or any(lower > upper for lower, upper in result):
        return None
    assert all(0 <= lower <= upper <= G for lower, upper in result)
    return (
        tuple(map(tuple, result)),
        span,
        orientation,
        boxes,
        tuple(joint),
        (amin, amax, bmin, bmax),
    )


M_BANDS = (50000, 55500, 57500, 59500, 100000)


@lru_cache(None)
def sharp_window(level, mask=15):
    """Union the four corner ranges and their accompanying bounds over selected bands."""
    parts = [band_window(level, i) for i in range(4) if (1 << i) & mask]
    parts = [w for w in parts if w is not None]
    if not parts:
        return None
    ww = tuple(
        (min(w[0][i][0] for w in parts), max(w[0][i][1] for w in parts))
        for i in range(4)
    )
    cc = tuple((min if i % 2 == 0 else max)(w[5][i] for w in parts) for i in range(4))
    return (
        ww,
        max(w[1] for w in parts),
        min(w[2] for w in parts),
        sum(w[3] for w in parts),
        tuple(map(min, zip(*(w[4] for w in parts)))),
        cc,
    )


CUTOFFS = (180000, 185000, 190000, 195000, 200000)
PERMS = ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0))


def face_boxes(windows, codes):
    """Six axis-face witnesses, in fixed-grid unit-cube coordinates."""
    faces = [[[0, G] for _ in range(3)] for _ in range(6)]
    for i in range(3):
        for side in range(2):
            faces[2 * i + side][i] = [G * side, G * side]
    for (i, j), limits, code in zip(PAIRS, windows, codes):
        for a, b, first, second in ((i, j, 0, 1), (j, i, 1, 0)):
            flip = (code >> (2 - first)) & 1
            other = (code >> (2 - second)) & 1
            for side in range(2):
                lo, hi = limits[2 * (first ^ (code & 1)) + (side ^ flip)]
                faces[2 * a + side][b] = [G - hi, G - lo] if other else [lo, hi]
    return faces


def split_boxes(faces, k):
    face, slot = divmod(k, 2)
    coord = (face // 2 + 1 + slot) % 3
    lo, hi = faces[face][coord]
    if hi - lo < 2:
        raise ValueError("unsplittable face interval")
    mid = (lo + hi) // 2
    for lr in ([lo, mid], [mid, hi]):
        new = list(faces)
        row = list(new[face])
        row[coord] = lr
        new[face] = row
        yield new


def cut(poly, a, b, h):
    """Integer homogeneous coordinates, clipped to a*x+b*y <= h."""
    if not poly:
        return poly
    out = []
    prev = poly[-1]
    old = h * prev[2] - a * prev[0] - b * prev[1]
    for p in poly:
        val = h * p[2] - a * p[0] - b * p[1]
        if val * old < 0:
            s = 1 if old > 0 else -1
            X, Y, W = (s * (old * q - val * r) for q, r in zip(p, prev))
            g = gcd(gcd(X, Y), W)
            out.append((X // g, Y // g, W // g))
        if val >= 0:
            out.append(p)
        prev, old = p, val
    return out


def lp_rows(faces, sign):
    """Necessary polar inequalities from all pairwise witness displacements."""
    low = [tuple(s * p[int(s < 0)] for s, p in zip(sign, f)) for f in faces]
    high = [tuple(s * p[int(s > 0)] for s, p in zip(sign, f)) for f in faces]
    rows = {tuple(x - y for x, y in zip(p, q)) for p in low for q in high}
    # t_i >= 0. A coordinatewise larger left side implies the smaller one.
    rows = sorted((r for r in rows if max(r) > 0), key=sum, reverse=True)
    keep = []
    for a, b, c in rows:
        if not any(a <= x and b <= y and c <= z for x, y, z in keep):
            keep.append((a, b, c))
    return keep


SIGNS = tuple(product((-1, 1), repeat=3))


def certificate(faces, v, tau, spans, hi, prepared=None):
    """Exclude a polar point of support >=tau. All input lengths use grid G."""
    cap = [ceildiv(span * upper, G) for span, upper in zip(spans, hi)]
    cuts = 0
    for index, sign in enumerate(SIGNS):
        sv = [x * s for x, s in zip(v, sign)]
        if 1 not in sv:
            continue
        k = sv.index(1)
        j, other_axis = (i for i in range(3) if i != k)
        # t=G*abs(W*n), with n in the physical polar. In a necessary
        # separating slice: t_k=tau+B*t_j/M+C*t_l/M.
        denj = G if sv[j] > 0 else spans[j]
        denl = G if sv[other_axis] > 0 else spans[other_axis]
        M = lcm(G, denj, denl)
        A = tau * M
        B = -sv[j] * G * (M // denj)
        C = -sv[other_axis] * G * (M // denl)
        poly = [
            (0, 0, 1),
            (cap[j], 0, 1),
            (cap[j], cap[other_axis], 1),
            (0, cap[other_axis], 1),
        ]
        poly = cut(poly, -B, -C, A)
        poly = cut(poly, B, C, cap[k] * M - A)
        rows = prepared[index] if prepared is not None else lp_rows(faces, sign)
        for row in rows:
            if not poly:
                break
            cuts += 1
            poly = cut(
                poly,
                row[j] * M + row[k] * B,
                row[other_axis] * M + row[k] * C,
                G * G * M - row[k] * A,
            )
        if poly:
            return None
    return cuts


def tighten(faces, cuts, diagonals, rounds=3):
    """Outer halfplanes and the diameters in the short planar diagonal."""
    fs = [[z.copy() for z in f] for f in faces]
    changed = False

    def bound(f, i, j, a, b, h):
        nonlocal changed
        for k, t, other, v in ((i, a, j, b), (j, b, i, a)):
            rem = h - v * f[other][int(v < 0)]
            if t > 0:
                u = ceildiv(rem, t)
                if u < f[k][1]:
                    f[k][1] = u
                    changed = True
            else:
                lower = rem // t
                if lower > f[k][0]:
                    f[k][0] = lower
                    changed = True
            if f[k][0] > f[k][1]:
                return False
        return True

    for _ in range(rounds):
        changed = False
        for (i, j), edges, di in zip(PAIRS, cuts, diagonals):
            for f in fs:
                for a, b, h in edges:
                    if not bound(f, i, j, a, b, h):
                        return None
            if di is None:
                continue
            a, b, L = di
            low = max(a * f[i][int(a < 0)] + b * f[j][int(b < 0)] for f in fs)
            high = min(a * f[i][int(a > 0)] + b * f[j][int(b > 0)] for f in fs)
            for f in fs:
                if not bound(f, i, j, a, b, high + L) or not bound(
                    f, i, j, -a, -b, L - low
                ):
                    return None
        if not changed:
            break
    return fs


@lru_cache(None)
def simple_cuts(shape, code):
    span = shape[1]
    al, ah, bl, bh = shape[5]
    points = list(product((G - span, 0), repeat=2))
    points += list(product((G, span), (al, ah))) + list(product((bl, bh), (G, span)))
    converted = []
    for x, y in points:
        if code & 1:
            x, y = y, x
        converted.append((G - x if code & 4 else x, G - y if code & 2 else y))
    out = []
    for a, b in product(range(-4, 5), repeat=2):
        if not a * b or gcd(a, b) != 1:
            continue
        h = max(a * x + b * y for x, y in converted)
        if h < G * (max(0, a) + max(0, b)):
            out.append((a, b, h))
    return tuple(out)


def frame(lower, upper, target, models):
    """Recognize a lattice basis, then propagate the opposite coordinate widths."""
    r = int(F(target) * 1000)
    axis_hi = [100 * (r - lower[i]) for i in (1, 2, 0)]
    axis_lo = [max(100 * (r - upper[i]), int((F(target) - H) * G)) for i in (1, 2, 0)]
    if not any(
        w and w[2] > max(axis_hi[i], axis_hi[j]) for (i, j), w in zip(PAIRS, models)
    ):
        return None
    caps = [None] * 3
    recognized = [[False, False] for _ in PAIRS]
    for _ in range(7):
        changed = False
        for p, (i, j) in enumerate(PAIRS):
            w = models[p]
            if not w:
                continue
            for side, (a, b) in enumerate(((i, j), (j, i))):
                if recognized[p][side]:
                    continue
                gap = w[4][next(k for k, h in enumerate(CUTOFFS) if h >= axis_hi[a])]
                dual = axis_hi[a] * w[1] < 3 * G * G and (
                    gap == 10 * G or (caps[b] is not None and caps[b] < gap)
                )
                if axis_hi[a] < w[2] or dual:
                    recognized[p][side] = True
                    caps[b] = w[1] if caps[b] is None else min(caps[b], w[1])
                    changed = True
        if not changed:
            break
    if None in caps:
        return None
    used = [w if all(bits) else None for w, bits in zip(models, recognized)]
    return used, caps, axis_lo, axis_hi


def context(profile, ids):
    models, spans, lower, upper = profile
    windows = [w[0] if w else ((0, G),) * 4 for w in models]
    cuts = [simple_cuts(w, k) if w else () for w, k in zip(models, ids)]
    diagonals = [
        ((-1 if k & 4 else 1), (1 if k & 2 else -1), w[1]) if w else None
        for w, k in zip(models, ids)
    ]
    return face_boxes(windows, ids), cuts, diagonals


# CERTIFICATE_PAYLOAD
def verify():
    if not __debug__:
        raise RuntimeError("The certificate requires assertions to be enabled.")
    assert __debug__
    assert R == F(TARGET) and 3 * (H - 1) ** 2 > 4 and X**3 > 6
    cells, scalar_nodes, triples = scalar_cells()
    groups = {}
    for p in cells:
        groups.setdefault((p[2] // 10, p[1] // 16), []).append(p)
    assert len(groups) == len(PROOF_DATA)
    totals = dict(
        orientations=0,
        profile_nodes=0,
        shape_nodes=0,
        witness_nodes=0,
        exclusions=0,
        empty=0,
        cuts=0,
    )
    used = set()

    def verify_case(cells, ids, proof):
        totals["profile_nodes"] += 1
        if isinstance(proof, list):
            axis, cut, left, right = proof
            assert axis in range(3)
            A = [p for p in cells if p[axis] < cut]
            B = [p for p in cells if p[axis] >= cut]
            assert A and B
            verify_case(A, ids, left)
            verify_case(B, ids, right)
            return
        lo = [min(p[i] for p in cells) for i in range(3)]
        hi = [max(p[i] for p in cells) + 2 for i in range(3)]
        levels = [min(2150, level // 5 * 5) for level in lo]
        stream = iter(proof)

        def verify_witnesses(fs, cs, di, L, xlo, xhi, ch):
            totals["witness_nodes"] += 1
            fs = tighten(fs, cs, di)

            def skip_witness(token):
                if "A" <= token <= "L":
                    skip_witness(next(stream))
                    skip_witness(next(stream))
                else:
                    assert token == "!" or "a" <= token <= "m"

            if fs is None:
                skip_witness(ch)
                totals["empty"] += 1
                return
            if "A" <= ch <= "L":
                face, slot = divmod(ord(ch) - 65, 2)
                coord = (face // 2 + 1 + slot) % 3
                if fs[face][coord][1] - fs[face][coord][0] >= 2:
                    for child in split_boxes(fs, ord(ch) - 65):
                        verify_witnesses(child, cs, di, L, xlo, xhi, next(stream))
                    return
                skip_witness(next(stream))
                skip_witness(next(stream))
                ch = "!"
            assert ch == "!" or "a" <= ch <= "m"
            order = list(range(13))
            if ch != "!":
                i = ord(ch) - 97
                order.remove(i)
                order.insert(0, i)
            prepared = [lp_rows(fs, sign) for sign in SIGNS]
            for i in order:
                v = DIRS[i]
                tau = max(xlo[j] for j in range(3) if v[j])
                cuts = certificate(fs, v, tau, L, xhi, prepared)
                if cuts is not None:
                    totals["cuts"] += cuts
                    totals["exclusions"] += 1
                    return
            raise ValueError(f"unresolved witness for {ids}, {levels}, {lo}, {hi}")

        def shapes(masks):
            totals["shape_nodes"] += 1
            ch = next(stream)
            if ch in "012":
                k = int(ch)
                assert levels[k] >= 2010 and masks[k] in MASK_PARTS
                for m in MASK_PARTS[masks[k]]:
                    vals = masks.copy()
                    vals[k] = m
                    shapes(vals)
                return
            model = []
            for level, m in zip(levels, masks):
                if level >= 2010:
                    used.add(level)
                    model.append(sharp_window(level, m))
                else:
                    model.append(None)
            infeasible = any(
                level >= 2010 and w is None for level, w in zip(levels, model)
            )
            if ch == "Z":
                assert infeasible
                totals["empty"] += 1
                return
            assert not infeasible
            profile = frame(lo, hi, TARGET, model)
            assert profile is not None
            fs, cs, di = context(profile, ids)
            verify_witnesses(fs, cs, di, *profile[1:], ch)

        shapes([15, 15, 15])
        assert next(stream, None) is None

    for (_, cluster), row in zip(sorted(groups.items()), PROOF_DATA):
        assert len(row) == 64
        for ids, proof in zip(representatives(), row):
            totals["orientations"] += 1
            verify_case(cluster, ids, proof)
    assert F(63, 16) - R > 0 and F(3972, 1000) - R > 0
    A = F(215470053, 10**8)
    B = F(181712059, 10**8)
    assert 3 * (A - 1) ** 2 < 4 < 3 * (A + F(1, 10**8) - 1) ** 2
    assert B**3 < 6 < (B + F(1, 10**8)) ** 3
    shapes = sum(sharp_window(s)[3] for s in used)
    print(
        f"Flt(3) <= {R}; {scalar_nodes} scalar parameter boxes, {triples} ordered profile boxes, "
        f"{len(cells)} retained, {len(groups)} profile groups, {shapes} oriented triangle parameter boxes "
        f"at {len(used)} levels; {totals}"
    )
    return totals


MASK_PARTS = {15: (3, 12), 3: (1, 2), 12: (4, 8)}

TARGET = "3.910"
R = F(TARGET)
# Serialized proof choices. Every leaf is independently recomputed above.
PROOF_DATA = json.loads(
    zlib.decompress(
        base64.b85decode(
            "c-rk+%W~T~7W@|7br!O(E0tMBfDAamAEdm1pv6EW{(n2&2Ovc~Nhx9y*Vr~KzC;4&(cR~eKY#v{|M~JuOFOb`MwU3T"
            "jNO0pOUwJ0KW_o;v};4md8YMw$4?95Zl<-{Hg)%&f6M(h%(?Cw9olv?+xjXs4_(vFx7)!?=H0@EL3nM$Z`$%3<u`5n"
            "ur<u4acR@p?!oIdBdp%0eZ0=Uh3IwI_&r<LkZ5jaT4!wQX4A*{<JYybTSl~rdkg-#J&bq2+aUVq-9jeRTzJe{jsDGM"
            "mi51crFENnc76Ez@6kEWPrz}V6Obe4rON!(+2uDKUH16P{LzW$F0gFt=c0~cF&I&IygjpjQTMwh;D3W94bJSAa<tph"
            "O&T847)2B-X{3o$sYLGL!t(sIbXu9T)h%Z5{NyngTw{w3pS63-T*DcO$5))Q#@x9p<Z~k*&f2xB-7rp)jJ7>9qi$*X"
            "`E2T*y$@h<r&qZm_hYTRxY5d;%D!Y(+K{#zx6x)WSKc99x#~6Robz$MF!yUqyfD_qz*5KSW7fEK|Kt5*HaH&RQI6(e"
            "hOP%WYOq8kM%^7BnX5j;JF^uLow8xdm8ka7*@*NDRWDr0TEv$R4xj@*>@(NnV$9GL|E*P*thpZ2$>C7M@!>JpOFJew"
            "Z|Z!Ukl7lEy&3Fx4Y%y38I4|OZ~5HxxNzV<8<639A6o4&7&vT|UHez!t#~lUq7(#d<7BigPI;{!gInN~b>|ggu7giP"
            "IXD$_PrXtQcX2P`=IMBQE$7Ga_Fi-mtj)Js=Fv#Icreml`%Zk&{cj!P-U9o)o5D7i@~)}ZZzkBFIZ!wyB2Cl`&Ks<8"
            "E+U4!)7%jeE*0!@nsR9iiAd~vei~}TY>8TeSxdqe*vIFGV3(8JR?#(Yp*cdZ&4k>74QWn|k=kU0g#^ElQ_e)2fI&fD"
            "=c1p>FV9c^zI^%lgwJL7xul;=68R`T!ySlwggx4gUwVEipHJWF=ht$gQ@IUbYo7%X3n2Cv$+!fMy%HByp}Tc~OkVi;"
            "%k%Q(Wq5L~e5noaxs5U;_={f$-QvU4?^hTG0cI1|dlbfBn+vJ#QTV-^#J4)*Z^yGdo%O&Z@9(mS?QK1#K>G0-<*rK!"
            "ZreS)r>mqJE|PA$Pi06ZueQ!eX|v4=M1xpm-1;{gUpuOO9MPTz>J$>tC}j|c7Q-XnckL7#DG-e8)n-6d=N7s{`4*Ax"
            "5MS*<gstH5UJpHxVvl`rN+*w{*mwuQj*-SRdOg0=7?{RSay=ne7Y_@WnvEq1m*kB{6)sJsjeY5|m_QrtfHsoKKQv1h"
            "1n<h`O34_wv&klfg=Nen@~HU#?^2+2`Jd+^>U#Ppdtb_4fptQ#91#fqT7|U_^()U$g3}y^ZvkzoZ@>D0FPl(6ml!;}"
            "kw7vedD0yyYh3YK(EAM}`ffKkvX(Tz49d-cmN>41tO+#)Xh^R`QE+Tf6rv?mtZL#_#e&Qe6@|<E_4$?nxm#6aqk+^B"
            "|LCY_Db?Tt(Hg~nzN>I;G&ah~ZFHD4=r(i+KianvZz|MMrFXT=J*(r6dF`X>tEqCpNRbsS55>%O0J2MDLM-7zsxPPD"
            "pzkZLF>-brzu6s-^SW*BB<IZmIa87m25e8uk0j$&Xzn143uFwzD0J-U<0)jk7jx!F>P@BJF)Pne%Uz<~Tj}PJbT>x0"
            "i@%a^A9?>@sb-N>K-1XAYkMKDG>Zij^HluwuDOq1b7>3mSNGK}zyQkidR7%S(-k|fbJr<rP2;TQpok!26-mN=l_y4}"
            "ts!Qy<R!2Jj5UzK1fT;p0rzc;d4#Ko1;mj|LWUVuBt9Urjoh$S3w9Tuz$rK<Y1EBU3V>(W>@~UD_GAPXcgBH>N?|vd"
            "0S^&!wcAYgp>SZ<KWy~n`EMthieys72399TlyKnd8t57E<HXf4C;w4Ib#iC41{XQ>+?Uhk^F`RQXeYKLa;bk==Q<%t"
            "R{FI|jDVB7x)gA*$huyB{nAx_>D#QfWfaRg$K~L92UlAoYS_roNv+m?(Bsa12fU7_Q+}P;lh(o43)4h2GLYGx#SK>L"
            "!FBt_y3Lm-di?!M-+u3A`t93(K!;+ub{#|k`Jj8ryBw$-S8p^JXT6P&-7pW7?_oDXB>1tU-rHC2&C09xR})6JL8?WO"
            "&xf}-Roi2-s)(vXve%7j+M9riNh?sLV|`>G@>*>@3R@U$FRvAhBO0qy*Hv><adQ_x3sX!N-CpHW$U=lu$O$0b1xBd?"
            "_%t~V0bV2<z><(;0`<2OAQBMDy$H{p2rmk5q6Du3yu`Vp{9a42Sjg7MfaKHqTn|gD1qxd<c<d@QW{b4hRFUZv;HZAX"
            "H2J-g$IZ8k?_r$m2ErSKBOJ7qm@xTK759A)K(rZlys|tJyDqKi6#9f#yhTnolbhhpEK+*$fu!`IkX(EKDZQ9gO7DfB"
            "(kVg=dWu!{t_Unu25QK_cwJ~8i9d*=gew@eGr0gM;7kjgaCf&8y9gVG-FsEgrXZ~WS|>yDEiL^snQG#>TwVDP@0Wg<"
            "I^`Y^w(E@ngA-7ea7g5J?2y^SwskTTdFO?F?uETC&-QUOZwLo`wMW~n7A9J=(IGFz@xr>>iCt7eAb#9B#fl+B(=z8t"
            "rGX14#ldcrbJx4g+42C@fj2?Q1K4I?AOs8BgcyV*M@j<^SqS070HICbdTMFL3S$8>vc`+thQ~|cP-DfeYOH|m2619j"
            "c|)Wx7Wg2lRD0Tx(6WVkU$Z2mUaY$idh74mrW;C%6-Z#n;<uL+s32-V;ox01Vtm|^<M}|WDl?;bUTw3Lj$3WW*ivq="
            "v(-nUrXcXaA`Vpwms&S@&-=Z;EzB=Edo3*-W?+prN*oB$HD7V4;vRwlmIghg^2MSE;0x<Y!_G+KElc`CDh6rQGG<M3"
            "*EPUy5SN`&JX8Sf^r(eWOdXPm9$J-mbPR`FqV^SIj}o+bN-@i_RP)iM=PO9~XKk$QSe+%-=nco!f_)4<H9e}@`;=iV"
            "QiC*U0h5?;(TUh8VTMWnQ1u0+suit+let4$x3GjpK`*MLMpO9i^Qx8x*V`4ScWWTE1=%E&tjNG#Cz>A5$8_Ln3`}jr"
            "U($fLJe#{s{p}_)?XmhBd!e%yVj<70{B{ple$59^e$A}PulWGVuQ{vyDq3bmtpR)_lWH=3eT31mJ(%9%mtP4)P;mJe"
            "euBfC*WpbCl&K+y%J`sprO9Qx$nuqcEqO1iot$T-v!>$84|rbjT^F!ZelsqVI^KJz2dXh}I<OqfuUIe(WAU<Y)Eg{S"
            "F?fE#rc3#5<Ee&h+EcD?r*OR$mevEd2RjsPQy-uCw1u=G;m3m4KLDpNwlod-1r<BKx5COwy2nPCzi6EU_9wU!xnTx^"
            "o{yLEHdf^J&V(N}2-pPCpJ4s$tij#4<uRYIJP^!o<t$>l#sJq)2m>{0Ql5<Ju2^&(bfZ!`!tTu(ZU^C|ATKvER>|nP"
            "=+esUukuRJBwi<@>%!>qn9<4QY)JcfGnY4au!O16Qewrj16Um}c+@KUX?UJHVCyMNjgSe#%pJQFhPE(atPd!{L?2G!"
            "n&vFi=(8SK+{nd?E7i=k#pS~>Ts|jX!SP#I_jIJ6ocn0bU3>t}U7T28k7AlHEuh|Neb2RmV<x=vtpOAAD2}o6ldgW;"
            "`NE~8^$px+)o29SO6)6k6Oi_MesuC=Bi@B>o5|=V9c<A4p6xi-zNRhxYpr7Ij<_v+w|W1*&~<!MQqh~Vbp<)4U*Hud"
            "uT<*l&=6<Bx$4<HJF#^^eu5LFKzx;F6J`=KNe!vsQP?5Zr8?3dcvSNUiK_HGa$ThJp>BHIeIIY3=Ht697zOl9dE^bz"
            "W3%pAOIdk81p7nFlPyR5-ISMe#=XiAwd6$jwRS3`Ah(?=oSV7QOnANfO?W+gZQ+x#J{jvy#wyPSvarh)6<3>Of=%5E"
            "i?=Ge>Ab=YWks2+N3g`yr)er(dqQ&yUYw7WkAN3(rfk_g{Kd3CjTiUzR6g+{&Xfh42U;M_${8QQ0&!LgeB!_-4#b%("
            "@F#HKJ`3az5CeHu3w&n5|FZ?!&lvc$z^4UfwZP^BSOB%*`~Lt3*u0?"
        )
    )
)

if __name__ == "__main__":
    verify()
