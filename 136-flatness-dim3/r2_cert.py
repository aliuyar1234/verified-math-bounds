"""Exact verifier for R2_PROOF.md. All geometric predicates use rational arithmetic."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import lcm

R = F(63, 16)
H = F(2154701, 10**6)
X = F(1817121, 10**6)
ONE = F(1)
HALF = F(1, 2)
PAIRS = ((0, 1), (1, 2), (2, 0))


def d(m):
    return F(1, 4) + 3 * (m - HALF) ** 2


def section_bounds(sl, sh, ml, mh, max_x, dmax):
    """Return None for infeasibility, or a lower bound for the slab deficit."""
    peak = min(mh, max(ml, HALF + 1 / (6 * sl)))
    q = peak - sl * d(peak)
    if q < 0:
        return None
    if ml == HALF:
        return F(0)
    p = q / (sl * (2 * ml - 1))
    gap = 1 - mh - p
    if gap <= 0 or sl * min(2 * ml, 1 - p) <= max_x:
        return F(0)
    E = (3 * q + max(0, 1 - 3 * sl * (2 * ml - 1)) * p) / gap
    if E >= 1:
        return F(0)
    area = min(ONE, 3 * mh * sh / (4 * (1 - E)))
    c = min(ONE, sl * d(ml) / (mh + p))
    b = sl * min(2 * ml - 1, gap) / 2
    r = sl * ml / 2
    if not 0 <= b < r or dmax >= r:
        return F(0)
    loss = 1 - c + c * max(0, dmax - b) ** 2 / (2 * dmax * (r - b))
    return max(0, (2 - (R - sl)) * (1 - area - dmax * loss))


def scalar_visit(threshold, limit=44):
    a = R - H
    max_x = 6 / a**2
    stack = [(R - max_x, H, HALF, ONE, 0)]
    visited = 0
    while stack:
        l, h, j, k, n = stack.pop()
        visited += 1
        deficit = section_bounds(l, h, j, k, max_x, 2 - a)
        if deficit is None or a * a * (R - h - a) / 6 + deficit >= threshold:
            continue
        if n >= limit:
            raise ValueError(f"unresolved scalar box {(l, h, j, k)}")
        if (h - l) * 4 >= k - j:
            mid = (h + l) / 2
            stack.extend(((l, mid, j, k, n + 1), (mid, h, j, k, n + 1)))
        else:
            mid = (k + j) / 2
            stack.extend(((l, h, j, mid, n + 1), (l, h, mid, k, n + 1)))
    return visited


def hull(points):
    pts = sorted(set(points))

    def half(seq):
        chain = []
        for p in seq:
            while len(chain) >= 2:
                a, b = chain[-2:]
                if (b[0] - a[0]) * (p[1] - a[1]) > (b[1] - a[1]) * (p[0] - a[0]):
                    break
                chain.pop()
            chain.append(p)
        return chain

    if len(pts) <= 1:
        return pts
    return half(pts)[:-1] + half(reversed(pts))[:-1]


def clip(poly, k, b, sign):
    """Clip a polygon by sign*(p[k]-b) >= 0, retaining boundary points."""
    pts = []
    for p, q in zip(poly, poly[1:] + poly[:1]):
        u = sign * (p[k] - b)
        v = sign * (q[k] - b)
        if u >= 0:
            pts.append(p)
        if u * v < 0:
            pts.append(tuple((u * y - v * x) / (u - v) for x, y in zip(p, q)))
    return list(dict.fromkeys(pts))


def oriented_polygon(poly, code):
    out = []
    for x, y in poly:
        if code & 1:
            x, y = y, x
        out.append((1 - x if code & 4 else x, 1 - y if code & 2 else y))
    return out[::-1] if code.bit_count() % 2 else out


def planar_window(poly):
    """The unit-square intersection and its four boundary intervals."""
    for axis in (0, 1):
        poly = clip(clip(poly, axis, F(0), 1), axis, ONE, -1)
    limits = {}
    for axis, side in product(range(2), (F(0), ONE)):
        values = [p[1 - axis] for p in poly if p[axis] == side]
        if values:
            limits[axis, side] = min(values), max(values)
    return poly, limits


def face_sets(windows):
    faces = []
    for axis, side in product(range(3), (F(0), ONE)):
        j, k = (axis + 1) % 3, (axis + 2) % 3
        out = windows[j][0]
        bounds = (windows[axis][1].get((0, side)), windows[k][1].get((1, side)))
        if None in bounds:
            return []
        for dim, (lo, hi) in enumerate(bounds):
            out = clip(clip(out, dim, lo, 1), dim, hi, -1)
        if not out:
            return []
        rows = []
        for x, y in out:
            p = [side] * 3
            p[j], p[k] = x, y
            rows.append(tuple(p))
        faces.append(rows)
    return faces


def normals(faces, v, a, Ls, max_x, limit=16):
    # Round face vertices out to surrounding grid rectangles. Support ranges
    # are evaluated at integer normals on the dyadic faces of the unit cube.
    grid = 100000
    blocks = []
    for face in faces:
        blocks.append(
            [
                tuple(
                    (p.numerator * grid // p.denominator, -((-p.numerator * grid) // p.denominator))
                    for p in row
                )
                for row in face
            ]
        )

    @lru_cache(None)
    def supports(n):
        low = []
        high = []
        for face in blocks:
            lo = min(sum(t * q[int(t < 0)] for t, q in zip(n, p)) for p in face)
            hi = max(sum(t * q[int(t >= 0)] for t, q in zip(n, p)) for p in face)
            low.append(lo)
            high.append(hi)
        return low, high

    common = lcm(*(L.numerator for L in Ls))
    factors = [common * L.denominator // L.numerator for L in Ls]
    ratios = [a * common / (max_x * L) for L in Ls]
    denom = common * a.numerator

    @lru_cache(None)
    def threshold(n):
        pos = neg = 0
        for direction, coord, factor in zip(n, v, factors):
            z = direction * coord
            pos += z * (common if z >= 0 else factor)
            neg -= z * (common if z <= 0 else factor)
        return max(pos, neg)

    stack = [(i, -1, 1, -1, 1, 1, 0) for i in range(3)]
    visits = 0
    while stack:
        i, l, h, b, t, den, lev = stack.pop()
        visits += 1
        pts = []
        for u, w in product((l, h), (b, t)):
            n = [u, w]
            n.insert(i, den)
            n = tuple(n)
            pts.append((n, threshold(n)))
        ratio = ratios[i]
        if all(ratio.numerator * den > ratio.denominator * t for n, t in pts):
            continue
        # Same pair of witnesses must work throughout this rectangle.
        viable = set(product(range(6), repeat=2))
        for n, rhs in pts:
            lo, hi = supports(n)
            # Convert the threshold to an integer once at each corner.
            floor_bound = rhs * grid * a.denominator // denom
            viable = {(p, q) for p, q in viable if lo[p] - hi[q] > floor_bound}
            if not viable:
                break
        if viable:
            continue
        if lev >= limit:
            return None
        if h - l >= t - b:
            parts = ((2 * l, l + h, 2 * b, 2 * t), (l + h, 2 * h, 2 * b, 2 * t))
        else:
            parts = ((2 * l, 2 * h, 2 * b, b + t), (2 * l, 2 * h, b + t, 2 * t))
        stack.extend((i, *part, 2 * den, lev + 1) for part in parts)
    return visits


def envelope(s):
    """Cover the three possible normalized vertex rectangles over parameter bands."""
    G = 10000

    def up(q):
        return -((-q.numerator * G) // q.denominator)

    pts = []
    span = G
    for j in range(1000, 2000):
        l, h = F(j, 2000), F(j + 1, 2000)
        peak = min(h, max(l, HALF + 1 / (6 * s)))
        q = peak - s * d(peak)
        if q < 0:
            continue
        assert l > HALF
        pmax = q / (s * (2 * l - 1))
        assert s * min(2 * l, 1 - pmax) > 6 / (R - H) ** 2
        for b in range(12):
            p0, p1 = pmax * b / 12, pmax * (b + 1) / 12
            den = s * (d(l) + (2 * l - 1) * p0)
            L = up((h + p1) / den)
            if L < G:
                continue
            big = up((1 - l) / den)
            small = up((2 * h + p1 - 1) / den)
            e = L - G
            gap = max(e, min(2 * e, up((2 * h + p1) / den - 2)))
            pts.extend(((0, 0), (-e, 0), (0, -e), (-e, e - gap), (e - gap, -e)))
            pts.extend(product((G, L), (G - big, small)))
            pts.extend(product((G - small, big), (G, L)))
            span = max(span, L)
    assert pts
    return [(F(x, G), F(y, G)) for x, y in hull(pts)], F(span, G)


def representatives():
    # Flip x and y to put the first joint corner at (0,0), then z to put
    # the z-coordinate of the second joint corner at 0.
    return product((0, 1), (0, 1, 4, 5), range(8))


DIRS = tuple(v for v in product((-1, 0, 1), repeat=3) if next((x for x in v if x), 0) == 1)


def split_face(faces, axis, coord):
    face = faces[axis]
    side = axis // 2
    dims = ((side + 1) % 3, (side + 2) % 3)
    poly = [(p[dims[0]], p[dims[1]]) for p in face]
    k = dims.index(coord)
    vals = [p[k] for p in poly]
    mid = (max(vals) + min(vals)) / 2
    if max(vals) == min(vals):
        raise ValueError("degenerate witness split")
    for sign in (-1, 1):
        clipped = clip(poly, k, mid, sign)
        replacement = []
        for x, y in clipped:
            p = list(face[0])
            p[dims[0]], p[dims[1]] = x, y
            replacement.append(tuple(p))
        out = list(faces)
        out[axis] = replacement
        yield out


SPLIT_MID = F(2118, 1000)
PROFILES = (
    ((F(21203, 10000), SPLIT_MID, F(211, 100)), None),
    ((F(21251, 10000), F(21136, 10000), F(211, 100)), None),
    ((F(21245, 10000), F(21172, 10000), F(2104, 1000)), F(211, 100)),
    ((F(21275, 10000), F(21232, 10000), F(20953, 10000)), F(2104, 1000)),
)


def verify():
    a = R - H
    max_x = 6 / a**2
    assert 1 < H < R and 3 * (H - 1) ** 2 > 4 and 0 < X < R and X**3 > 6
    assert a * a > 3 and 2 < R - max_x and max_x < 2
    f = F(1207, 100000)
    boxes = scalar_visit(f)
    budget = 1 - a**3 / 6
    slope = a * a / 6
    totals = [0, 0, 0]
    assert PROFILES[0][1] is None and PROFILES[1][1] is None
    assert PROFILES[0][0][2] == PROFILES[1][0][2] == PROFILES[2][1]
    assert PROFILES[2][0][2] == PROFILES[3][1] < PROFILES[2][1]
    assert PROFILES[3][0][2] <= H - (budget - 2 * f) / slope
    for i, (levels, upper) in enumerate(PROFILES):
        first, mid, last = levels
        pen = f if upper is None else max(f, slope * (H - upper))
        lower_first = max(R - X, H - (budget - pen) / (2 * slope))
        lower_middle = max(H - (budget - f) / (2 * slope), H - (budget - f - pen) / slope)
        if i == 0:  # s2 >= SPLIT_MID
            lower_middle = max(lower_middle, SPLIT_MID)
        if i == 1:  # s2 <= SPLIT_MID, hence x2 and x3 >= R-SPLIT_MID
            lower_first = max(lower_first, R - 6 / (R - SPLIT_MID) ** 2)
        assert first <= lower_first and mid <= lower_middle
        result = geometry(levels, HINTS[i], a, max_x)
        totals = [x + y for x, y in zip(totals, result)]
    return boxes, *totals


def geometry(levels, table, a, max_x):
    env = [envelope(s) for s in levels]
    polys = [[planar_window(oriented_polygon(p, k)) for k in range(8)] for p, L in env]
    Ls = [min(env[i - 1][1], env[i][1]) for i in range(3)]
    result = [0, 0, 0]
    for ids in representatives():
        result[1] += 1
        faces = face_sets([P[k] for P, k in zip(polys, ids)])
        if not faces:
            continue
        hints = iter(table[ids])

        def solve(fs):
            result[2] += 1
            ch = next(hints)
            if "A" <= ch <= "L":
                axis, slot = divmod(ord(ch) - ord("A"), 2)
                coord = (axis // 2 + 1 + slot) % 3
                for part in split_face(fs, axis, coord):
                    solve(part)
            elif "a" <= ch <= "m":
                v = DIRS[ord(ch) - ord("a")]
                count = normals(fs, v, a, Ls, max_x, 30)
                if count is None:
                    raise ValueError(f"unresolved normal for {ids}, {v}")
                result[0] += count
            else:
                raise ValueError(f"invalid proof-tree symbol {ch!r}")

        solve(faces)
        if next(hints, None) is not None:
            raise ValueError("unused witness hints")
    return result


HINTS = (
    {
        (0, 0, 0): "Kim",
        (0, 0, 1): "m",
        (0, 0, 3): "Cdl",
        (0, 0, 6): "m",
        (0, 1, 0): "m",
        (0, 1, 1): "m",
        (0, 1, 3): "d",
        (0, 1, 4): "l",
        (0, 1, 6): "LcGcm",
        (0, 1, 7): "CcCImcm",
        (0, 4, 2): "k",
        (0, 4, 3): "KBakBaBak",
        (0, 4, 4): "k",
        (0, 4, 6): "Ljl",
        (1, 0, 0): "m",
        (1, 0, 1): "m",
        (1, 1, 0): "m",
        (1, 1, 1): "Lcm",
        (1, 1, 4): "Gld",
        (1, 1, 7): "m",
        (1, 4, 0): "Ejl",
        (1, 4, 1): "Hjb",
        (1, 4, 3): "CEaEakEak",
        (1, 4, 4): "LkHiHik",
        (1, 5, 3): "k",
        (1, 5, 4): "IiLDkIikFChkc",
        (1, 5, 5): "k",
        (1, 5, 7): "Ibl",
    },
    {
        (0, 0, 0): "m",
        (0, 0, 1): "m",
        (0, 0, 3): "Cdl",
        (0, 0, 6): "m",
        (0, 1, 0): "m",
        (0, 1, 1): "m",
        (0, 1, 3): "d",
        (0, 1, 4): "l",
        (0, 1, 6): "LcGLcmm",
        (0, 1, 7): "CcCImcm",
        (0, 4, 2): "k",
        (0, 4, 3): "BaChKkBak",
        (0, 4, 4): "k",
        (0, 4, 6): "j",
        (1, 0, 0): "m",
        (1, 0, 1): "m",
        (1, 1, 0): "m",
        (1, 1, 1): "Lcm",
        (1, 1, 4): "l",
        (1, 1, 7): "m",
        (1, 4, 0): "Ejl",
        (1, 4, 1): "Hjl",
        (1, 4, 3): "LEakEaEak",
        (1, 4, 4): "LkHiHik",
        (1, 5, 3): "k",
        (1, 5, 4): "IiDkIik",
        (1, 5, 5): "k",
        (1, 5, 7): "b",
    },
    {
        (0, 0, 0): "m",
        (0, 0, 1): "m",
        (0, 0, 3): "Cdl",
        (0, 0, 6): "m",
        (0, 1, 0): "m",
        (0, 1, 1): "m",
        (0, 1, 3): "d",
        (0, 1, 4): "l",
        (0, 1, 6): "Lcm",
        (0, 1, 7): "HcCcm",
        (0, 4, 2): "DkKkDki",
        (0, 4, 3): "BaHBBakkk",
        (0, 4, 4): "k",
        (0, 4, 6): "j",
        (0, 5, 5): "k",
        (1, 0, 0): "m",
        (1, 0, 1): "KLmKADDammmmm",
        (1, 1, 0): "m",
        (1, 1, 1): "DKamm",
        (1, 1, 4): "Gld",
        (1, 1, 7): "m",
        (1, 4, 0): "Ejl",
        (1, 4, 1): "Hjb",
        (1, 4, 3): "CKEaEakLbaEak",
        (1, 4, 4): "LHikHiHik",
        (1, 5, 3): "k",
        (1, 5, 4): "IiLkc",
        (1, 5, 5): "KkILBADkKDklCIbklkkDkak",
        (1, 5, 7): "b",
    },
    {
        (0, 0, 0): "m",
        (0, 0, 1): "m",
        (0, 0, 3): "Hdl",
        (0, 0, 6): "m",
        (0, 1, 0): "m",
        (0, 1, 1): "m",
        (0, 1, 3): "d",
        (0, 1, 4): "l",
        (0, 1, 6): "Gcm",
        (0, 1, 7): "Hcm",
        (0, 4, 1): "l",
        (0, 4, 2): "KDkDkiDki",
        (0, 4, 3): "BaCck",
        (0, 4, 4): "k",
        (0, 4, 6): "l",
        (0, 5, 2): "k",
        (0, 5, 5): "k",
        (1, 0, 0): "m",
        (1, 0, 1): "KKLmDDammmm",
        (1, 1, 0): "m",
        (1, 1, 1): "m",
        (1, 1, 4): "d",
        (1, 1, 7): "m",
        (1, 4, 0): "Ejl",
        (1, 4, 1): "Hjb",
        (1, 4, 3): "DLKkbaCDaiElk",
        (1, 4, 4): "LHiki",
        (1, 5, 3): "k",
        (1, 5, 4): "IiLkc",
        (1, 5, 5): "DKkKkLDkLCkDklaaKkCbl",
        (1, 5, 7): "b",
    },
)

if __name__ == "__main__":
    scalar, normal, orientations, witness = verify()
    old_planar = F(215470053, 10**8)
    old_cubic = F(181712059, 10**8)
    assert 3 * (old_planar - 1) ** 2 < 4 and old_cubic**3 < 6
    assert old_planar + old_cubic - R == F(3432112, 10**8)
    assert F(247777, 62500) - R == F(26932, 10**6)
    assert F(3972, 1000) - R == F(345, 10000)
    assert F(397182, 100000) - R == F(3432, 100000)
    m = F(589, 1000)
    s = m / d(m)
    x = F(79, 20) - s
    area = 3 * m * s / 4
    assert x**3 * (1 + 4 * F(1, 25) ** 3) < 6 * (1 - 3 * (2 - x) * (1 - area))
    print(
        f"Flt(3) <= {R}; {scalar} scalar boxes, {normal} normal boxes, "
        f"{orientations} orientations, {witness} witness-tree nodes"
    )
