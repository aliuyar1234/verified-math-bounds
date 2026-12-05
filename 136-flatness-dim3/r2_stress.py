"""Independent exact geometric fixtures for the rational flatness certificate."""

from fractions import Fraction as F
from itertools import combinations, product, permutations
from math import gcd
from pathlib import Path
from random import Random
import runpy

HERE = Path(__file__).resolve().parent
r1 = runpy.run_path(str(HERE / "r1_stress.py"))
cert = runpy.run_path(str(HERE / "r2_cert.py"))
dot, cross, sub, mul, hull, area, polar2, edges = (
    r1[k] for k in ("dot", "cross", "sub", "mul", "hull", "area", "polar2", "edges")
)
rng = Random(13602)
one = F(1)
axes = [tuple(one * int(i == j) for i in range(3)) for j in range(3)]


def det3(a, b, c):
    return dot(a, cross(b, c))


def rank_rises(dirs, v):
    if not dirs:
        return any(v)
    if len(dirs) == 1:
        return any(cross(dirs[0], v))
    return det3(*dirs, v) != 0


def successive(K, expected=None):
    """Enumerate the complete sublevel through a known independent triple."""
    K = [tuple(x if isinstance(x, r1["Quadratic"]) else F(x) for x in p) for p in K]
    D = list(r1["differences"](K))
    polar = []
    vol = F(0)
    for n in r1["normals_of_difference"](K):
        v = r1["facet_contribution"](D, n)
        if v:
            vol += v
            polar.append(mul(one / max(dot(n, p) for p in D), n))
    w, _ = r1["shortest"](D, polar)
    if expected is not None:
        assert w == expected
    cap = max(max(dot(p, e) for p in polar) for e in axes)
    enum = r1["integers_in_box"]([mul(cap, p) for p in D])
    ordered = sorted(
        (max(dot(p, v) for p in polar), v) for v in enum if next((k for k in v if k), 0) > 0
    )
    lam = []
    dirs = []
    for gauge, v in ordered:
        if gauge > cap:
            break
        if rank_rises(dirs, v):
            assert gcd(*v) == 1
            dirs.append(v)
            lam.append(gauge)
            if len(dirs) == 3:
                break
    assert len(lam) == 3 and lam[0] * lam[1] * lam[2] * vol <= 8
    vn = {mul(one / abs(next(t for t in p if t)), p) for p in D if any(p)}
    vp = sum(r1["facet_contribution"](polar, n) for n in vn)
    assert w**3 * lam[0] * lam[1] * lam[2] <= 6 * w**3 * vp / 8 <= 6
    for v, l in zip(dirs, lam):
        if l >= 1:
            continue
        rows = r1["adapted"](v)
        center = r1["max_chord_projection"](K, v, l, polar)
        P = hull([(dot(rows[0], q), dot(rows[1], q)) for q in K])
        T = hull([tuple((1 - l) * x + l * y for x, y in zip(p, center)) for p in P])
        _, _, _, width, _ = r1["planar"](T)
        assert r1["hollow2"](T) and width >= w * (1 - l)
    return w, lam


def chord(P, y):
    cuts = []
    for a, b in edges(P):
        if a[0] == y:
            cuts.append(a[1])
        if (a[0] - y) * (b[0] - y) < 0:
            z = (y - a[0]) / (b[0] - a[0])
            cuts.append(a[1] + z * (b[1] - a[1]))
    return max(cuts) - min(cuts) if cuts else F(0)


def mean_chord(P, d):
    knots = sorted({F(0), d} | {p[0] for p in P if 0 < p[0] < d})
    return sum((b - a) * (chord(P, a) + chord(P, b)) / 2 for a, b in zip(knots, knots[1:])) / d


def planar_checks(count):
    verified = 0
    positive = 0
    qedges = ((1, 0), (0, 1), (-1, 1))
    for sample in range(count):
        t = tuple(F(rng.randint(553, 607), 1000) for _ in range(3))
        if sample % 4 == 0:
            t = tuple(F(5775 + rng.randint(-6, 6), 10000) for _ in range(3))
        M = r1["contacts"](t)
        D = hull(r1["differences"](M))
        dual = polar2(D)
        m = min(t)
        p = sum(t) - 3 * m
        disc = t[0] * t[1] * t[2] + (1 - t[0]) * (1 - t[1]) * (1 - t[2])
        s = m / disc - F(rng.randint(0, 8), 1000)
        if s <= 2:
            continue
        for e in product(range(-4, 5), repeat=2):
            if e == (0, 0):
                continue
            val = max(dot(e, z) for z in dual)
            if e in qedges or tuple(-z for z in e) in qedges:
                assert val in t
            else:
                assert val >= min(2 * m, 1 - (max(t) - m))
        A, B = rng.sample(qedges, 2)
        A = mul(rng.choice((-1, 1)), A)
        B = mul(rng.choice((-1, 1)), B)
        assert abs(r1["det"](A, B)) == 1
        H = hull([mul(s / 2, (dot(z, A), dot(z, B))) for z in dual])
        c = chord(H, F(0))
        assert c in [s * disc / z for z in t]
        b = s * min(2 * m - 1, 1 - max(t)) / 2
        radius = max(x for x, y in H)
        assert radius >= s * m / 2 and chord(H, b) == c
        cap = F(rng.randint(180, 235), 1000)
        for u in [cap, F(0), b] + [abs(x) for x, y in H]:
            if u <= radius:
                assert chord(H, u) >= c * (1 - max(0, u - b) / (radius - b))
        dmax = F(235, 1000)
        r = s * m / 2
        loss = 1 - c + c * max(0, dmax - b) ** 2 / (2 * dmax * (r - b))
        assert 1 - mean_chord(H, cap) <= loss
        dstar = 2 - (cert["R"] - cert["H"])
        vmax = 6 / (cert["R"] - cert["H"]) ** 2
        certified = cert["section_bounds"](s, s, m, m, vmax, dstar)
        if certified and certified > 0:
            # T is a strict, wide subtriangle of M. Integrate both orthogonal
            # chord profiles independently of the plateau estimate.
            shrink = (1 + s * disc / m) / 2
            actual_area = (s / shrink) ** 2 * area(dual) / 4
            deficits = []
            for e, f in permutations(qedges, 2):
                J = hull([mul(s / 2, (dot(z, e), dot(z, f))) for z in dual])
                deficits.append(1 - mean_chord(J, dstar))
            assert certified <= (2 - (cert["R"] - s)) * (1 - actual_area - dstar * max(deficits))
            positive += 1
        # Independently solve the six possible contact-edge basis changes;
        # evaluate all lifts of the two short axes in a skew 3D lattice basis.
        lift1 = (A[0], A[1], rng.randrange(-5, 6))
        lift2 = (B[0], B[1], rng.randrange(-5, 6))
        assert abs(det3(lift1, lift2, (0, 0, 1))) == 1
        for i, j in product(range(-2, 3), repeat=2):
            if abs(r1["det"]((i, j), A)) > 1:
                assert max(dot((i, j), z) for z in dual) >= min(2 * m, 1 - p)
        verified += 1
    assert verified >= count // 2 and positive >= count // 8
    return verified


def vertices(planes):
    vs = set()
    for (a, A), (b, B), (c, C) in combinations(planes, 3):
        div = det3(a, b, c)
        if not div:
            continue
        u, v, w = cross(b, c), cross(c, a), cross(a, b)
        q = tuple((A * x + B * y + C * z) / div for x, y, z in zip(u, v, w))
        if all(dot(n, q) <= h for n, h in planes):
            vs.add(q)
    return list(vs)


def volume(planes):
    points = vertices(planes)
    if len(points) < 4:
        return F(0)
    result = F(0)
    # All fixtures contain zero, so sum facet pyramids over distinct planes.
    for n, h in set(planes):
        face = [p for p in points if dot(n, p) == h]
        if len(face) < 3:
            continue
        i = next(i for i in range(3) if n[i])
        xy = hull([r1["projected"](p, i) for p in face])
        result += area(xy) * h / (3 * abs(n[i]))
    return result


def packing(U, planes):
    return not any(
        any(v) and all(dot(n, v) < 2 * h for n, h in planes)
        for v in r1["integers_in_box"]([mul(2, p) for p in U])
    )


def planar_section(Uplanes, axis):
    ns = [(r1["projected"](n, axis), h) for n, h in Uplanes]
    pts = []
    for (a, A), (b, B) in combinations(ns, 2):
        d = r1["det"](a, b)
        if d:
            p = ((A * b[1] - B * a[1]) / d, (B * a[0] - A * b[0]) / d)
            if all(dot(n, p) <= h for n, h in ns):
                pts.append(p)
    return hull(pts)


def slab_checks(count):
    # Cyclic rational shears of a cube, plus contractions. Check packing by
    # actual lattice enumeration; calculate every overlap by exact clipping.
    good = 0
    full = 0
    for fixture in range(count):
        t = [F(rng.randint(25, 60), 100) for _ in range(3)]
        shrink = F(rng.randint(91, 99), 100)
        if fixture == 0:
            t = [F(3, 5)] * 3
            shrink = F(99, 100)
        planes = []
        for i, z in enumerate(t):
            n = list(axes[i])
            n[(i + 1) % 3] = z
            planes.extend((mul(sign, n), shrink / 2) for sign in (-1, 1))
        U = vertices(planes)
        if not packing(U, planes):
            continue
        x = [2 * max(p[i] for p in U) for i in range(3)]
        assert all(1 < z < 2 for z in x)
        # Smaller slabs are also single-layer and keep doubled slices within
        # all transverse radii of the central sections.
        ds = [min(2 - y, F(rng.randrange(162, 226), 1000)) for y in x]
        Q = [planar_section(planes, i) for i in range(3)]
        actual = [2 - y for y in x]
        if fixture % 2 == 0 and all(
            actual[j] < max(p[[d for d in range(3) if d != i].index(j)] for p in Q[i])
            for i, j in permutations(range(3), 2)
        ):
            ds = actual
            full += 1
        empty = {}
        for size in (1, 2, 3):
            for I in combinations(range(3), size):
                slabvol = one
                box = list(planes)
                for i in I:
                    slabvol *= ds[i]
                    box.extend((mul(z, axes[i]), ds[i] / 2) for z in (-1, 1))
                empty[I] = slabvol - volume(box)
                assert empty[I] >= 0
        for i in range(3):
            assert empty[i,] >= ds[i] * (1 - area(Q[i]))
        for i, j in combinations(range(3), 2):
            k = 3 - i - j

            def profile(face, y):
                a = [d for d in range(3) if d != face]
                return hull([(p[a.index(y)], p[a.index(k)]) for p in Q[face]])

            A, B = profile(i, j), profile(j, i)
            assert max(p[0] for p in A) > ds[j] and max(p[0] for p in B) > ds[i]
            upper = ds[i] * ds[j] * (1 - (mean_chord(A, ds[j]) + mean_chord(B, ds[i])) / 2)
            assert empty[i, j] <= upper
        union = (
            sum(empty[i,] for i in range(3))
            - sum(empty[I] for I in combinations(range(3), 2))
            + empty[0, 1, 2]
        )
        assert 0 <= union <= 1 - volume(planes)
        good += 1
    assert good >= count // 2 and full > 0
    return good, full


def inside(poly, p):
    return all(r1["det"](sub(b, a), sub(p, a)) >= 0 for a, b in edges(poly))


def envelope_checks():
    checked = 0
    for level in sorted({s for pr, _ in cert["PROFILES"] for s in pr}):
        outer, L = cert["envelope"](level)
        hits = 0
        while hits < 24:
            t = tuple(F(rng.randint(540, 615), 1000) for _ in range(3))
            D = t[0] * t[1] * t[2] + (1 - t[0]) * (1 - t[1]) * (1 - t[2])
            top = min(t) / D
            if top < level:
                continue
            s = level + (top - level) * F(rng.randrange(9), 8)
            M = r1["contacts"](t)
            # q0 is the joint lower corner in (f0,-f1).
            pts = [((1 - x - y) / s, -x / s) for x, y in M]
            lo = [min(p[i] for p in pts) for i in range(2)]
            spans = [max(p[i] for p in pts) - lo[i] for i in range(2)]
            W = [1 + (v - 1) * F(rng.randrange(9), 8) for v in spans]
            offset = [(v - w) * F(rng.randrange(9), 8) for v, w in zip(spans, W)]
            assert all(1 <= w <= L for w in W)
            inner = [tuple((v - l - b) / w for v, l, b, w in zip(p, lo, offset, W)) for p in pts]
            assert all(inside(outer, p) for p in inner)
            hits += 1
        checked += hits
    return checked


def coupling_checks():
    # Intersect three actual oriented triangles, independently enumerate the
    # resulting solid, then compute gauges directly from its difference facets.
    ids_list = [(0, 0, 1), (0, 4, 6)]
    total = 0
    for num in range(8):
        t = F(rng.randrange(573, 583), 1000)
        u = (2 * t - 1) / t
        tri = [(F(0), F(0)), (one, u), (1 - u, one)]
        ids = ids_list[num % 2]
        polys = [cert["oriented_polygon"](tri, k) for k in ids]
        planes = []
        for (i, j), P in zip(cert["PAIRS"], polys):
            for A, B in edges(P):
                n = [F(0)] * 3
                n[i], n[j] = B[1] - A[1], A[0] - B[0]
                planes.append((tuple(n), n[i] * A[0] + n[j] * A[1]))
        K = vertices(planes)
        assert all(min(p[i] for p in K) == 0 and max(p[i] for p in K) == 1 for i in range(3))
        faces = cert["face_sets"]([cert["planar_window"](P) for P in polys])
        assert len(faces) == 6
        for idx, Fset in enumerate(faces):
            P = hull([r1["projected"](p, idx // 2) for p in K if p[idx // 2] == idx % 2])
            assert set(P) == set(hull([r1["projected"](p, idx // 2) for p in Fset]))
        W = [1 + F(rng.randrange(1, 20), 1000) for i in range(3)]
        physical = [tuple(y * span for y, span in zip(p, W)) for p in K]
        chords = list(r1["differences"](physical))
        normals = r1["normals_of_difference"](physical)

        def gauge(v):
            return max(dot(n, v) / max(dot(n, p) for p in chords) for n in normals)

        mx = 6 / (cert["R"] - cert["H"]) ** 2
        if max(map(gauge, axes)) > mx:
            continue
        v = (1, 1, 1) if ids == ids_list[0] else (1, 0, 1)
        assert (
            cert["normals"](faces, v, cert["R"] - cert["H"], [F(102, 100)] * 3, mx, 20) is not None
        )
        assert gauge(v) < cert["R"] - cert["H"]
        if ids == ids_list[1]:
            wrong = (1, 0, -1)
            assert gauge(wrong) > cert["R"] - cert["H"]
            assert (
                cert["normals"](faces, wrong, cert["R"] - cert["H"], [F(102, 100)] * 3, mx, 10)
                is None
            )
        total += 1
    assert total >= 4
    return total


def negatives():
    orbit = set()
    for codes in cert["representatives"]():
        for flip in product(range(2), repeat=3):
            orbit.add(
                tuple(
                    code ^ (4 * flip[i]) ^ (2 * flip[j])
                    for code, (i, j) in zip(codes, cert["PAIRS"])
                )
            )
    assert orbit == set(product(range(8), repeat=3))
    # A non-edge really can have gauge below one. This rejects the tempting
    # stronger, spread-free non-edge bound from the symmetric triangle.
    saw = False
    for t in [(F(56, 100), F(57, 100), F(60, 100)), (F(55, 100), F(59, 100), F(58, 100))]:
        Q = polar2(hull(r1["differences"](r1["contacts"](t))))
        for e in [(1, 1), (2, -1), (1, -2)]:
            if max(dot(e, z) for z in Q) < 1:
                saw = True
    assert saw
    assert abs(det3((1, 1, 0), (1, 0, 1), (0, 1, 1))) == 2
    # Exact initialized fixtures for the certificate's geometric decision.
    cube = list(product((F(0), one), repeat=3))
    faces = [[p for p in cube if p[i] == k] for i, k in product(range(3), range(2))]
    assert cert["normals"](faces, (1, 0, 0), one, [one] * 3, one, 4) is None
    assert cert["normals"](faces, (1, 0, 0), F(2), [one] * 3, one, 4) is not None
    try:
        cert["scalar_visit"](F(1, 20), limit=12)
    except ValueError:
        pass
    else:
        raise AssertionError("impossible scalar lower bound accepted")
    original = cert["verify"].__globals__["X"]
    try:
        cert["verify"].__globals__["X"] = F(9, 5)
        try:
            cert["verify"]()
        except AssertionError:
            pass
        else:
            raise AssertionError("inward cubic-root bracket accepted")
    finally:
        cert["verify"].__globals__["X"] = original
    # A strict reversal of the central polar inclusion fails on concentric dilates.
    Q = polar2(hull(r1["differences"](r1["contacts"]((F(29, 50),) * 3))))
    assert area(hull([mul(F(100, 99), p) for p in Q])) > area(Q)


def main():
    negatives()
    root = r1["Quadratic"](0, 1, 2)
    K = r1["fcc_tetra"](root)
    assert r1["test_solid"](K, 2 + root)[0] == 2 + root
    successive(K, 2 + root)
    for K in [list(product((0, 1), repeat=3)), [(0, 0, 0), (3, 0, 0), (0, 3, 0), (0, 0, 3)]]:
        successive(K)
    for _ in range(18):
        t = tuple(F(rng.randint(54, 63), 100) for _ in range(3))
        M = r1["contacts"](t)
        height = F(rng.randint(16, 45), 10)
        K = [(*p, 0) for p in M] + [(sum(p[0] for p in M) / 3, sum(p[1] for p in M) / 3, height)]
        successive(K)
    n = planar_checks(160)
    packs, full = slab_checks(18)
    en = envelope_checks()
    cou = coupling_checks()
    print(
        f"Codenotti-Santos in Q(sqrt(2)), 20 further 3D minima fixtures, {n} planar cases, {packs} exact torus integrations ({full} at full thickness), {en} normalized envelopes, {cou} reconstructed solids; corruption controls passed"
    )


if __name__ == "__main__":
    main()
