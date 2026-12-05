"""Independent exact tests for the third-round parameters and rank thresholds."""

from fractions import Fraction as F
from itertools import product
from pathlib import Path
from random import Random
import runpy
from math import gcd

HERE = Path(__file__).resolve().parent
geom = runpy.run_path(str(HERE / "r2_stress.py"))
old = geom["r1"]
cert = runpy.run_path(str(HERE / "r3_cert.py"))
dot, cross, sub, mul = (old[k] for k in ("dot", "cross", "sub", "mul"))
rng = Random(13603)


def rank_fixture(K):
    K = [tuple(map(F, p)) for p in K]
    D = list(old["differences"](K))
    polar = [
        mul(1 / max(dot(n, p) for p in D), n)
        for n in old["normals_of_difference"](K)
        if old["facet_contribution"](D, n)
    ]

    def gauge(v):
        return max(dot(v, q) for q in polar)

    axes = geom["axes"]
    cap = max(map(gauge, axes))
    vs = sorted(
        (gauge(v), v)
        for v in old["integers_in_box"]([mul(cap, p) for p in D])
        if any(v)
    )
    dirs = []
    xs = []
    for val, v in vs:
        if geom["rank_rises"](dirs, v):
            xs.append(val)
            dirs.append(v)
            if len(xs) == 3:
                break
    assert len(dirs) == 3
    # In a potentially non-unimodular frame this still checks integral
    # combinations. Completeness through cap was proved by bounding cap*D.
    n = 0
    for v in product(range(-2, 3), repeat=3):
        if not any(v):
            continue
        real = tuple(
            sum(v[i] * dirs[(1, 2, 0)[i]][j] for i in range(3)) for j in range(3)
        )
        ix = 2 if v[1] else 1 if v[0] else 0
        assert gauge(real) >= xs[ix]
        n += 1
    return n, xs


def corruption(f):
    try:
        f()
    except (ValueError, AssertionError):
        return
    raise AssertionError("deliberately false claim survived")


def planar_fixtures():
    G = cert["G"]
    checked = 0
    levels = (2030, 2080, 2110, 2140)
    for level in levels:
        W = cert["sharp_window"](level)
        done = 0
        while done < 15:
            m = F(rng.randint(535, 620), 1000)
            t = tuple(m + F(rng.randint(0, 20), 1000) for _ in range(3))
            D = t[0] * t[1] * t[2] + (1 - t[0]) * (1 - t[1]) * (1 - t[2])
            top = min(t) / D
            if top < F(level, 1000):
                continue
            s = F(level, 1000) + (top - F(level, 1000)) * F(rng.randrange(5), 5)
            M = old["contacts"](t)
            tri = [((1 - x - y) / s, -x / s) for x, y in M]
            offset = [min(p[i] for p in tri) for i in range(2)]
            tri = old["hull"]([tuple(p[i] - offset[i] for i in range(2)) for p in tri])
            spans = [max(p[i] for p in tri) for i in range(2)]
            physical = tri
            for i, sp in enumerate(spans):
                left = (sp - 1) * F(rng.randrange(10), 24)
                upper = sp - (sp - 1) * F(rng.randrange(10), 24)
                physical = cert_clip(physical, i, left, upper)
            if len(physical) < 3:
                continue
            lo = [min(p[i] for p in physical) for i in range(2)]
            d = [max(p[i] for p in physical) - lo[i] for i in range(2)]
            diagonal = [x - y for x, y in physical]
            if min(*d, max(diagonal) - min(diagonal)) < 1:
                continue
            normalized = [
                tuple((p[i] - lo[i]) / d[i] for i in range(2)) for p in physical
            ]
            m0 = min(t) * G
            idx = next(
                i
                for i in range(4)
                if cert["M_BANDS"][i] <= m0 <= cert["M_BANDS"][i + 1]
            )
            shape = cert["sharp_window"](level, 1 << idx)
            for w in (W, shape):
                assert w is not None and max(*d, max(diagonal) - min(diagonal)) <= F(
                    w[1], G
                )
                for axis, side in product(range(2), range(2)):
                    vs = [p[1 - axis] for p in normalized if p[axis] == side]
                    a, b = w[0][2 * axis + side]
                    assert F(a, G) <= min(vs) <= max(vs) <= F(b, G)
                for code in range(8):
                    P = geom["cert"]["oriented_polygon"](normalized, code)
                    assert all(
                        a * x + b * y <= F(upper, G)
                        for a, b, upper in cert["simple_cuts"](w, code)
                        for x, y in P
                    )
                polar = old["polar2"](old["hull"](old["differences"](tri)))
                for a, b in product(range(-2, 3), repeat=2):
                    if (a, b) in (
                        (0, 0),
                        (1, 0),
                        (-1, 0),
                        (0, 1),
                        (0, -1),
                        (1, 1),
                        (-1, -1),
                    ):
                        continue
                    eu = max(dot((a, b), p) for p in polar)
                    assert eu >= F(w[2], G)
                    if gcd(a, b) != 1 or max(abs(a), abs(b), abs(a - b)) > 2:
                        continue
                    width = max(-b * x + a * y for x, y in physical) - min(
                        -b * x + a * y for x, y in physical
                    )
                    for upper, g in zip(cert["CUTOFFS"], w[4]):
                        if eu <= F(upper, G):
                            assert width >= F(g, G)
                checked += 1
            done += 1
    return checked


def cert_clip(poly, axis, lower, upper):
    for sign, value in ((1, lower), (-1, upper)):
        pts = []
        for p, q in old["edges"](poly):
            a = sign * (p[axis] - value)
            b = sign * (q[axis] - value)
            if a >= 0:
                pts.append(p)
            if (a < 0 < b) or (b < 0 < a):
                z = a / (a - b)
                pts.append(tuple(x + z * (y - x) for x, y in zip(p, q)))
        poly = old["hull"](pts)
    return poly


def solid_reconstruction():
    G = cert["G"]
    passed = 0
    for sample in range(4):
        t = F(574 + sample, 1000)
        u = (2 * t - 1) / t
        tri = [(F(0), F(0)), (F(1), u), (1 - u, F(1))]
        ids = (0, 0, 1) if sample % 2 == 0 else (0, 4, 6)
        H = []
        for (i, j), k in zip(cert["PAIRS"], ids):
            P = geom["cert"]["oriented_polygon"](tri, k)
            for a, b in old["edges"](P):
                n = [F(0)] * 3
                n[i], n[j] = b[1] - a[1], a[0] - b[0]
                H.append((tuple(n), n[i] * a[0] + n[j] * a[1]))
        K = geom["vertices"](H)
        spans = [F(100 + i + sample, 100) for i in (0, 1, 2)]
        physical = [tuple(w * p for w, p in zip(spans, v)) for v in K]
        chords = old["differences"](physical)
        pol = [
            mul(1 / max(dot(n, p) for p in chords), n)
            for n in old["normals_of_difference"](physical)
        ]

        def gauge(v):
            return max(dot(v, n) for n in pol)

        faces = []
        for i, k in product(range(3), range(2)):
            face = [p for p in K if p[i] == k]
            assert face
            faces.append(
                [
                    [
                        int(G * min(p[j] for p in face)),
                        ceil_fraction(G * max(p[j] for p in face)),
                    ]
                    for j in range(3)
                ]
            )
        hi = [ceil_fraction(G * gauge(e)) for e in geom["axes"]]
        L = [ceil_fraction(w * G) for w in spans]
        rawrows = [cert["lp_rows"](faces, s) for s in cert["SIGNS"]]
        for v in cert["DIRS"]:
            g = gauge(v)
            for target in (F(7, 4), F(19, 10), g - F(1, 1000)):
                result = cert["certificate"](faces, v, int(target * G), L, hi, rawrows)
                if result is not None:
                    assert g < F(int(target * G), G)
                    passed += 1
        assert rank_fixture(physical)[0] == 124
    assert passed > 0
    return passed


def ceil_fraction(x):
    return -((-x.numerator) // x.denominator)


def projection_controls():
    g = cert["G"]
    cube = [[[0, g] for _ in range(3)] for i in range(6)]
    for i, f in enumerate(cube):
        f[i // 2] = [g * (i % 2)] * 2
    v = (1, 0, 0)
    assert cert["certificate"](cube, v, g, [g] * 3, [g] * 3) is None
    assert cert["certificate"](cube, v, 2 * g, [g] * 3, [g] * 3) is not None

    def false_strict():
        assert cert["certificate"](cube, v, g, [g] * 3, [g] * 3) is not None

    corruption(false_strict)
    codes = {
        tuple(k ^ (4 * t[i]) ^ (2 * t[j]) for k, (i, j) in zip(ks, cert["PAIRS"]))
        for ks in cert["representatives"]()
        for t in product(range(2), repeat=3)
    }
    assert codes == set(product(range(8), repeat=3))

    def bad_orbit():
        assert len({k for k in codes if k[0] != 7}) == 512

    corruption(bad_orbit)


def scalar_geometry():
    R = cert["R"]
    a = R - cert["H"]
    dmax = 2 - a
    mx = 6 / a**2
    checks = positive = 0
    for _ in range(54):
        t = tuple(F(rng.randint(559, 600), 1000) for _ in range(3))
        D = t[0] * t[1] * t[2] + (1 - t[0]) * (1 - t[1]) * (1 - t[2])
        m = min(t)
        s = m / D - F(rng.randrange(4), 1000)
        if s <= 2:
            continue
        penalties = cert["slab"](s, s, m, m, mx, dmax)
        assert penalties is not None
        M = old["contacts"](t)
        P = old["polar2"](old["hull"](old["differences"](M)))
        shrink = (1 + s * D / m) / 2
        A = (s / shrink) ** 2 * old["area"](P) / 4
        d = 2 - (R - s)
        upper_loss = 0
        edgewise = ((1, 0), (0, 1), (-1, 1))
        for e in edgewise:
            for f in edgewise:
                if e == f:
                    continue
                J = old["hull"]([mul(s / 2, (dot(z, e), dot(z, f))) for z in P])
                upper_loss = max(upper_loss, 1 - geom["mean_chord"](J, dmax))
        for k, b in enumerate(penalties):
            assert b <= max(0, d * (1 - A - k * dmax * upper_loss / 2))
        checks += 1
        positive += penalties[0] > 0
    assert checks and positive
    return checks, positive


def outward_controls():
    g = cert["verify"].__globals__
    H = g["H"]
    try:
        g["H"] = F(2154, 1000)
        corruption(cert["verify"])
    finally:
        g["H"] = H
    transcript = g["PROOF_DATA"]
    try:
        g["PROOF_DATA"] = transcript[:-1]
        corruption(cert["verify"])
    finally:
        g["PROOF_DATA"] = transcript
    # Compare one-point and segment cuts against exact set intersections.
    sq = [(0, 0, 1), (1, 0, 1), (1, 1, 1), (0, 1, 1)]
    line = cert["cut"](sq, 1, 0, 0)
    assert {(F(x, z), F(y, z)) for x, y, z in line} == {(0, 0), (0, 1)}
    assert cert["cut"](line, 0, 1, 0) == [(0, 0, 1)]
    assert not cert["cut"](line, 0, 1, -1)
    # In grid units these two halfplanes force the real coordinate x=5/2.
    faces = [[[0, 5], [0, 0], [0, 0]] for _ in range(6)]
    halves = (((2, 1, 5), (-2, -1, -5)), (), ())
    tight = cert["tighten"](faces, halves, (None,) * 3)
    assert tight is not None
    assert all(f[0] == [2, 3] for f in tight)

    def inward_round():
        # A non-integral endpoint sits strictly outside its downward rounding.
        q = F(100001, 300000)
        assert q <= F(q.numerator * cert["G"] // q.denominator, cert["G"])

    corruption(inward_round)


def main():
    assert __debug__
    root = old["Quadratic"](0, 1, 2)
    K = old["fcc_tetra"](root)
    assert old["test_solid"](K, 2 + root)[0] == 2 + root
    geom["successive"](K, 2 + root)
    n = 0
    for sample in range(12):
        t = tuple(F(rng.randint(53, 63), 100) for _ in range(3))
        M = old["contacts"](t)
        K = [(*p, 0) for p in M] + [
            (
                sum(p[0] for p in M) / 3,
                sum(p[1] for p in M) / 3,
                F(rng.randrange(16, 54), 10),
            )
        ]
        geom["successive"](K)
        n += rank_fixture(K)[0]
    # The gauge of each box axis is its reciprocal physical span.
    lengths = (F(3), F(2), F(5))
    Q = [tuple(v * h for v, h in zip(p, lengths)) for p in product(range(2), repeat=3)]
    _, xs = rank_fixture(Q)
    assert xs == [F(1, 5), F(1, 3), F(1, 2)]

    def wrong():
        assert F(1, 3) >= xs[2]

    corruption(wrong)
    planar = geom["planar_checks"](80)
    packs, full = geom["slab_checks"](12)
    geom["negatives"]()
    pw = planar_fixtures()
    re = solid_reconstruction()
    projection_controls()
    outward_controls()
    samples, positive = scalar_geometry()
    print(
        f"{samples} exact slab penalty comparisons ({positive} positive single-slab bounds)."
    )
    print(f"{pw} envelope checks and {re} independently confirmed chord exclusions.")
    print(
        f"Exact Codenotti-Santos width, 12 random solids, {n} rank checks, {planar} planar checks, "
        f"{packs} exact torus integrations ({full} at full thickness)."
    )


if __name__ == "__main__":
    main()
