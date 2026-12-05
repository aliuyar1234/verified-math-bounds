"""Evaluate the local proof on actual dominating sets. All comparisons use integers or fractions."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb
import random
import networkx as nx
import numpy as np
from scipy.optimize import linprog
import r1_stress as base
from r2_certificates import moment_cap
from r1_stress import bits, covered, union, packing_core, triple_core, trans

SLOPES = ((F(2), F(0)), (F(7, 2), F(3, 7)), (F(4), F(15, 28)), (F(5), F(103, 140)))


@lru_cache(maxsize=16384)
def fractional(G, R, capacity=1):
    n = len(G)
    ids = list(bits(R))
    w = [F(0)] * n
    if not ids:
        return tuple(w)
    arr = np.array([[int(bool(nb >> i & 1)) for i in ids] for nb in G])
    res = linprog(
        -np.ones(len(ids)),
        A_ub=arr,
        b_ub=np.full(n, capacity),
        bounds=(0, 1),
        method="highs",
    )
    assert res.success
    for i, a in zip(ids, res.x):
        w[i] = F(float(a)).limit_denominator(10000000)
    dual = [F(float(-x)).limit_denominator(10000000) for x in res.ineqlin.marginals]
    upper = [F(float(-x)).limit_denominator(10000000) for x in res.upper.marginals]
    assert all(0 <= a <= 1 for a in w) and all(
        sum(w[i] for i in bits(nb)) <= capacity for nb in G
    )
    assert min(dual + upper) >= 0 and all(
        sum(dual[j] for j in bits(G[i])) + p >= 1 for i, p in zip(ids, upper)
    )
    assert sum(w) == capacity * sum(dual) + sum(upper)
    return tuple(w)


@lru_cache(maxsize=16384)
def cores(G, R):
    rest = R
    h = 0
    for nb in G:
        hit = nb & rest
        k = hit.bit_count()
        if k >= 4:
            rest ^= hit
            h += k - 2
    triples = tuple(sorted({nb & rest for nb in G if (nb & rest).bit_count() == 3}))

    @lru_cache(None)
    def matching(j, left):
        if j == len(triples):
            return ()
        A = matching(j + 1, left)
        B = (
            (triples[j],) + matching(j + 1, left ^ triples[j])
            if left & triples[j] == triples[j]
            else ()
        )
        return max((A, B), key=len)

    chosen = matching(0, rest)
    h += len(chosen)
    Y = packing_core(G, rest ^ union(chosen))
    c = fractional(G, R, 2)
    assert R.bit_count() - sum(c) <= F(7, 3) * h
    return h, Y, c


def isolated_pack(G, S):
    singles = union(1 << g for g in bits(S) if (G[g] & S).bit_count() == 1)
    return packing_core(G, singles)


class Factor:
    def __init__(self, G, P=None, Q=None, k=None, mu=None):
        self.G = G
        self.full = (1 << len(G)) - 1
        self.P = base.opt(G, packing=True) if P is None else P
        self.k = base.dom(G) if k is None else k
        self.u = self.P.bit_count()
        self.W = self.full ^ covered(G, self.P)
        self.Q = base.opt(G, self.W) if Q is None else Q
        self.parts = base.partition(G, self.W, self.Q)
        self.mu = (
            tuple(w / 2 for w in fractional(G, self.full, 2))
            if mu is None
            else tuple(mu)
        )
        self.phi = sum(self.mu) / self.k
        assert all(w <= F(1, 2) for w in self.mu)
        assert all(sum(self.mu[g] for g in bits(nb)) <= 1 for nb in G)


def census(G0, H0, rows):
    G, H = G0.G, H0.G
    k, l = G0.k, H0.k
    u, v = G0.u, H0.u
    M = k * l
    P, W = H0.P, H0.W
    s = len(H0.parts)
    delta = v + s - l
    T = [union(1 << g for g, row in enumerate(rows) if row & part) for part in H0.parts]
    R = [G0.full ^ covered(G, tj) for tj in T]
    m = [sum(r >> g & 1 for r in R) for g in range(len(G))]
    z = [sum(t >> g & 1 for t in T) for g in range(len(G))]
    aa = [(row & P).bit_count() for row in rows]
    ww = [(row & W).bit_count() for row in rows]
    dd = [row.bit_count() for row in rows]
    bb = [d - a - w for d, a, w in zip(dd, aa, ww)]
    dup = [
        a + b - sum(bool(row & H[h]) for h in bits(P))
        for row, a, b in zip(rows, aa, bb)
    ]
    cc = [b + w - i for b, w, i in zip(bb, ww, m)]
    oo = [w - j for w, j in zip(ww, z)]
    a, b, w, d, C, O, du = map(sum, [aa, bb, ww, dd, cc, oo, dup])
    A = a + b - v * k
    B = 2 * a + b - v * (2 * k - u)
    E = 2 * w + sum(m) - s * (2 * k - u)
    assert (
        min([A, B, C, E, delta] + dup + cc + oo) >= 0
        and A + B + C + E + (2 * k - u) * delta == 3 * d - 2 * M + u * l - v * k
    )
    assert du <= min(A, B) and all(i + j <= s for i, j in zip(m, z))
    D = C + O + du
    L = F(s + 2 * v, 2 * l)
    assert all(
        2 * d0 <= s + v + a0 + q + c + o <= 2 * L * l + q + c + o
        for d0, a0, q, c, o in zip(dd, aa, dup, cc, oo)
    )
    oo7 = [cores(G, r) for r in R]
    hv = sum(h for h, Y, c in oo7)
    YY = [Y for h, Y, c in oo7]
    F0y = s * u - sum(Y.bit_count() for Y in YY)
    coeff = [sum((c[g] for h, Y, c in oo7), F(0)) for g in range(len(G))]
    mass = sum(coeff)
    loss = sum(m) - mass
    assert 2 * O + hv + F0y <= E and loss <= F(7, 3) * hv
    for ts, rs in zip(T, R):
        U = triple_core(G, rs)
        Y = packing_core(G, U)
        q = (rs.bit_count() - U.bit_count()) // 3
        assert 2 * (k - ts.bit_count()) <= rs.bit_count() - q + Y.bit_count()
    cs = trans(rows, len(H))
    good = [0] * len(G)
    bad = 0
    I = 0
    J = 0
    F0 = 0
    for h in bits(P):
        S = G0.full ^ covered(G, cs[h])
        X = isolated_pack(G, S)
        F0 += u - X.bit_count()
        I += X.bit_count()
        for g in bits(X):
            J += dd[g]
            if H[h] & ~covered(H, rows[g]):
                bad += 1
            else:
                good[g] += 1
    assert (
        F0 + bad + du <= B
        and bad <= 2 * A
        and all(j <= delta + c for j, c in zip(good, cc))
    )
    assert J <= delta * d + L * l * (C + min(B - F0 - du, 2 * A)) + F(v * (du + O), 2)
    Y = sum(i.bit_count() for i in YY)
    JY = sum(dd[g] for yi in YY for g in bits(yi))
    assert JY <= L * l * Y + F(s * D, 2)
    S = F(mass, M)
    f = F(s, l)
    zz = F(delta, l)
    x = F(u, k)
    y = F(v, l)
    t = F(d, M)
    e = 3 * t - 2
    PX, Pw, Pb, Pa = [
        sum(z0 * p for z0, p in zip(zlist, coeff)) / (l * M)
        for zlist in (dd, ww, bb, aa)
    ]
    assert Pa + Pb <= y * S + f * F(du, M) and 2 * Pb <= (1 + zz) * F(b, M) + f * F(
        du, M
    ) + y * F(O, M)
    mu = sum(ug * dg for ug, dg in zip(G0.mu, dd)) / M
    alpha = F(sum(ag * dg for ag, dg in zip(aa, dd)), l * M)
    assert mu <= L * G0.phi + F(D, 4 * M) and 2 * mu <= (1 + zz) * G0.phi + F(
        a + D, 2 * M
    )
    for K, c in SLOPES:
        Z = K * (1 - y / 2 - c * H0.phi)
        ZW = K * (f - y / 2 - c * H0.phi)
        for g, row in enumerate(rows):
            missed = H0.full ^ covered(H, row)
            wm = W & ~covered(H, row & ~P)
            assert (
                Z * l <= K * dd[g] + missed.bit_count()
                and ZW * l <= K * (ww[g] + bb[g]) + wm.bit_count()
            )
            assert wm.bit_count() <= sum(ww[vv] for vv in bits(G[g] ^ (1 << g)))
        assert Z * G0.phi <= t + (K - 1) * mu
        assert Z * S <= 2 * f * t + (K - 3) * PX + 2 * (1 + zz) * F(
            b + O, M
        ) + 2 * f * F(C, M)
        assert ZW * S <= 2 * f * F(w + b + O, M) + (K - 3) * Pw + (K - 2) * Pb
        assert Z * F(I, M) <= y * t - alpha + (K - 1) * F(J, l * M)
        if K > 2:
            h0 = f - y / 2 - K * c * H0.phi / (K - 2)
            charge = sum(
                F(p, M) * max(0, F(wr + br, l) - h0) for p, wr, br in zip(coeff, ww, bb)
            )
            assert Pb - charge <= max(y, h0) * F(b, M) + f * F(du, M)
            envelope = moment_cap(K, h0, y)
            assert ZW * S <= 2 * f * F(w + O, M) + (K - 3) * Pw + envelope * F(
                b, M
            ) + 2 * y * F(loss + C, M) + K * f * F(du, M)
        assert K * y * (1 - c * G0.phi - x / 2) <= F(K * a + b, M)
        assert K * f * (1 - c * G0.phi - x / 2) <= F(K * (w - O) + sum(m), M)
    return locals()


def weighted_pack(G, k, degrees, scale):
    weights = [2 * scale - d for d in degrees]
    active = union(1 << j for j, w in enumerate(weights) if w > 0)
    if not active:
        return 0
    if k == 1:
        return 1 << max(bits(active), key=weights.__getitem__)
    conflicts = [covered(G, nb) for nb in G]

    @lru_cache(None)
    def go(left):
        if not left:
            return 0, 0
        j = max(bits(left), key=lambda j: (left & conflicts[j]).bit_count())
        a = go(left ^ (1 << j))
        v, S = go(left & ~conflicts[j])
        return max(a, (v + weights[j], S | (1 << j)))

    return go(active)[1]


def alternate(q, r, pack):
    G, H = q["G0"], q["H0"]
    k, l = G.k, H.k
    M = k * l
    rows = q["rows"]
    dd = q["dd"]
    W = H.full ^ covered(H.G, pack)
    if len(H.G) > 35:
        assert not pack
        centers = H.Q | H.P
    else:
        centers = base.opt(H.G, W)
    parts = base.partition(H.G, W, centers)
    T = [union(1 << g for g, row in enumerate(rows) if row & part) for part in parts]
    R = [G.full ^ covered(G.G, x) for x in T]
    s = len(parts)
    p = F(pack.bit_count(), l)
    f = F(s, l)
    z = f + p - 1
    x, y = q["x"], q["y"]
    t, e = q["t"], q["e"]
    a = F(sum((row & pack).bit_count() for row in rows), M)
    w = F(sum((row & W).bit_count() for row in rows), M)
    b = t - a - w
    A = a + b - p
    B = 2 * a + b - p * (2 - x)
    O = w - F(sum(tt.bit_count() for tt in T), M)
    E = 2 * w + F(sum(rr.bit_count() for rr in R), M) - f * (2 - x)
    cg = [
        dd[g] - (row & pack).bit_count() - sum(rr >> g & 1 for rr in R)
        for g, row in enumerate(rows)
    ]
    C = F(sum(cg), M)
    cp = F(sum(cg[g] for g in bits(G.P)), M)
    dup = F(
        sum(
            (row & ~W).bit_count() - sum(bool(row & H.G[h]) for h in bits(pack))
            for row in rows
        ),
        M,
    )
    hY = [cores(G.G, rr) for rr in R]
    S = F(sum(sum(v) for h, Y, v in hY), M)
    loss = F(sum(rr.bit_count() for rr in R), M) - S
    vals = [sum(v[g] for h, Y, v in hY) / l for g in range(len(G.G))]
    pw = sum((row & W).bit_count() * p0 for p0, row in zip(vals, rows)) / M
    pb = sum((row & ~(W | pack)).bit_count() * p0 for p0, row in zip(vals, rows)) / M
    pp = F(sum((rows[g] & pack).bit_count() for g in bits(G.P)), M)
    score = a + 2 * (y - p)
    assert min(A, B, C, E, z, dup, O) >= 0 and A + B + C + E + (2 - x) * z == e + x - p
    assert loss <= F(7, 3) * (E - 2 * O) and 2 * pw + pb <= f * S + f * (C + O)
    assert (
        score <= F(q["a"], M)
        and x * score <= F(r["J"], r["l"] * M) + 2 * F(r["F0"], M)
        and r["f"] * score <= F(r["JY"], r["l"] * M) + 2 * (r["f"] * y - F(r["Y"], M))
    )
    assert 2 * F(r["a"], M) <= (1 + z) * x + pp + cp + dup + O
    for K, c in SLOPES:
        target = K * (f - y / 2 - c * H.phi) * S
        assert target <= 2 * f * (w + b + O) + (K - 3) * pw + (K - 2) * pb
        if K > 2:
            assert (
                target
                <= 2 * f * (w + O)
                + (K - 3) * pw
                + moment_cap(K, f - y / 2 - K * c * H.phi / (K - 2), p) * b
                + 2 * p * (loss + C)
                + K * f * dup
            )
    return locals()


def check(g, h, rows):
    for j, row in enumerate(rows):
        assert covered(h.G, row) | union(rows[i] for i in bits(g.G[j])) == h.full
    a = census(g, h, rows)
    b = census(h, g, trans(rows, len(h.G)))
    over = 0
    for q, r in [(a, b), (b, a)]:
        x, y = q["x"], q["y"]
        M = q["M"]
        p = F(sum(q["aa"][i] for i in bits(q["G0"].P)), M)
        assert 2 * F(r["a"], M) <= (1 + q["zz"]) * x + p + F(q["D"], M)
        cp = sum(q["cc"][g] for g in bits(q["G0"].P))
        assert 2 * F(r["a"], M) <= (1 + q["zz"]) * x + p + F(cp + q["du"] + q["O"], M)
        assert F(q["J"], q["l"] * M) <= q["zz"] * q["t"] + q["L"] * (
            F(q["C"] - cp + q["B"] - q["F0"] - q["du"], M) + x * y - p
        ) + y * F(q["du"] + q["O"] + cp, 2 * M)
        assert F(q["J"], q["l"] * M) <= q["zz"] * q["t"] + q["L"] * F(
            q["C"] - cp + q["B"] - q["F0"] - q["du"], M
        ) + (1 + q["zz"]) * (x * y - p) + y * F(q["du"] + q["O"], M)
        zc = F(sum(u * c for u, c in zip(q["z"], q["cc"])), q["l"] * M)
        assert x * zc >= max(0, F(cp - q["du"] - q["O"], M) - x * y + p) ** 2
        for K, c in SLOPES:
            W = K * (q["f"] - y / 2 - c * r["G0"].phi)
            f = q["f"]
            S = q["S"]
            O = F(q["O"], M)
            C = F(q["C"], M)
            w = F(q["w"], M)
            bb = F(q["b"], M)
            du = F(q["du"], M)
            assert (
                W * q["G0"].phi
                <= w
                + (K - 1) * f * q["G0"].phi / 2
                + (K + 1) * bb / 4
                + (K - 1) * (C + O) / 4
            )
            assert (
                W * S
                <= 2 * f * (w + bb + O) + (K - 3) * q["Pw"] + (K - 2) * q["Pb"] - 2 * zc
            )
            if K > 2:
                h0 = f - y / 2 - K * c * r["G0"].phi / (K - 2)
                assert (
                    W * S
                    <= 2 * f * (w + bb + O)
                    + (K - 3) * q["Pw"]
                    + (K - 2) * (max(y, h0) * bb + f * du)
                    - 2 * zc
                )
                assert (
                    W * S
                    <= 2 * f * (w + O)
                    + (K - 3) * q["Pw"]
                    + moment_cap(K, h0, y) * bb
                    + 2 * y * (F(q["loss"], M) + C)
                    + K * f * du
                    - 2 * zc
                )
        assert 2 * q["Pw"] + q["Pb"] <= f * S + f * (C + O) and 2 * q["PX"] <= (
            1 + q["zz"]
        ) * S + q["Pa"] + f * F(q["D"], M)
        assert q["alpha"] >= y * F(r["a"], M) - q["L"] * (x * y - p) - y * F(
            q["D"], 2 * M
        )
        assert F(q["J"], q["l"] * M) >= (2 - y) * F(q["I"], M) - y * (q["e"] + y)
        assert F(q["JY"], q["l"] * M) >= (2 - y) * F(q["Y"], M) - q["f"] * (q["e"] + y)
        over += sum((rs & q["G0"].P).bit_count() for rs in q["R"])
    a2 = alternate(a, b, weighted_pack(h.G, h.u, b["dd"], g.k))
    b2 = alternate(b, a, weighted_pack(g.G, g.u, a["dd"], h.k))
    for q, r in [(a2, b2), (b2, a2)]:
        p, z, f, C, B, E, O, du, cp, pp, X, loss = [
            q[k]
            for k in ("p", "z", "f", "C", "B", "E", "O", "dup", "cp", "pp", "x", "loss")
        ]
        score = r["score"]
        L = (1 + p + z) / 2
        right = z * q["t"] + 2 * (B - du) + p * (du + O) / 2
        assert (
            p * score <= right + L * C
            and p * score <= right + L * (C - cp + X * p - pp) + p * cp / 2
        )
        assert (
            p * score
            <= right + L * (C - cp) + (1 + z) * (X * p - pp) + p * (du + O) / 2
        )
        assert f * score <= L * f * X + f * (C + O + du) / 2 + 2 * (
            E - 2 * O - F(3, 7) * loss
        )
    # Nonlinear packing exchange. Verify all hypotheses explicitly when they hold.
    if (
        max(a["L"], b["L"]) <= 1
        and a["t"] <= min(2 - a["x"], 2 - a["y"])
        and a["x"] * a["y"] < 1
    ):
        x, y = a["x"], a["y"]
        e = a["e"]
        M = a["M"]
        g0 = (2 - x) * y - e - x
        h0 = (2 - y) * x - e - y
        bg = max(0, g0, (g0 + y * h0) / (1 - x * y))
        bh = max(0, h0, (h0 + x * g0) / (1 - x * y))
        for q, r, boost in [(a, b, bg), (b, a, bh)]:
            K = 2 - q["y"] + boost
            assert F(r["a"], M) >= K * q["x"] - e - q["y"]
            assert F(q["J"], q["l"] * M) >= K * F(q["I"], M) - q["y"] * (e + q["y"])
            assert F(q["JY"], q["l"] * M) >= K * F(q["Y"], M) - q["f"] * (e + q["y"])
    assert a["S"] * b["S"] <= 2 * (a["f"] * b["PX"] + b["f"] * a["PX"])
    # Exact capacity count with the self-overlap removed, including the T-part exclusions.
    left = a["mass"] * b["mass"]
    right = 0
    for g0, row in enumerate(rows):
        for h0 in bits(row):
            pg, ph = a["coeff"][g0], b["coeff"][h0]
            right += (
                2 * pg * (b["s"] - b["z"][h0])
                + 2 * ph * (a["s"] - a["z"][g0])
                - pg * ph
            )
    assert left <= right
    aw = sum(q0 for j, q0 in enumerate(a["coeff"]) if g.W >> j & 1)
    bw = sum(q0 for j, q0 in enumerate(b["coeff"]) if h.W >> j & 1)
    assert (
        aw * bw
        <= 2
        * g.k
        * h.k
        * (b["f"] * (a["Pw"] + a["Pb"]) + a["f"] * (b["Pw"] + b["Pb"]))
        * a["M"]
    )

    assert a["t"] >= F(13777, 20000)
    return over


def hard(m, arity):
    els = list(combinations(range(m), arity))
    n0 = len(els)
    element = {e: i for i, e in enumerate(els)}
    blocks = [{i for i, e in enumerate(els) if j in e} for j in range(m)]
    blocks.extend(
        {i, j}
        for (i, e), (j, d) in combinations(enumerate(els), 2)
        if set(e).isdisjoint(d)
    )
    n = n0 + len(blocks)
    full = (1 << n) - 1
    G = [1 << i for i in range(n0)] + [full ^ ((1 << n0) - 1)] * len(blocks)
    for j, B in enumerate(blocks, n0):
        for i in B:
            G[i] |= 1 << j
            G[j] |= 1 << i
    G = tuple(G)
    k = m - arity + 1
    assert min(m - j + (comb(j, arity) + 1) // 2 for j in range(m + 1)) == k
    assert all(G[i] & G[j] for i, j in combinations(range(n), 2))
    P = 1 << n0
    Q = sum(1 << (n0 + i) for i in range(1, k))
    mu = [F(1, comb(m - 1, arity - 1))] * n0 + [F(0)] * len(blocks)
    assert sum(mu) == F(m, arity) and all(
        sum(1 for j in range(n0, n0 + m) if nb >> j & 1) >= arity for nb in G
    )
    F0 = Factor(G, P, Q, k, mu)
    last = 1 << element[tuple(range(m - arity, m))]
    core = 0
    if arity == 2:
        count = 2 * k // 3
        count -= int(count % 2 == 0)
        core = sum(1 << element[(i, i + 1)] for i in range(count))
    else:
        for start in range(0, m, 3):
            for shift in (0, 1):
                core |= (
                    1
                    << element[tuple(sorted((start + shift + j) % m for j in range(3)))]
                )
        core &= ~last
    N = covered(G, core)
    assert not N & last
    rows = [
        full ^ last if N >> i & 1 else full ^ N if last >> i & 1 else full
        for i in range(n)
    ]
    assert check(F0, F0, rows) >= 0
    assert (
        F0.parts[-1] == last
        and full ^ covered(G, union(1 << i for i, row in enumerate(rows) if row & last))
        == core
    )
    return n, k, core.bit_count()


def atlas_demands(g):
    n = len(g.G)
    cost = [n + 1] * (1 << n)
    for centers in range(1 << n):
        mask = covered(g.G, centers)
        cost[mask] = min(cost[mask], centers.bit_count())
    for j in range(n):
        for demand in range(1 << n):
            if not (demand >> j) & 1:
                cost[demand] = min(cost[demand], cost[demand | (1 << j)])
    # Formula (6) only depends on the demand cardinality once the factor is fixed.
    upper = [
        min(F(size) / K + c * g.phi * g.k + F(g.u, 2) for K, c in SLOPES)
        for size in range(n + 1)
    ]
    assert all(value <= upper[demand.bit_count()] for demand, value in enumerate(cost))
    return len(cost)


def main():
    atlas = [Factor(base.masks(g)) for g in nx.graph_atlas_g() if 1 <= len(g) <= 4]
    pairs = all_sets = over = 0
    for i, g in enumerate(atlas):
        for h in atlas[i:]:
            G, H = g.G, h.G
            n = len(H)
            mask = base.opt(
                base.masks(nx.cartesian_product(base.graph_from(G), base.graph_from(H)))
            )
            rows = [(mask >> (i * n)) & h.full for i in range(len(G))]
            over += check(g, h, rows)
            pairs += 1
            if max(len(G), len(H)) > 3:
                continue
            for pick in range(1, 1 << (len(G) * n)):
                rows = [(pick >> (i * n)) & h.full for i in range(len(G))]
                if all(
                    covered(H, row) | union(rows[j] for j in bits(G[i])) == h.full
                    for i, row in enumerate(rows)
                ):
                    over += check(g, h, rows)
                    all_sets += 1
    print(
        "atlas optimal products",
        pairs,
        "exhaustive dominating sets",
        all_sets,
        "opposite packing-center incidences",
        over,
        flush=True,
    )
    rng = random.Random(119)
    cases = base.families()
    graphs = [Factor(base.masks(g)) for g in cases.values()]
    n = 0
    for i, g in enumerate(graphs):
        for h in graphs[: i + 1]:
            for kind in ("greedy", "delete"):
                check(g, h, base.make_D(g.G, h.G, rng, kind))
                n += 1
    print("named families", len(graphs), "product dominating sets", n, flush=True)
    extended = 0
    demands = 0
    partners = [
        Factor(base.masks(nx.path_graph(3))),
        Factor(base.masks(nx.cycle_graph(4))),
    ]
    for i, graph in enumerate(nx.graph_atlas_g()):
        if not len(graph):
            continue
        g = Factor(base.masks(graph))
        h = partners[i % 2]
        check(g, h, base.make_D(g.G, h.G, rng, "greedy"))
        extended += 1
        demands += atlas_demands(g)
    print(
        "full atlas through seven vertices, one product per nonempty factor",
        extended,
        flush=True,
    )
    print("full atlas demand sets, all four local covering bounds", demands, flush=True)
    witness = Factor(base.masks(nx.path_graph(3)), P=1, Q=4, k=1)
    rows = [3, 1, 4]
    assert check(witness, witness, rows) > 0
    assert census(witness, witness, rows)["R"] == [1] and witness.W == 4
    print(
        "P3 square: both residuals {0}, W={2}, token (0,0) covers their rectangle",
        flush=True,
    )
    for m, a in [(5, 2), (8, 2), (9, 3)]:
        print("explicit split square m,a,n,gamma,core", m, a, *hard(m, a), flush=True)
    print("all exact graph comparisons passed", flush=True)


if __name__ == "__main__":
    main()
