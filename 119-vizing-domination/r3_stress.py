"""Reconstruct graph parameters independently and evaluate the actual certificate rows."""

from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
import random
import networkx as nx
import r1_stress as base
import r2_stress as prev
from r1_stress import bits, covered, union, trans, packing_core
from r3_certificates import SLOPES, make
from r2_certificates import Expr


def dot(a, b):
    return sum((x * y for x, y in zip(a, b) if x and y), F(0))


@lru_cache(maxsize=16384)
def nested(G, R):
    rest = R
    charges = []
    for threshold in (5, 4):
        h = 0
        for nb in G:
            hit = nb & rest
            if hit.bit_count() >= threshold:
                rest ^= hit
                h += hit.bit_count() - 2
        charges.append(h)
        if threshold == 5:
            four = rest
    three = rest
    triples = sorted({nb & rest for nb in G if (nb & rest).bit_count() == 3})

    @lru_cache(None)
    def best(j, r):
        if j == len(triples):
            return 0
        q = best(j + 1, r)
        t = triples[j]
        if r & t == t:
            z = t | best(j + 1, r ^ t)
            if z.bit_count() > q.bit_count():
                q = z
        return q

    chosen = best(0, rest)
    charges.append(chosen.bit_count() // 3)
    y = packing_core(G, rest ^ chosen)
    c = (
        prev.fractional(G, three, 2)
        if triples
        else tuple(int(bool(three >> j & 1)) for j in range(len(G)))
    )
    return (
        charges,
        y,
        (
            c,
            tuple((three >> j) & 1 for j in range(len(G))),
            tuple((four >> j) & 1 for j in range(len(G))),
        ),
    )


@lru_cache(maxsize=32768)
def pattern_core(edges, n, capacity=2):
    # Reuse the primal/dual reconstruction on a small canonical incidence matrix.
    if not edges:
        return F(0)
    if max(map(int.bit_count, edges)) <= capacity:
        return F(n, capacity)
    if (1 << n) - 1 in edges:
        return F(min(n, capacity), capacity)
    import numpy as np
    from scipy.optimize import linprog

    arr = np.array([[(e >> i) & 1 for i in range(n)] for e in edges])
    res = linprog([-1] * n, A_ub=arr, b_ub=[capacity] * len(edges), bounds=(0, 1))
    assert res.success
    primal = [F(float(v)).limit_denominator(10**6) for v in res.x]
    dual = [F(float(-v)).limit_denominator(10**6) for v in res.ineqlin.marginals]
    upper = [F(float(-v)).limit_denominator(10**6) for v in res.upper.marginals]
    assert all(0 <= v <= 1 for v in primal) and min(dual + upper) >= 0
    assert all(sum(primal[i] for i in bits(e)) <= capacity for e in edges)
    assert all(
        upper[i] + sum(a for a, e in zip(dual, edges) if e >> i & 1) >= 1
        for i in range(n)
    )
    assert sum(primal) == capacity * sum(dual) + sum(upper)
    return sum(primal) / capacity


@lru_cache(maxsize=4096)
def local_phi(G, R, capacity=2):
    ids = list(bits(R))
    if not ids:
        return F(0)
    if len(ids) > 9:
        return sum(prev.fractional(G, R, capacity)) / capacity
    es = {
        sum(1 << j for j, i in enumerate(ids) if e >> i & 1)
        for e in set(nb & R for nb in G)
    }
    edges = tuple(
        sorted(e for e in es if e and not any(e != b and e & b == e for b in es))
    )
    return pattern_core(edges, len(ids), capacity)


@lru_cache(maxsize=16384)
def restricted_pack(G, P, u):
    W = ((1 << len(G)) - 1) ^ covered(G, P)
    if not W:
        return 0
    if u == 1:
        return W & -W
    return base.opt(G, W, packing=True)


def integral_packing(G, q):
    n = len(G)
    best = [0] * (1 << n)
    loads = [0] * n
    vertices = [list(bits(nb)) for nb in G]

    def visit(i, S, total):
        if i == n:
            best[S] = max(best[S], total)
            return
        idx = vertices[i]
        rest = q - max(loads[g] for g in idx)
        visit(i + 1, S, total)
        for v in range(1, rest + 1):
            for g in idx:
                loads[g] += 1
            visit(i + 1, S | (1 << i), total + v)
        for g in idx:
            loads[g] -= rest

    visit(0, 0, 0)
    for i in range(n):
        for S in range(1 << n):
            if S >> i & 1:
                best[S] = max(best[S], best[S ^ (1 << i)])
    return best


def atlas_demands(fact):
    G = fact.G
    n = len(G)
    gamma = [n + 1] * (1 << n)
    for Q in range(1 << n):
        nbh = covered(G, Q)
        gamma[nbh] = min(gamma[nbh], Q.bit_count())
    for i in range(n):
        for R in range(1 << n):
            if R >> i & 1 == 0:
                gamma[R] = min(gamma[R], gamma[R | 1 << i])
    # Compute packing numbers for *all* subsets by subset DP.
    rho = [0] * (1 << n)
    for R in range(1, 1 << n):
        i = (R & -R).bit_length() - 1
        rho[R] = max(rho[R ^ (1 << i)], 1 + rho[R & ~covered(G, G[i])])
    integers = {q: integral_packing(G, q) for q in (2, 3, 4)}
    for R, g in enumerate(gamma):
        size = R.bit_count()
        phi = local_phi(G, R)
        ordinary = local_phi(G, R, 1)
        assert 3 * g <= size + integers[2][R] and all(
            q * rho[R] <= vals[R] <= q * ordinary for q, vals in integers.items()
        )
        h, Y, core = nested(G, R)
        packed = [phi, local_phi(G, R, 3), local_phi(G, R, 4)]
        for q, weights, optimum in zip((2, 3, 4), core, packed):
            assert sum(weights) <= q * optimum
        assert phi >= packed[1] >= packed[2]
        assert 2 * phi <= 3 * packed[1] <= 4 * packed[2]
        masses = [sum(w) for w in core]
        assert h[0] <= size - masses[2] and masses[2] - masses[1] == 2 * h[1]
        assert h[2] <= masses[1] - masses[0] <= F(7, 3) * h[2]
        assert Y.bit_count() <= masses[1] - 3 * h[2]
        assert 2 * g <= size - sum(h) + Y.bit_count()
        assert 2 * g <= size + prev.isolated_pack(G, R).bit_count()
        assert all(g <= F(size) / K + c * phi + F(rho[R], 2) for K, c in SLOPES)
        assert size - sum(core[0]) <= F(5, 3) * h[0] + 2 * h[1] + F(7, 3) * h[2]
        assert (
            size - sum(core[1]) <= F(5, 3) * h[0] + 2 * h[1]
            and size - sum(core[2]) <= F(5, 3) * h[0]
        )
        assert all(a <= b <= c for a, b, c in zip(*core))
        four = sum((1 << i for i, v in enumerate(core[2]) if v), 0)
        matching4 = int(any((nb & four).bit_count() == 4 for nb in G))
        assert four.bit_count() - 3 * local_phi(G, four, 3) <= F(13, 4) * matching4
        assert all(
            sum(v[i] for i in bits(nb)) <= q
            for q, v in zip((2, 3, 4), core)
            for nb in G
        )
    return len(gamma)


class ExactRows:
    def __init__(self, data):
        self.data = data
        self.count = Counter()

    def constant(self, v):
        return Expr(self, {-1: F(v)}, F(v), F(v))

    def var(self, n, lo, hi):
        i = self.count[n]
        self.count[n] += 1
        v = self.data[n][i]
        assert lo <= v <= hi, (n, i, lo, v, hi)
        return self.constant(v)

    def ge(self, l, r=0):
        v = (l - r).lo
        assert v >= 0, v

    def equal(self, l, r):
        assert (l - r).lo == 0


def check_residual_cover(G, H, rows, degree, leftover, open_count):
    """Construct the integer residual cover in (37) and its deletion averages."""

    def loads(values):
        return [sum(values[j] for j in bits(nb)) for nb in G.G]

    w_load = loads(leftover)
    all_load = loads(degree)
    threshold = H.k - H.P.bit_count()
    u = [0] * len(rows)
    selected = 0
    for g in sorted(range(len(rows)), key=w_load.__getitem__):
        if w_load[g] >= threshold or G.G[g] & selected:
            continue
        selected |= 1 << g
        for h in bits(H.P):
            block = H.G[h]
            possible = sum((rows[j] & block).bit_count() for j in bits(G.G[g]))
            assert possible >= 1
            u[g] += min((rows[g] & (block ^ (1 << h))).bit_count(), possible - 1)
    assert all(0 <= v <= b for v, b in zip(u, open_count))
    assert sum(u) <= sum(degree) - sum(leftover) - H.P.bit_count() * G.k
    u_load = loads(u)
    for w, d, v in zip(w_load, all_load, u_load):
        assert w + v >= threshold and d >= H.k
        for retained in (0, 1, 2, 3):
            assert (
                retained * (w + v) + (3 - retained) * d
                >= 3 * H.k - retained * H.P.bit_count()
            )


def gather(G, H, rows):
    k, l = G.k, H.k
    M = k * l
    n = len(G.G)
    cols = trans(rows, len(H.G))
    aa = [(r & H.P).bit_count() for r in rows]
    ww = [(r & H.W).bit_count() for r in rows]
    dd = [r.bit_count() for r in rows]
    bb = [d - a - w for d, a, w in zip(dd, aa, ww)]
    check_residual_cover(G, H, rows, dd, ww, bb)
    T = [union(1 << g for g, row in enumerate(rows) if row & part) for part in H.parts]
    R = [G.full ^ covered(G.G, t) for t in T]
    z = [sum((t >> g) & 1 for t in T) for g in range(n)]
    m = [sum((r >> g) & 1 for r in R) for g in range(n)]
    cc = [b + w - v for b, w, v in zip(bb, ww, m)]
    dups = [
        a + b - sum(bool(rows[g] & H.G[h]) for h in bits(H.P))
        for g, (a, b) in enumerate(zip(aa, bb))
    ]
    ccpack = restricted_pack(G.G, G.P, G.u)
    inner = restricted_pack(H.G, H.P, H.u)
    xy = F(G.u, k)
    y = F(H.u, l)
    f = F(len(T), l)
    t = F(sum(dd), M)
    s = {
        j: F(sum(vals), M)
        for j, vals in [("a", aa), ("b", bb), ("w", ww), ("C", cc), ("dup", dups)]
    }
    s.update(
        t=t,
        x=xy,
        y=y,
        f=f,
        z=y + f - 1,
        L=(f + 2 * y) / 2,
        O=F(sum(ww) - sum(z), M),
        phi=G.phi,
        mu=dot(G.mu, dd) / M,
        rhoW=F(ccpack.bit_count(), k),
        boost=0,
    )
    s["phiW"] = (
        local_phi(G.G, G.W) / k
        if len(G.G) < 40
        else sum(prev.fractional(G.G, G.W, 2)) / (2 * k)
    )
    s.update(
        A=s["a"] + s["b"] - y,
        B=2 * s["a"] + s["b"] - y * (2 - xy),
        E=2 * s["w"] + F(sum(m), M) - f * (2 - xy),
        defect=s["C"] + s["O"] + s["dup"],
    )
    parts = [nested(G.G, r) for r in R]
    for j, key in enumerate(("h5", "h4", "h3")):
        s[key] = F(sum(v[0][j] for v in parts), M)
    s["savings"] = s["h5"] + s["h4"] + s["h3"]
    weights = {0: G.mu}
    for c in (2, 3, 4):
        suffix = "" if c == 2 else str(c)
        alpha = tuple(F(sum(v[2][c - 2][g] for v in parts), l) for g in range(n))
        weights[c] = alpha
        s["S" + suffix] = sum(alpha) / k
        s["loss" + suffix] = F(sum(m), M) - s["S" + suffix]
        for j, vals in [("P", dd), ("Pa", aa), ("Pb", bb), ("Pw", ww)]:
            s[j + suffix] = dot(alpha, vals) / M
    residual = [G.full ^ covered(G.G, cols[h]) for h in bits(H.P)]
    X = [prev.isolated_pack(G.G, r) for r in residual]
    bx = [F(sum(nested(G.G, r)[2][0][g] for r in residual), l) for g in range(n)]
    s["bs"] = sum(bx) / k
    for name, val in [("bm", dd), ("bva", aa), ("bvb", bb), ("bvw", ww)]:
        s[name] = dot(bx, val) / M
    jinc = [F(sum((r >> g) & 1 for r in X), l) for g in range(n)]
    s["inc_a"] = dot(jinc, aa) / M
    s["inc_b"] = dot(jinc, bb) / M
    s["inc_w"] = dot(jinc, ww) / M
    s["alpha"] = dot(dd, aa) / (l * M)
    s["zw"] = dot(ww, z) / (l * M)
    s["ZC"] = dot(cc, z) / (l * M)
    s["missing_packed"] = F(sum(r.bit_count() for r in residual), M)
    for prefix, sets in [
        ("iso", [prev.isolated_pack(G.G, r) for r in R]),
        ("Y", [v[1] for v in parts]),
        ("I", X),
    ]:
        s[prefix] = F(sum(r.bit_count() for r in sets), M)
        hi = [sum((r >> g) & 1 for r in sets) for g in range(n)]
        s[{"iso": "iso_degree", "Y": "JY", "I": "J"}[prefix]] = dot(hi, dd) / (l * M)
        if prefix != "Y":
            s["iso_w" if prefix == "iso" else "packed_iso_w"] = dot(hi, ww) / (l * M)
    s["F0"] = xy * y - s["I"]
    bmasks = [G.P, G.full ^ (G.P | G.W), G.W]
    cmasks = [H.P, H.full ^ (H.P | H.W), H.W]

    def field(A, B):
        return F(sum((rows[g] & B).bit_count() for g in bits(A)), M)

    for i, A in zip("abw", bmasks):
        s["C_" + i] = F(sum(cc[g] for g in bits(A)), M)
        s["inner_" + i] = field(A, inner)
        for j, B0 in zip("abw", cmasks):
            s["cell_" + i + j] = field(A, B0)
    nbinner = covered(H.G, inner) ^ inner
    for j, reg in [("W", H.W), ("B", cmasks[1])]:
        s["inner_open_" + j] = field(G.W, reg & nbinner)
    s["PP"] = s["cell_aa"]
    s["CP"] = s["C_a"]
    helper = prev.weighted_pack(H.G, H.u, [v.bit_count() for v in cols], k)
    s["alt_a"] = field(G.full, helper)
    s["alt_r"] = F(helper.bit_count(), l)
    s.update(
        aw=dot(aa, ww) / (l * M),
        az=dot(aa, z) / (l * M),
        ab=dot(aa, bb) / (l * M),
        mu_a=dot(aa, G.mu) / M,
        mu_b=dot(bb, G.mu) / M,
    )
    # Cache identical rows on dense split products.
    col_degrees = [b.bit_count() for b in cols]

    @lru_cache(None)
    def missed(row):
        return local_phi(H.G, H.W & ~covered(H.G, row)), sum(
            col_degrees[h] for h in bits(row | H.P)
        )

    for c, alpha in weights.items():
        s["local" + str(c)] = (
            sum((p * missed(row)[0] for p, row in zip(alpha, rows) if p), F(0)) / M
        )
        s["excluded" + str(c)] = sum(
            (p * missed(row)[1] for p, row in zip(alpha, rows) if p), F(0)
        ) / (k * M)
    s["missing_mu"] = (
        sum(
            (
                p * (H.full ^ covered(H.G, row)).bit_count()
                for p, row in zip(G.mu, rows)
                if p
            ),
            F(0),
        )
        / M
    )
    cut = (1 + s["z"]) / 2
    for c in (2, 3, 4):
        cp = tuple(min(cut, v) for v in weights[c])
        weights[-c] = cp
        s["clip_s" + str(c)] = sum(cp) / k
        s["clip_m" + str(c)] = dot(cp, dd) / M
        s["miss" + str(c)] = (
            sum(
                (
                    p * (H.full ^ covered(H.G, row)).bit_count()
                    for p, row in zip(cp, rows)
                    if p
                ),
                F(0),
            )
            / M
        )
    from r3_bins import edges

    point = edges(6)
    for group, reg in zip("abw", bmasks):
        for i, (lo, hi) in enumerate(zip(point, point[1:])):
            stem = "bin_" + group + str(i) + "_"
            ix = [
                g
                for g in bits(reg)
                if (lo < weights[2][g] <= hi or i == 0 and weights[2][g] == 0)
            ]
            for j, vals in [
                ("a", aa),
                ("b", bb),
                ("w", ww),
                ("C", cc),
                ("O", [a - b for a, b in zip(ww, z)]),
                ("dup", dups),
                ("loss", [F(v) - l * p for v, p in zip(m, weights[2])]),
            ]:
                s[stem + j] = F(sum(vals[g] for g in ix), M)
            s[stem + "N"] = F(len(ix), k)
            s[stem + "phi"] = F(sum(G.mu[g] for g in ix), k)
            s[stem + "zw"] = F(sum(ww[g] * z[g] for g in ix), l * M)
            s[stem + "inc"] = F(sum(jinc[g] for g in ix), k)
            s[stem + "bad"] = F(
                sum(
                    1
                    for h, pack in zip(bits(H.P), X)
                    for g in ix
                    if (pack >> g) & 1 and H.G[h] & ~covered(H.G, rows[g])
                ),
                M,
            )
            for name, vals in [("inca", aa), ("incb", bb), ("incw", ww)]:
                s[stem + name] = F(sum(jinc[g] * vals[g] for g in ix), M)
            for name, vals in [("mua", aa), ("mub", bb), ("muw", ww)]:
                s[stem + name] = F(sum(G.mu[g] * vals[g] for g in ix), M)
    wu = [v / 2 for v in prev.fractional(G.G, G.W, 2)]
    for name, val in [("a", aa), ("b", bb), ("w", ww)]:
        s["Wmu_" + name] = dot(wu, val) / M
    return s, weights, [F(v, l) for v in z]


@lru_cache(maxsize=256)
def exact_cover(G, R):
    if not R:
        return 0
    # The split factors have a clique of centers and independent elements.
    # After the first packing center, R is a subset of the elements and every
    # pair has a common dominator. Enumerate intersections of size >=3.
    large = sorted({nb & R for nb in G if (nb & R).bit_count() >= 3})

    @lru_cache(None)
    def go(i, rem):
        if i == len(large):
            return (rem.bit_count() + 1) // 2
        return min(go(i + 1, rem), 1 + go(i + 1, rem & ~large[i]))

    return go(0, R)


def profile(G, H, rr, cc, pp, detail=False):
    M = G.k * H.k
    W = H.full ^ covered(H.G, pp)
    if len(H.G) > 35:
        assert pp == 0
        centers = H.P | H.Q
    else:
        centers = base.opt(H.G, W)
    parts = base.partition(H.G, W, centers)
    aa = [(row & pp).bit_count() for row in rr]
    ww = [(row & W).bit_count() for row in rr]
    bb = [row.bit_count() - a - w for row, a, w in zip(rr, aa, ww)]
    T = [union(1 << u for u, row in enumerate(rr) if row & part) for part in parts]
    R = [G.full ^ covered(G.G, v) for v in T]
    z = [sum((v >> g) & 1 for v in T) for g in range(len(G.G))]
    msum = sum(r.bit_count() for r in R)
    p = F(pp.bit_count(), H.k)
    f = F(len(parts), H.k)
    x = F(G.u, G.k)
    core = [F(sum(nested(G.G, r)[2][0][g] for r in R), H.k) for g in range(len(G.G))]
    a, b, w = [F(sum(z0), M) for z0 in (aa, bb, ww)]
    alt = dict(
        r=p,
        a=a,
        b=b,
        w=w,
        z=f + p - 1,
        f=f,
        A=a + b - p,
        B=2 * a + b - p * (2 - x),
        C=b + w - F(msum, M),
        E=2 * w + F(msum, M) - f * (2 - x),
        O=w - F(sum(z), M),
        dup=F(
            sum(aa)
            + sum(bb)
            - sum(sum(bool(row & H.G[v]) for v in bits(pp)) for row in rr),
            M,
        ),
        S=F(sum(core), G.k),
        Pw=dot(core, ww) / M,
        Pb=dot(core, bb) / M,
        PP=F(sum(aa[g] for g in bits(G.P)), M),
    )
    alt["loss"] = F(msum, M) - alt["S"]
    X = [prev.isolated_pack(G.G, G.full ^ covered(G.G, cc[h])) for h in bits(pp)]
    alt.update(
        scored_zw=dot(ww, z) / (H.k * M),
        scored_I=F(sum(v.bit_count() for v in X), M),
        scored_J=F(sum(rr[g].bit_count() for v in X for g in bits(v)), H.k * M),
        scored_alpha=dot(aa, [v.bit_count() for v in rr]) / (H.k * M),
    )
    if detail:
        return dict(w=ww, b=bb, z=z, p=core)
    return alt, (pp, H.full ^ (pp | W), W)


negative = None


def check(g, h, rows):
    global negative
    if F(g.u, g.k) > F(h.u, h.k):
        return check(h, g, trans(rows, len(h.G)))
    for i, row in enumerate(rows):
        assert covered(h.G, row) | union(rows[j] for j in bits(g.G[i])) == h.full
    cols = trans(rows, len(h.G))
    q, qs, qz = gather(g, h, rows)
    r, rs, rz = gather(h, g, cols)
    d = {key: [val, r[key]] for key, val in q.items()}
    for key in ("t", "x", "y", "PP"):
        d[key] = [q[key]]
    for key in ("token_product", "cross_z", "cross_rz"):
        d[key] = []
    M = g.k * h.k
    for rr, A, B, Az, Bz, Q, R in [
        (rows, qs, rs, qz, rz, q, r),
        (cols, rs, qs, rz, qz, r, q),
    ]:

        @lru_cache(None)
        def tokens(row, which):
            v = Bz if which == 0 else B[which]
            return sum((v[h] for h in bits(row)), F(0))

        for c in (2, 3, 4):
            for j in (2, 3, 4):
                cross = (
                    sum((p * tokens(row, j) for p, row in zip(A[c], rr) if p), F(0)) / M
                )
                uv = (
                    sum((p * tokens(row, 0) for p, row in zip(A[c], rr) if p), F(0)) / M
                )
                vu = sum((p * tokens(row, j) for p, row in zip(Az, rr) if p), F(0)) / M
                for name, val in zip(
                    ("token_product", "cross_z", "cross_rz"), (cross, uv, vu)
                ):
                    d[name].append(val)
                if (
                    c == j == 2
                    and cross * Q["t"] < Q["P"] * R["P"]
                    and negative is None
                ):
                    negative = (g.G, h.G, list(rows), cross, Q["P"] * R["P"] / Q["t"])
    d["mu_corr"] = [
        sum(
            (
                p * sum((rs[0][j] for j in bits(row)), F(0))
                for p, row in zip(qs[0], rows)
                if p
            ),
            F(0),
        )
        / M
    ]
    d["clip_corr"] = []
    for i in [0, -2, -3, -4]:
        for j in [0, -2, -3, -4]:
            if i == j == 0:
                continue
            subset = {
                row: sum((rs[j][h] for h in bits(row)), F(0)) for row in set(rows)
            }
            d["clip_corr"].append(
                sum((p * subset[row] for p, row in zip(qs[i], rows) if p), F(0)) / M
            )

    def layers(F0):
        full = F0.full
        out = []
        pack = []
        dom = []
        phi = []
        for i in range(4):
            if i == 0:
                P = F0.P
                gg = F0.k
            else:
                P = (full & -full) if F0.u == 1 else base.opt(F0.G, full, packing=True)
                if i == 1:
                    gg = len(F0.parts)
                elif len(F0.G) > 35:
                    # In the split examples each residual is an independent set
                    # of elements. Evaluate its set cover by bit-mask DP on stars
                    # plus pair centers (small residuals) or by exact branching.
                    gg = exact_cover(F0.G, full)
                else:
                    gg = base.opt(F0.G, full).bit_count()
            pack.append(F(P.bit_count(), F0.k))
            dom.append(F(gg, F0.k))
            phi.append((F0.phi if i == 0 else local_phi(F0.G, full) / F0.k))
            if i == 3:
                break
            seen = covered(F0.G, P) & full
            out.extend([P, seen ^ P])
            full ^= seen
        return out + [full], pack, dom, phi

    gr, gp, gd, gf = layers(g)
    hr, hp, hd, hf = layers(h)
    tags = ["p0", "b0", "p1", "b1", "p2", "b2", "tail"]
    for i, reg in zip(tags, gr):
        for j, dem in zip(tags, hr):
            d["layer_" + i + "_" + j] = [
                F(sum((rows[g] & dem).bit_count() for g in bits(reg)), M)
            ]
    for i in (2, 3):
        for part, u, v in [("pack", gp, hp), ("demand", gd, hd), ("phi", gf, hf)]:
            d["layer_" + part + str(i)] = [u[i], v[i]]
    for i in range(3):
        for j in range(7):
            key = "direction_p" + str(i) + "_" + tags[j]
            d[key] = [
                F(
                    sum(
                        (hr[j] & ~covered(h.G, rows[v])).bit_count()
                        for v in bits(gr[2 * i])
                    ),
                    M,
                ),
                F(
                    sum(
                        (gr[j] & ~covered(g.G, cols[v])).bit_count()
                        for v in bits(hr[2 * i])
                    ),
                    M,
                ),
            ]
    for name in ("partial_corr", "partial_v", "partial_h"):
        d[name] = []
    for i, j in [(0, 1), (1, 0), (1, 1)]:
        A = tuple(v / 2 for v in prev.fractional(g.G, g.W, 2)) if i else g.mu
        B = tuple(v / 2 for v in prev.fractional(h.G, h.W, 2)) if j else h.mu

        def weighted(rr, vec, op, dem):
            memo = {row: (dem & ~covered(op, row)).bit_count() for row in set(rr)}
            return sum((x * memo[row] for x, row in zip(vec, rr) if x), F(0)) / M

        memo = {row: sum((B[t] for t in bits(row)), F(0)) for row in set(rows)}
        d["partial_corr"].append(
            sum((v * memo[row] for v, row in zip(A, rows) if v), F(0)) / M
        )
        d["partial_v"].append(weighted(rows, A, h.G, h.W if j else h.full))
        d["partial_h"].append(weighted(cols, B, g.G, g.W if i else g.full))
    profiles = []
    for G, H, rr, cc0 in ((g, h, rows, cols), (h, g, cols, rows)):
        pp = prev.weighted_pack(H.G, H.u, [v.bit_count() for v in cc0], G.k)
        alt, masks = profile(G, H, rr, cc0, pp)
        profiles.append(masks)
        for name, val in alt.items():
            dest = name if name.startswith("scored_") else "alt_" + name
            if len(profiles) == 1:
                d[dest] = []
            d[dest].append(val)
    hp, gp = profiles
    d["scored_phiW"] = [
        F0.phi if mask == F0.full else local_phi(F0.G, mask) / F0.k
        for F0, mask in ((g, gp[2]), (h, hp[2]))
    ]
    d["scored_pxW"] = [
        F(restricted_pack(g.G, gp[0], g.u).bit_count(), g.k),
        F(restricted_pack(h.G, hp[0], h.u).bit_count(), h.k),
    ]
    for i, A in zip("abw", gp):
        for j, B in zip("abw", hp):
            d["scored_cell_" + i + j] = [
                F(sum((rows[g] & B).bit_count() for g in bits(A)), M)
            ]
    # Realize the two mean incidence packings by disjoint factor copies.
    families = []
    for G, H, rr, cc0, P in [(g, h, rows, cols, gp[0]), (h, g, cols, rows, hp[0])]:
        family = Counter(
            prev.isolated_pack(H.G, H.full ^ covered(H.G, rr[v])) for v in bits(P)
        )
        if not family:
            family[0] = 1
        denom = sum(family.values())
        pack_profiles = []
        for pp, num in family.items():
            alt, masks = profile(G, H, rr, cc0, pp)
            pack_profiles.append((alt, masks, F(num, denom)))
        families.append(pack_profiles)
    for i, group in enumerate(families):
        G, H = (g, h) if i == 0 else (h, g)
        for name in group[0][0]:
            key = "gen0_" + (
                name
                if name.startswith("scored_")
                else "next_" + {"PP": "pp", "r": "p"}.get(name, name)
            )
            d.setdefault(key, []).append(sum(v[name] * wt for v, mask, wt in group))
        # Counts add on replicated H components; row moments multiply the
        # two averaged counts, including the terms with different components.
        rr, cc0 = (rows, cols) if i == 0 else (cols, rows)
        obs = [(profile(G, H, rr, cc0, mask[0], True), wt) for v, mask, wt in group]
        avg = {
            key: [sum(wt * v[key][g] for v, wt in obs) for g in range(len(G.G))]
            for key in ("w", "b", "z", "p")
        }
        d["gen0_next_Pw"][-1] = dot(avg["w"], avg["p"]) / M
        d["gen0_next_Pb"][-1] = dot(avg["b"], avg["p"]) / M
        d["gen0_scored_zw"][-1] = dot(avg["w"], avg["z"]) / (H.k * M)
        other = families[1 - i]
        d.setdefault("gen0_scored_phiW", []).append(
            sum(
                (G.phi if mask[2] == G.full else local_phi(G.G, mask[2]) / G.k) * wt
                for v, mask, wt in other
            )
        )
        d.setdefault("gen0_scored_pxW", []).append(
            sum(
                F(restricted_pack(G.G, mask[0], G.u).bit_count(), G.k) * wt
                for v, mask, wt in other
            )
        )
    for i in range(3):
        for j in range(3):
            key = "gen0_scored_cell_" + "abw"[i] + "abw"[j]
            d[key] = [
                sum(
                    wx
                    * wy
                    * F(sum((rows[g] & ys[j]).bit_count() for g in bits(xs[i])), M)
                    for _, xs, wx in families[1]
                    for _, ys, wy in families[0]
                )
            ]
    from r3_curves import verify as verify_curves

    verify_curves(
        {(n, i): v for n, vals in d.items() for i, v in enumerate(vals)}, q["x"], q["y"]
    )
    checker = ExactRows(d)
    make(
        (q["x"], q["x"], q["y"], q["y"]),
        q["t"],
        floor_t=q["t"],
        inherited=True,
        checked=checker,
    )
    return 0


def fano_blocks(n):
    from itertools import combinations

    lines = [
        {7 * b + (j + i) % 7 for i in (0, 1, 3)} for b in range(n) for j in range(7)
    ]
    points = 7 * n
    blocks = lines + list(map(set, combinations(range(points), 2)))
    full = (1 << (points + len(blocks))) - 1
    R = (1 << points) - 1
    G = [1 << i for i in range(points)] + [full ^ R] * len(blocks)
    for j, S in enumerate(blocks, points):
        for i in S:
            G[j] |= 1 << i
            G[i] |= 1 << j
    G = tuple(G)
    h, Y, c = nested(G, R)
    assert h == [0, 0, n] and R.bit_count() - sum(c[0]) == F(7 * n, 3)
    assert sum(c[1]) == sum(c[2]) == 7 * n
    assert local_phi(G, R) == F(7 * n, 3) and local_phi(G, R, 1) == F(7 * n, 3)
    # A line covers at most 2j+1 points for j chosen lines in its copy.
    assert all(
        len(set().union(*subset)) <= 2 * len(subset) + 1
        for d in range(8)
        for subset in combinations(lines[:7], d)
    )
    assert 2 * (3 * n) <= 7 * n - sum(h) + Y.bit_count()
    if n == 1:
        f = prev.Factor(G, P=1 << points, k=3, mu=[F(1, 3)] * 7 + [F(0)] * len(blocks))
        h3 = prev.Factor(base.masks(nx.path_graph(3)))
        check(f, h3, base.make_D(f.G, h3.G, random.Random(11), "greedy"))
        check(f, f, base.make_D(f.G, f.G, random.Random(12), "delete"))
    return (3 * n, 7 * n, F(7 * n, 3), 0, 0)


@lru_cache(maxsize=16384)
def optimum_integer(G, demand=None, packing=False):
    # The original harness uses its integer solver on larger graphs. Verify the
    # returned objective by independent exact branching before using its answer.
    chosen = original_opt(G, demand, packing)
    n = len(G)
    R = (1 << n) - 1 if demand is None else demand
    if n <= 16 or not R:
        return chosen
    if packing:
        assert chosen & ~R == 0
        seen = 0
        for j in bits(chosen):
            assert not seen & G[j]
            seen |= G[j]
        conflicts = [covered(G, nb) for nb in G]

        @lru_cache(None)
        def number(S):
            if not S:
                return 0
            j = max(bits(S), key=lambda j: (S & conflicts[j]).bit_count())
            return max(number(S ^ (1 << j)), 1 + number(S & ~conflicts[j]))

        assert number(R) == chosen.bit_count()
    else:

        @lru_cache(None)
        def can(S, d):
            if not S:
                return True
            if not d or max((nb & S).bit_count() for nb in G) * d < S.bit_count():
                return False
            v = min(bits(S), key=lambda i: G[i].bit_count())
            return any(can(S & ~G[j], d - 1) for j in bits(G[v]))

        assert covered(G, chosen) & R == R and not can(R, chosen.bit_count() - 1)
    return chosen


original_opt = base.opt


def atlas_chunk(job):
    start, end = job
    base.opt = optimum_integer
    atlas = nx.graph_atlas_g()
    partners = [
        prev.Factor(base.masks(nx.path_graph(3))),
        prev.Factor(base.masks(nx.cycle_graph(4))),
    ]
    count = dem = 0
    for i in range(start, min(end, len(atlas))):
        if not len(atlas[i]):
            continue
        g = prev.Factor(base.masks(atlas[i]))
        h = partners[i % 2]
        check(g, h, base.make_D(g.G, h.G, random.Random(119 + i), "greedy"))
        count += 1
        dem += atlas_demands(g)
    return count, dem


def small_chunk(i):
    base.opt = optimum_integer
    atlas = [prev.Factor(base.masks(g)) for g in nx.graph_atlas_g() if 1 <= len(g) <= 4]
    pairs = allsets = 0
    g = atlas[i]
    for h in atlas[i:]:
        n = len(h.G)
        mask = base.opt(
            base.masks(nx.cartesian_product(base.graph_from(g.G), base.graph_from(h.G)))
        )
        check(g, h, [(mask >> (j * n)) & h.full for j in range(len(g.G))])
        pairs += 1
        if max(len(g.G), n) > 3:
            continue
        for pick in range(1, 1 << (len(g.G) * n)):
            rows = [(pick >> (j * n)) & h.full for j in range(len(g.G))]
            if all(
                covered(h.G, row) | union(rows[j] for j in bits(g.G[i])) == h.full
                for i, row in enumerate(rows)
            ):
                check(g, h, rows)
                allsets += 1
    return pairs, allsets


def named_chunk(i):
    base.opt = optimum_integer
    graphs = [prev.Factor(base.masks(v)) for v in base.families().values()]
    rng = random.Random(119 + i)
    count = 0
    for h in graphs[: i + 1]:
        for kind in ("greedy", "delete"):
            check(graphs[i], h, base.make_D(graphs[i].G, h.G, rng, kind))
            count += 1
    return count


def neg_example():
    g = prev.Factor((1, 10, 12, 14))
    h = prev.Factor((9, 14, 14, 15))
    rows = [8, 2, 4, 1]
    check(g, h, rows)
    q, w, z = gather(g, h, rows)
    r, b, rz = gather(h, g, trans(rows, 4))
    M = g.k * h.k
    zeros = tuple(
        sum((a[i] * v[j] for i, row in enumerate(rows) for j in bits(row)), F(0)) / M
        for a, v in ((w[2], b[2]), (w[2], rz), (z, b[2]))
    )
    assert zeros == (0, 0, 0) and q["P"] * r["P"] / q["t"] == F(1, 16)
    print(
        "four-vertex overlap example: three corrections 0, 0, 0; product of means 1/16",
        flush=True,
    )


def main():
    from concurrent.futures import ProcessPoolExecutor

    base.opt = optimum_integer
    with ProcessPoolExecutor(6) as pool:
        small = list(pool.map(small_chunk, range(18)))
        print(
            "small atlas optimal products",
            sum(v[0] for v in small),
            "exhaustive dominating sets",
            sum(v[1] for v in small),
            flush=True,
        )
        print(
            "named families 14, product dominating sets",
            sum(pool.map(named_chunk, range(14))),
            flush=True,
        )
        counts = list(pool.map(atlas_chunk, [(i, i + 40) for i in range(0, 1253, 40)]))
    print(
        "full atlas nonempty factors",
        sum(v[0] for v in counts),
        "demand subsets",
        sum(v[1] for v in counts),
        flush=True,
    )
    print(
        "local parameters: eight slopes, capped and uncapped optima, integral capacities 2, 3, 4",
        flush=True,
    )
    prev.check = check
    for m, a in [(5, 2), (8, 2), (9, 3)]:
        print(
            "split square m,arity,vertices,gamma,residual",
            m,
            a,
            *prev.hard(m, a),
            flush=True,
        )
    print("Fano cover, points, cap2 loss, cap3 loss, cap4 loss")
    for n in (1, 2):
        print("blocks", n, *fano_blocks(n), flush=True)
    neg_example()
    print("all exact graph comparisons passed", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the rational verifier with Python assertions enabled.")
    main()
