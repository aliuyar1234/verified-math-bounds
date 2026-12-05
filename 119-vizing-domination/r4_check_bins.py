"""Evaluate the per-bin requirements on their actual graph witnesses."""

from fractions import Fraction as F
from functools import lru_cache
from r1_stress import covered
from r3_certificates import SLOPES
from r4_slopes import EXTRA
from r3_bins import edges
import r3_stress as old


def verify(G, H, rows, vals, typ, rem, touch, bad, counts, phi, phiW, rW):
    l = H.k
    p, s = H.u, len(H.parts)
    z = p + s - l
    n = len(rows)
    full = [counts(row)[5] for row in rows]
    W = [counts(row)[6] for row in rows]

    @lru_cache(None)
    def credit(row):
        miss = H.W & ~covered(H.G, row)
        return old.local_phi(H.G, miss) if miss else F(0)

    local = [credit(row) for row in rows]
    defects = []
    for i, row in enumerate(rows):
        a, b, w, d = typ[i]
        j = vals["i"][i]
        q = vals["p"][i]
        C = b + w - rem[i]
        O = w - touch[i]
        D = b - vals["b"][i]
        loss = rem[i] - q
        defects.append((C, O, D, loss))
        # Nonnegative factors of the same-bin product inequalities, in integer token units.
        Y = vals["Y"][i]
        assert min(p - a - (b - D), b - D - j, s - (w - O) - q, s - (w - O) - Y) >= 0
        assert (
            min(
                z + C + bad[i] - j,
                s + C - 2 * (w - O) - (b - D) - O - D,
                q + loss - Y,
                l + z + D + O - a - 2 * q,
                j - bad[i],
            )
            >= 0
        )
        for key in ("e", "Y", "v"):
            u = vals[key][i]
            cap = p if key == "v" else s
            assert u <= (b - D if key == "v" else q + loss)
            for tok, cost, extra in ((a, p, 0), (b, p, D), (w, s, O)):
                assert u * tok <= cost * u + cap * extra
                if key != "v":
                    assert u * tok <= q * tok + cost * loss + cap * extra
            assert u * (a + b) <= p * u + cap * D
            assert u * (2 * w + b) <= s * u + cap * (C + O)
        for key in ("p", "m", "i", "e", "Y", "v"):
            u = vals[key][i]
            assert u * full[i] + u * a + u * b >= u * (W[i] + p)
            cap = {"p": s, "m": F(l, 2), "i": p, "e": s, "Y": s, "v": p}[key]
            assert u * (full[i] + a) + cap * C >= u * (W[i] + p - z)
        for miss, cost, cover, rho, credit in [
            (full[i], d, l, p, phi),
            (W[i], b + w, s, rW, local[i]),
        ]:
            assert miss + cost >= cover
            for K, c in SLOPES:
                assert (1 + K * c / 2) * miss + K * cost >= K * (cover - F(rho, 2))
                assert (1 + K / 2) * miss + K * cost + K * c * credit >= K * cover
        assert 2 * local[i] <= W[i]
        for K, c in SLOPES:
            assert W[i] + K * (b + w) + K * (1 + c) * local[i] >= K * s
        assert 0 <= local[i] <= phiW
    # Bin the same vertices as the code. Each positive slope may be chosen
    # independently on each bin. All moments are kept in integer row units here.
    for subdivisions in (6, 12):
        cuts = edges(subdivisions)
        groups = {}
        for i in range(n):
            group = "a" if G.P >> i & 1 else "w" if G.W >> i & 1 else "b"
            level = next(j for j, hi in enumerate(cuts[1:]) if vals["p"][i] <= hi * l)
            groups.setdefault((group, level), []).append(i)
        for (_, level), ids in groups.items():

            def dot(t, u=None):
                return sum(t[i] * (1 if u is None else u[i]) for i in ids)

            lo, hi = cuts[level : level + 2]
            aa = [typ[i][0] for i in range(n)]
            bb = [typ[i][1] for i in range(n)]
            ww = [typ[i][2] for i in range(n)]
            dd = [typ[i][3] for i in range(n)]
            C = sum(defects[i][0] for i in ids)
            O = sum(defects[i][1] for i in ids)
            loss = sum(defects[i][3] for i in ids)
            I = dot(vals["i"])
            jb = dot(vals["i"], bb)
            jw = dot(vals["i"], ww)
            ja = dot(vals["i"], aa)
            zw = dot(touch, ww)
            assert (
                jb * zw >= max(0, jw - p * O) ** 2
                and jb * p * sum(aa[i] for i in ids) >= ja**2
                and len(ids) * jb >= I**2
            )
            for key in ("p", "m", "i", "e", "Y", "v"):
                u = vals[key]
                mass = dot(u)
                cap = {"p": s, "m": F(l, 2), "i": p, "e": s, "Y": s, "v": p}[key]
                own = dot(u, bb) + dot(u, ww)
                assert lo * l * mass <= own <= hi * l * mass + cap * (C + loss)
                for K, c in (*SLOPES, *EXTRA):
                    assert (
                        dot(u, full) + K * dot(u, dd)
                        >= K * (l - F(p, 2) - c * phi) * mass
                    )
                    assert dot(u, W) + K * own >= K * (
                        (s - F(rW, 2)) * mass - c * dot(u, local)
                    )

    def moment(v, Q):
        return sum(a * b for a, b in zip(v, Q))

    costs = [list(t) for t in zip(*typ)]
    a, b, w, d = costs
    O = sum(v[1] for v in defects)
    C = sum(v[0] for v in defects)
    q, j, eta, block, mu = map(vals.get, ("p", "i", "e", "v", "m"))
    pw = moment(q, w)
    pb = moment(q, b)
    zw = moment(touch, w)
    ZC = moment(touch, [v[0] for v in defects])
    assert moment(q, W) <= 2 * s * sum(w) - 2 * zw - moment(eta, w) - pw
    assert moment(q, W) <= 2 * s * (
        sum(w) + sum(b) + O
    ) - 3 * pw - 2 * pb - 2 * ZC - moment(eta, w)
    assert moment(q, full) <= 2 * s * sum(d) - 3 * moment(q, d) + 2 * (l + z) * (
        sum(b) + O
    ) + 2 * s * C - moment(eta, d)
    assert moment(j, W) <= p * sum(w) - moment(a, w) - moment(block, w)
    assert moment(j, full) <= p * sum(d) - moment(a, d) - moment(block, d)
    for rank, key in ((3, "r"), (4, "s")):
        qv = vals[key]
        for target, tokens in ((W, w), (full, d)):
            assert moment(qv, target) <= rank * s * sum(tokens) - rank * moment(
                touch, tokens
            ) - (rank - 1) * moment(eta, tokens) - moment(qv, tokens)
        subs = [vals["p"], vals["Y"]] if rank == 3 else [vals["r"]]
        for sub in subs:
            for i, (r0, r1) in enumerate(zip(qv, sub)):
                v0 = r0 - r1
                assert v0 >= 0
                for K, c in SLOPES:
                    assert v0 * (full[i] + K * d[i]) >= v0 * K * (l - F(p, 2) - c * phi)
                    assert v0 * (W[i] + K * (b[i] + w[i])) >= v0 * K * (
                        s - F(rW, 2) - c * phiW
                    )
    for target, deg in [(W, w), (full, d)]:
        assert moment(block, target) <= 2 * p * sum(deg) - 2 * moment(a, deg) - moment(
            j, deg
        ) - moment(block, deg)
        assert moment(mu, target) <= l * sum(deg) - moment(mu, deg)
