"""Check the moment identities and neighborhood budgets from their graph coordinates."""

from fractions import Fraction as F
from functools import lru_cache
from r1_stress import bits, covered
import r2_stress as prev
import r3_stress as old
from r3_certificates import SLOPES


@lru_cache(None)
def split_centers(graph, demand):
    n = len(graph)
    first = next(j for j, nb in enumerate(graph) if nb & ((1 << j) - 1))
    points = demand & ((1 << first) - 1)
    clique = range(first, n)
    big = [j for j in clique if (graph[j] & points).bit_count() >= 3]

    @lru_cache(None)
    def cost(idx, mask):
        if idx == len(big):
            return (mask.bit_count() + 1) // 2, ()
        best = cost(idx + 1, mask)
        j = big[idx]
        val, picks = cost(idx + 1, mask & ~graph[j])
        return min(best, (1 + val, (j,) + picks))

    val, chosen = cost(0, points)
    rem = points
    result = 0
    for j in chosen:
        result |= 1 << j
        rem &= ~graph[j]
    while rem:
        i = rem & -rem
        other = rem ^ i
        pair = i | (other & -other)
        j = next(j for j in clique if pair & ~graph[j] == 0)
        result |= 1 << j
        rem &= ~graph[j]
    if not result and demand:
        result = 1 << first
    assert not demand & ~covered(graph, result) and result.bit_count() == max(
        int(bool(demand)), val
    )
    return result


def family_profile(G, H, rows, cols, Q):
    # Partition G by Q, with H as the row graph in that census.
    if len(G.G) <= 35:
        return old.profile(H, G, cols, rows, Q)
    W = G.full ^ covered(G.G, Q)
    B = G.full ^ (Q | W)
    cs = split_centers(G.G, W)
    parts = old.base.partition(G.G, W, cs)
    M = H.k * G.k
    aa = [(r & Q).bit_count() for r in cols]
    ww = [(r & W).bit_count() for r in cols]
    bb = [r.bit_count() - a - w for r, a, w in zip(cols, aa, ww)]
    sets = [sum(1 << j for j, r in enumerate(cols) if r & part) for part in parts]
    msum = sum((H.full ^ covered(H.G, V)).bit_count() for V in sets)
    a, b, w = [F(sum(z), M) for z in (aa, bb, ww)]
    p = F(Q.bit_count(), G.k)
    f = F(len(parts), G.k)
    y = F(H.u, H.k)
    du = F(
        sum(aa) + sum(bb) - sum(sum(bool(r & G.G[h]) for h in bits(Q)) for r in cols), M
    )
    return dict(
        a=a,
        b=b,
        w=w,
        r=p,
        f=f,
        z=p + f - 1,
        B=2 * a + b - p * (2 - y),
        C=b + w - F(msum, M),
        E=2 * w + F(msum, M) - f * (2 - y),
        dup=du,
        O=w - F(sum(v.bit_count() for v in sets), M),
    ), (Q, B, W)


def verify(
    G,
    H,
    rows,
    cols,
    parts,
    packed,
    isol,
    eta_sets,
    j,
    eta,
    block,
    rem,
    touch,
    bad,
    counts,
    phi,
    phiW,
    rW,
    capture=0,
):
    n = len(rows)
    k = G.k
    l = H.k
    M = k * l
    s = len(parts)
    p = H.u
    left = [old.nested(G.G, R) for R in parts]
    blocks = [old.nested(G.G, R) for R in packed]
    survivor = [v[1] for v in left]
    core = {
        t: [sum(v[2][q][i] for v in left) for i in range(n)]
        for q, t in enumerate(("p", "r", "s"))
    }
    core["v"] = [sum(v[2][0][i] for v in blocks) for i in range(n)]
    vals = {}
    load = {}
    typ = []
    for i, row in enumerate(rows):
        a, b, w, d, du, miss, missW = counts(row)
        C = b + w - rem[i]
        O = w - touch[i]
        one = dict(
            a=a,
            b=b - du,
            w=touch[i],
            i=j[i],
            m=G.mu[i] * l,
            e=eta[i],
            Y=sum(mask >> i & 1 for mask in survivor),
            **{h: core[h][i] for h in core},
        )
        assert (
            0 <= one["i"] <= one["b"]
            and 0 <= one["v"] <= one["b"]
            and one["a"] + one["b"] <= p
        )
        assert (
            0 <= one["p"] <= one["r"] <= one["s"] <= rem[i]
            and 0 <= one["Y"] <= one["r"]
        )
        assert (
            one["w"] + one["s"] <= s
            and one["w"] + one["e"] <= s
            and one["i"] <= p + s - l + C + bad[i]
        )
        for h in ("p", "r", "s"):
            loss = rem[i] - one[h]
            assert one[h] + C + loss == one["b"] + one["w"] + du + O
            assert one[h] * b <= one["v"] * (b + w) + s * (b - one["v"])
            assert one[h] * b <= one["i"] * (b + w) + s * (b - one["i"])
            assert (
                2 * one[h] * b
                <= (s + p) * b - p * one["i"] + one["i"] * b + 2 * s * du + p * O
            )
            for tok, cap, extra in ((a, p, 0), (b, p, du), (w, s, O)):
                clip = F(l + p + s - l, 2)  # (1+z)l/2
                assert (
                    one[h] * tok
                    <= clip * tok + F(cap * (O + du), 2) + max(0, s - clip) * extra
                )
        # All moment-matrix rows are products of the nonnegative slacks above,
        # their exact linear identities, and squares of rational row coordinates.
        for h, v in one.items():
            vals.setdefault(h, []).append(v)
        typ.append((a, b, w, d))
    MA = sum(rem[i] for i in bits(G.P))
    ZA = sum(touch[i] for i in bits(G.P))
    sa = sum(block[i] for i in bits(G.P))
    aa = sum(typ[i][0] for i in bits(G.P))
    Bmask = G.full ^ (G.P | G.W)
    assert sum(j[i] for i in bits(Bmask)) <= min(
        G.u * p - aa - sa, sum(typ[i][0] for i in bits(Bmask))
    )
    assert sum(eta[i] for i in bits(Bmask)) <= min(
        G.u * s - ZA - MA, sum(typ[i][2] for i in bits(Bmask))
    )
    for tag, q in [("p", 2), ("r", 3), ("s", 4)]:
        assert sum(vals[tag][i] for i in bits(G.full ^ G.W)) <= q * (G.u * s - ZA) - (
            q - 1
        ) * sum(eta[i] for i in bits(G.P))
    assert sum(vals["v"][i] for i in bits(G.full ^ G.W)) <= 2 * (G.u * p - aa) - sum(
        j[i] for i in bits(G.P)
    )
    assert sum(vals["m"][i] for i in bits(G.full ^ G.W)) <= G.u * l
    for tag in ("p", "m", "i", "e", "Y"):

        @lru_cache(None)
        def nload(nb):
            return sum(vals[tag][v] for v in bits(nb))

        load[tag] = [nload(nb) - vals[tag][i] for i, nb in enumerate(G.G)]
        for i, v in enumerate(load[tag]):
            bound = {
                "p": 2 * (s - touch[i]) - eta[i] - vals["p"][i],
                "m": l - vals["m"][i],
                "i": p - typ[i][0] - block[i],
                "e": s - touch[i] - rem[i],
                "Y": s - touch[i] - vals["Y"][i],
            }[tag]
            assert 0 <= v <= bound
        for token in (2, 3):
            # In a sum over centers and W, a token in a center row has no open edge to a receiver.
            sel = G.P | G.W
            selected = [vals[tag][i] if sel >> i & 1 else 0 for i in range(n)]
            assert all(
                not sum(selected[j] for j in bits(G.G[i] ^ (1 << i))) for i in bits(G.P)
            )
            need = sum(
                vals[tag][i] * counts(row)[5 + (token == 2)]
                for i, row in enumerate(rows)
                if sel >> i & 1
            )
            supply = sum(
                typ[i][token] * load[tag][i] for i in range(n) if not (G.P >> i & 1)
            )
            assert need <= supply
    from r4_check_exchange import families

    families(
        G,
        H,
        rows,
        cols,
        parts,
        packed,
        isol,
        eta_sets,
        survivor,
        [sum(v[0]) for v in left],
        typ,
        bad,
    )
    from r4_check_overlap import verify as check_overlap

    check_overlap(G, H, rows, typ, vals, rem, touch, bad, counts, phi, phiW, rW, isol)
    from r4_check_bins import verify as check_bins

    check_bins(G, H, rows, vals, typ, rem, touch, bad, counts, phi, phiW, rW)
    # Verify the packing-family argument before averaging: each packing is an ordinary
    # graph packing. The empty family contributes zero to every averaged inequality.
    for Q in set(isol + eta_sets + survivor):
        pack_profile, regions = family_profile(G, H, rows, cols, Q)
        a = pack_profile["a"]
        b = pack_profile["b"]
        W = pack_profile["w"]
        fq = pack_profile["f"]
        pq = pack_profile["r"]
        z = pack_profile["z"]
        B = pack_profile["B"]
        C = pack_profile["C"]
        E = pack_profile["E"]
        D = pack_profile["dup"]
        O = pack_profile["O"]
        t = F(sum(rr.bit_count() for rr in rows), M)
        y = F(p, l)
        x = F(G.u, k)
        cost = F(sum(typ[i][0] for i in range(n)), M)
        ja = F(sum(typ[i][0] for i in bits(Q)), M)
        jw = F(sum(typ[i][2] for i in bits(Q)), M)
        oa = F(sum(typ[i][0] for i in bits(regions[1])), M)
        assert 2 * B + C + E + (2 - y) * z == 3 * t - 2 + y - (2 - y) * pq + a
        assert 2 * cost <= (1 + z) * y + ja + C + O + D
        assert ja + oa <= y * pq + D
        assert (2 - y) * pq - 2 * a + B == b
        for K, c in SLOPES:
            assert b + K * a >= K * (1 - y / 2 - c * phi / l) * pq
            assert (2 * K - 3) * a + 3 * t - 2 + y >= (
                2 * K * (1 - y / 2 - c * phi / l) - (2 - y)
            ) * pq
        aa = F(sum(typ[i][2] for i in range(n)), M)
        for K, c in SLOPES:
            assert (
                K * (W - cost + ja + oa) + aa - jw
                >= K * (F(s, l) - F(rW, 2 * l) - c * phiW / l) * fq
            )
        if len(G.G) > 35 or len(H.G) > 35:
            # For these analytic split examples the full product is densely tokenized.
            # Every packing has nonnegative score and the empty packing costs 2y.
            score = 2 * y
        else:
            Qmin = prev.weighted_pack(H.G, p, [col.bit_count() for col in cols], k)
            score = F(sum(cols[h].bit_count() for h in bits(Qmin)), M) + 2 * (
                y - F(Qmin.bit_count(), l)
            )
        Lmax = (1 + 2 * x) / 2
        assert pq * score <= t * z + Lmax * C + 2 * (B - D) + x * (D + O) / 2

    from r4_check_hou import facts as hou_facts

    hou = hou_facts(G, H, rows, typ, vals, touch)
    if capture:
        from r4_check_wiring import physical

        return physical(
            G, H, rows, typ, vals, rem, touch, bad, counts, phi, phiW, rW, capture, hou
        )
