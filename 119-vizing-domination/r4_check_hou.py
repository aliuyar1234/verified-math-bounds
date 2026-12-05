"""Construct and test the localized integer residual covers in actual products."""

from fractions import Fraction as F
from r1_stress import bits
from r4_check_layers import layers


def layout(G, levels):
    lev = layers(G, levels)
    masks = {}
    for i, (current, allowed, *_) in enumerate(lev[:-1]):
        nxt, allowed_next, *_ = lev[i + 1]
        Q = allowed ^ allowed_next
        masks["p" + str(i)] = Q
        masks["b" + str(i)] = current & ~(nxt | Q)
    masks["tail"] = lev[-1][0]
    return lev, masks


def facts(G, H, rows, typ, vals, touch, levels=4):
    k, l = G.k, H.k
    p, s = H.u, len(H.parts)
    target = l - p
    w = [r[2] for r in typ]
    load = [sum(w[j] for j in bits(nb)) for nb in G.G]
    u = [0] * len(rows)
    selected = 0
    for i in sorted(range(len(rows)), key=load.__getitem__):
        if load[i] >= target or G.G[i] & selected:
            continue
        selected |= 1 << i
        for h in bits(H.P):
            nb = H.G[h]
            available = sum((rows[j] & nb).bit_count() for j in bits(G.G[i]))
            u[i] += min((rows[i] & (nb ^ (1 << h))).bit_count(), available - 1)
    A = sum(a + b for a, b, _, _ in typ) - k * p
    assert sum(u) <= A and all(0 <= q <= r[1] for q, r in zip(u, typ))
    src = [n + v for n, v in zip(w, u)]
    assert all(sum(src[j] for j in bits(nb)) >= target for nb in G.G)
    kept = [a + b - U for (a, b, _, _), U in zip(typ, u)]
    assert all(sum(kept[j] for j in bits(nb)) >= p for nb in G.G)
    lev, rows_table = layout(G, levels)
    _, cols_table = layout(H, levels)
    classes = {"a": G.P, "b": G.full ^ (G.P | G.W), "w": G.W}

    def reg(vec, mask):
        return sum(vec[i] for i in bits(mask))

    def dot(v, w, mask):
        return sum(v[i] * w[i] for i in bits(mask))

    for j, (R, allowed, _, pack, mu) in enumerate(lev):
        assert reg(src, allowed) >= target * sum(mu) and reg(kept, allowed) >= p * sum(
            mu
        )
        if j < levels:
            mask = rows_table["p" + str(j)]
            for h in range(j + 1):
                mask |= rows_table["b" + str(h)]
            assert reg(src, mask) >= target * pack and reg(kept, mask) >= p * pack
    info = {}
    aux = {}
    grid = {}
    den = k * l
    info["A"] = F(A, den)
    for j, (_, _, _, pack, mu) in enumerate(lev):
        if j >= 2:
            info["layer_pack" + str(j)] = F(pack, k)
            info["layer_phi" + str(j)] = sum(mu) / k
    for tag, mask in rows_table.items():
        aux["r4_cover_u_" + tag] = [F(reg(u, mask), den)]
        for col, part in cols_table.items():
            grid["layer_" + tag + "_" + col] = F(
                sum((rows[i] & part).bit_count() for i in bits(mask)), den
            )
    for tag, vt, big, cap in [
        ("mu", "m", l, F(l, 2)),
        ("inc", "i", p, p),
        ("e", "e", s, s),
        ("Y", "Y", s, s),
        ("v", "v", 2 * p, p),
        ("core", "p", 2 * s, s),
    ]:
        v = vals[vt]
        sup = {}
        own = {}
        for c, mask in classes.items():
            own[c] = dot(v, src, mask)
            sup[c] = big * reg(src, mask)
            if tag in ("core", "e", "Y"):
                sup[c] -= (2 if tag == "core" else 1) * dot(touch, w, mask)
            if tag == "core":
                sup[c] -= dot(vals["e"], w, mask)
            if tag == "v":
                sup[c] -= dot(vals["i"], w, mask)
            aux["r4_cover_own_" + tag + c] = [F(dot(v, u, mask), den * l)]
        assert target * reg(v, classes["a"]) <= own["a"] + cap * reg(src, classes["b"])
        assert target * reg(v, classes["w"]) <= sup["b"] - own["b"] + sup["w"]
        assert (
            target * reg(v, classes["a"] | classes["w"])
            <= own["a"] + sup["b"] - own["b"] + sup["w"]
        )
        packed = {c: reg(kept, mask) for c, mask in classes.items()}
        own = {c: dot(v, kept, mask) for c, mask in classes.items()}
        assert p * reg(v, classes["a"]) <= own["a"] + cap * packed["b"]
        assert p * reg(v, classes["w"]) <= big * (packed["b"] + packed["w"]) - own["b"]
        assert (
            p * reg(v, classes["a"] | classes["w"])
            <= own["a"] + big * (packed["b"] + packed["w"]) - own["b"]
        )
    return info, aux, grid
