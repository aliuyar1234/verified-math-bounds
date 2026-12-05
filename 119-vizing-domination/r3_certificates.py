"""Exact outer relaxations for the round-three domination bounds."""

from fractions import Fraction as F
import argparse
from r2_certificates import LP, Expr, EmptyBox as EmptyBox

SLOPES = (
    (F(2), F(0)),
    (F(3), F(1, 3)),
    (F(7, 2), F(3, 7)),
    (F(4), F(15, 28)),
    (F(91, 22), F(51, 91)),
    (F(5), F(139, 91) - F(4, 5)),
    (F(6), F(139, 91) - F(4, 5) + F(1, 6)),
    (F(7), F(139, 91) - F(4, 5) + F(1, 6) + F(1, 7)),
)


# The slope 3 bound also has a stronger version with an integral 2-packing.
def make(
    box,
    T,
    refined=None,
    floor_t=F(2, 3),
    inherited=False,
    modes=("cores", "local", "cross"),
    checked=None,
    layers=3,
    bins=6,
    scored=True,
    generations=1,
    bin_incidence=True,
    strong_credit=True,
):
    import r2_certificates as old

    if inherited:
        m = checked if checked is not None else old.make(box, T, refined, floor_t)

        def get(name, side=0):
            if checked is not None:
                return m.constant(m.data[name][side])
            i = [i for i, n in enumerate(m.names) if n == name][side]
            return Expr(m, {i: F(1)}, *m.bounds[i])

        t, x, y = (get(n) for n in ("t", "x", "y"))
    else:
        m = LP(refined)
        t = m.var("t", floor_t, T)
        x = m.var("x", box[0], box[1])
        y = m.var("y", box[2], box[3])
    e = 3 * t - 2
    m.ge(y, x)
    m.ge(e, y - x)
    ge, eq = m.ge, m.equal

    def side(x, y, i):
        cap = max(0, 3 * T - 2 + x.hi - y.lo)

        def var(n, lo, hi):
            return m.var(n, lo, max(lo, hi))

        if inherited:
            q = {
                n: get(n, i)
                for n in (
                    "A",
                    "B",
                    "C",
                    "E",
                    "O",
                    "dup",
                    "a",
                    "b",
                    "w",
                    "z",
                    "f",
                    "L",
                    "defect",
                    "phi",
                    "mu",
                    "loss",
                    "S",
                    "P",
                    "Pw",
                    "Pb",
                    "Pa",
                    "savings",
                )
            }
        else:
            q = {n: var(n, 0, cap) for n in ("A", "B", "C", "E", "savings")}
            q.update({n: var(n, 0, cap / 2) for n in ("O", "dup")})
            q["z"] = var("z", 0, min(y.hi, cap / (2 - x.hi)))
            q["f"] = var("f", 1 - y.hi, min(1, 1 - y.lo + q["z"].hi))
            eq(q["f"], 1 - y + q["z"])
            eq(q["A"] + q["B"] + q["C"] + q["E"] + (2 - x) * q["z"], e + x - y)
            ge(q["A"], q["dup"])
            ge(q["B"], q["dup"])
            ge(q["E"], 2 * q["O"] + q["savings"])
            q["a"] = var("a", 0, min(T, y.hi * (1 - x.lo) + cap))
            eq(q["a"], y * (1 - x) + q["B"] - q["A"])
            q["b"] = var("b", 0, min(T, y.hi * x.hi + 2 * cap))
            eq(q["b"], y * x + 2 * q["A"] - q["B"])
            q["w"] = var("w", 0, T - y.lo)
            eq(q["w"], t - y - q["A"])
            q["L"] = var("L", (1 + y.lo) / 2, (1 + y.hi + q["z"].hi) / 2)
            eq(q["L"], (1 + y + q["z"]) / 2)
            q["defect"] = var("defect", 0, cap)
            eq(q["defect"], q["O"] + q["C"] + q["dup"])
            q["phi"] = var("phi", x.lo / 2, T)
            ge(t, q["phi"])
            q["mu"] = var("mu", 0, T / 2)
            ge(q["L"] * q["phi"] + q["defect"] / 4, q["mu"])
            ge((1 + q["z"]) * q["phi"] + (q["a"] + q["defect"]) / 2, 2 * q["mu"])
            q["loss"] = var("loss", 0, min(T, F(7, 3) * cap))
            ge(F(7, 3) * q["savings"], q["loss"])
            q["S"] = var("S", 0, T)
            eq(q["S"], t - q["a"] - q["C"] - q["loss"])
            q.update({n: var(n, 0, T) for n in ("P", "Pw", "Pb", "Pa")})
            eq(q["P"], q["Pw"] + q["Pb"] + q["Pa"])
        q.update(x=x, y=y, limit=T)
        if inherited:
            q["boost"] = get("boost", i)
        h5 = var("h5", 0, cap)
        h4 = var("h4", 0, cap)
        h3 = var("h3", 0, cap)
        eq(q["savings"], h5 + h4 + h3)
        # Natural nested cores on the residual after all >=5 and then 4 removals.
        ge(F(5, 3) * h5 + 2 * h4 + F(7, 3) * h3, q["loss"])
        cores = {2: (q["S"], q["P"], q["Pw"], q["Pb"], q["Pa"])}
        if "cores" in modes:
            for c, limit in [(3, F(5, 3) * h5 + 2 * h4), (4, F(5, 3) * h5)]:
                loss = var("loss" + str(c), 0, min(T, 2 * cap))
                ge(limit, loss)
                S = var("S" + str(c), 0, T)
                eq(S, t - q["a"] - q["C"] - loss)
                P, Pw, Pb, Pa = [
                    var(n + str(c), 0, upper)
                    for n, upper in [
                        ("P", T),
                        ("Pw", q["w"].hi),
                        ("Pb", q["b"].hi),
                        ("Pa", q["a"].hi),
                    ]
                ]
                eq(P, Pw + Pb + Pa)
                for hi, lo in zip((S, P, Pw, Pb, Pa), cores[c - 1]):
                    ge(hi, lo)
                cores[c] = (S, P, Pw, Pb, Pa)
        q["rhoW"] = var("rhoW", 0, x.hi)
        ge(x, q["rhoW"])
        q["phiW"] = var("phiW", 0, q["phi"].hi)
        ge(q["phi"], q["phiW"])
        ge(2 * q["phiW"], q["rhoW"])
        q["cores"] = cores
        # Fractional cores on residuals of the packed *columns*.
        vb = var("bs", 0, q["b"].hi)
        ge(q["b"], vb)
        ge(vb, q["b"] - F(7, 3) * q["B"])
        vm = var("bm", 0, y.hi * T)
        va, vb0, vw = [var("bv" + j, 0, y.hi * q[j].hi) for j in ("a", "b", "w")]
        eq(vm, va + vb0 + vw)
        q["block"] = (vb, vm, vw, vb0, va)
        for val, j in [(va, "a"), (vb0, "b"), (vw, "w")]:
            ge(y * q[j], val)
        ge(y * vb + y * q["dup"], va + vb0)
        ge(q["f"] * vb + y * (q["C"] + q["O"]), 2 * vw + vb0)
        ge((1 + q["z"]) * vb + va + y * q["defect"], 2 * vm)
        for c, (S, P, Pw, Pb, Pa) in cores.items():
            f = q["f"]
            ge(c * f * q["phi"], S)
            ge(q["y"] * S + f * q["dup"], Pa + Pb)
            ge(f * S + f * (q["C"] + q["O"]), 2 * Pw + Pb)
            ge((1 + q["z"]) * S + Pa + f * q["defect"], 2 * P)
            for a, j in [(Pa, "a"), (Pb, "b"), (Pw, "w")]:
                ge(f * q[j], a)
        return q

    a, b = side(x, y, 0), side(y, x, 1)
    # Joint table on the two partitions (row factor first).
    names = ("a", "b", "w")
    cells = {
        (i, j): m.var("cell_" + i + j, 0, min(b[i].hi, a[j].hi))
        for i in names
        for j in names
    }
    for i in names:
        eq(sum(cells[i, j] for j in names), b[i])
        eq(sum(cells[j, i] for j in names), a[i])
    if inherited:
        eq(cells["a", "a"], get("PP"))
    ge(cells["a", "a"] + cells["a", "b"] + cells["b", "a"], x * y)
    for q, r in [(a, b), (b, a)]:
        q["cparts"] = [m.var("C_" + i, 0, min(q["C"].hi, r[i].hi)) for i in names]
    for q, r in [(a, b), (b, a)]:
        f = q["f"]
        L = q["L"]
        D = q["defect"]
        y = q["y"]
        W = q["w"]
        B = q["b"]
        O = q["O"]
        cell = lambda i, j: cells[i, j] if q is a else cells[j, i]
        ge(q["x"] * y + q["dup"], cell("a", "a") + cell("a", "b"))
        # Partial product on W_G x W_H. Retain the actual location of
        # row credit C rather than charging center tokens twice.
        cpart = q["cparts"]
        eq(sum(cpart), q["C"])
        if inherited:
            eq(cpart[0], get("CP", 0 if q is a else 1))
        for i, ci in zip(names, cpart):
            ge(cell(i, "b") + cell(i, "w"), ci)
        for K, ck in SLOPES:
            target = K * (r["f"] - q["x"] / 2 - ck * q["phi"])
            ge(
                K * (W - cell("a", "w")) + cell("w", "b") + cell("w", "w") - cpart[2],
                target * f,
            )
            ge(K * (q["a"] - cell("a", "a")) + cell("w", "b"), target * y)
        # Both packing terms in a localized demand inequality can be restricted.
        for K, ck in SLOPES:
            target = K * (r["f"] - q["rhoW"] / 2 - ck * q["phiW"])
            ge(
                K * (W - cell("a", "w")) + cell("w", "b") + cell("w", "w") - cpart[2],
                target * f,
            )
            ge(K * (q["a"] - cell("a", "a")) + cell("w", "b"), target * y)
            target = K * (f - r["rhoW"] / 2 - ck * r["phiW"])
            ge(
                W
                + (K - 1) * f * q["phi"] / 2
                + (K + 1) * B / 4
                + (K - 1) * (q["C"] + O) / 4,
                target * q["phi"],
            )
            for c, (S, P, Pw, Pb, Pa) in q["cores"].items():
                ge(c * f * (W + B + O) + (K - 1 - c) * Pw + (K - c) * Pb, target * S)
            ge(
                W
                - cell("a", "w")
                + (K - 1) * f * q["phiW"] / 2
                + (K + 1) * cell("w", "b") / 4
                + (K - 1) * (cpart[2] + O) / 4,
                target * q["phiW"],
            )
            equ = K * (1 - y / 2 - ck * r["phi"]) - (K - 1) * L
            ge(t - r["a"] + (K - 1) * (cpart[2] + O + q["dup"]) / 4, equ * q["phiW"])
        for c, (S, P, Pw, Pb, Pa) in q["cores"].items():
            loss = t - q["a"] - q["C"] - S
            ge(c * f * q["phiW"] + loss + cpart[2], cell("w", "b") + cell("w", "w"))
        ge(2 * y * q["phiW"] + F(7, 3) * q["B"], cell("w", "b"))
        # Restricted packing numbers sharpen every pair cover supported in W.
        rx = q["rhoW"]
        ry = r["rhoW"]
        target = 2 * r["f"] - rx
        ge(
            2 * (W - cell("a", "w")) + cell("w", "b") + cell("w", "w") - cpart[2],
            target * f,
        )
        ge(2 * (q["a"] - cell("a", "a")) + cell("w", "b"), target * y)
        # Repartition the remaining W_H demand around a maximum packing in it.
        ca, cb, cw = [m.var("inner_" + i, 0, cell(i, "w").hi) for i in names]
        for j, i in zip((ca, cb, cw), names):
            ge(cell(i, "w"), j)
        score = ca + cb + cw
        boost = get("boost", 1 if q is a else 0) if inherited else 0
        ge(score, (2 - q["x"] + boost) * ry - e - q["x"])
        if inherited:
            si = 0 if q is a else 1
            ge(score + 2 * (y - ry), get("alt_a", si) + 2 * (y - get("alt_r", si)))
        # These packed columns are disjoint from the originally packed columns.
        # Their row credits in the opposite census must come from its W class.
        ge((1 + r["z"]) * ry + ca + r["cparts"][2] + r["dup"] + r["O"], 2 * score)
        ge(r["L"] * ry + (r["cparts"][2] + r["dup"] + r["O"]) / 2, score)
        ge(q["x"] * ry + r["dup"], ca + cb)
        for K, ck in SLOPES:
            ge(t - q["a"] + (K - 1) * score, K * (1 - q["x"] / 2 - ck * q["phi"]) * ry)
            ge(
                cell("w", "w") + cell("w", "b") + (K - 1) * cw + K * cb,
                K * (r["f"] - rx / 2 - ck * q["phi"]) * ry,
            )
        # Every inner packed block needs f' units of distinct row coverage.
        bb = m.var("inner_open_W", 0, cell("w", "w").hi)
        border = m.var("inner_open_B", 0, cell("w", "b").hi)
        ge(cell("w", "b"), border)
        ge(cell("w", "w"), bb + cw)
        ge(cb + cw + bb + border, r["f"] * ry)
        ge(2 * (cb + cw) + bb + border, target * ry)
        ge(
            2 * (W - cell("a", "w") - cb - cw - bb)
            + cell("w", "b")
            + cell("w", "w")
            - cw,
            target * (f - ry),
        )
        # A packed center row must find each of its nonmissed W-parts in its
        # own disjoint block. Count distinct columns only once per part.
        ge(
            cell("a", "w")
            + cell("b", "w")
            + cell("a", "b")
            + cell("a", "w")
            - cpart[0],
            q["x"] * f,
        )
        # A local half-capped optimum on the remaining undominated W vertices.
        weights = {0: (q["phi"], q["mu"], F(1, 2))}
        for c, (S, P, *_) in q["cores"].items():
            weights[c] = (S, P, (1 + q["z"]) / 2)
        for c, (mass, moment, cut) in weights.items():
            V = m.var("local" + str(c), 0, min(T, mass.hi) * T)
            ge(mass * r["phi"], V)
            exc = m.var("excluded" + str(c), 0, T * T)
            # All opposite partition centers are excluded, for every row demand.
            ge(exc, mass * q["a"])
            if "cross" in modes:
                for j, (Sp, Pp, *_) in r["cores"].items():
                    U = (1 + r["z"]) / 2
                    excess_r = r["f"] * (r["O"] + r["dup"])
                    # expectation of the product on tokens, clamped to physical ranges
                    excess_q = q["f"] * (q["O"] + q["dup"]) if c else 0
                    ge(
                        exc,
                        U * moment
                        + cut * Pp
                        - cut * U * t
                        - U * excess_q
                        - cut * excess_r,
                    )
            if "local" in modes:
                for j, cj in SLOPES:
                    K1 = j * (1 - q["x"] / 2 - cj * q["phi"])
                    ge(
                        (t + (j - 1) * r["defect"] / 4) * mass - exc,
                        (K1 - (j - 1) * r["L"]) * V,
                    )
                    ge(
                        (t + (j - 1) * (r["a"] + r["defect"]) / 4) * mass - exc,
                        (K1 - (j - 1) * (1 + r["z"]) / 2) * V,
                    )
            for K, ck in SLOPES:
                target = (
                    K * (r["f"] - q["rhoW"] / 2 - ck * q["phiW"]) - (K - 1) * r["f"] / 2
                )
                upper = mass * (
                    r["w"]
                    - cell("w", "a")
                    + (K + 1) * cell("b", "w") / 4
                    + (K - 1) * (r["cparts"][2] + r["O"]) / 4
                )
                ge(upper, target * V)
                ge(mass * r["phiW"], V)
            for K, ck in SLOPES:
                target = K * (f - y / 2) * mass - K * ck * V
                if c:
                    _, P, Pw, Pb, Pa = q["cores"][c]
                    ge(c * f * (W + B + O) + (K - 1 - c) * Pw + (K - c) * Pb, target)
                else:
                    ge(
                        W
                        + (K - 1) * f * mass / 2
                        + (K + 1) * B / 4
                        + (K - 1) * (q["C"] + O) / 4,
                        target,
                    )
                    ge(t + (K - 1) * moment, K * (1 - y / 2 - ck * r["phi"]) * mass)
        # Pair only isolated vertices after covering nontrivial components by
        # the smaller color class of a spanning tree.  Their own neighborhoods
        # carry at most one unit in every core.
        iso = m.var("iso", 0, f.hi * q["x"].hi)
        ge(f * q["x"], iso)
        ge(iso, f * q["x"] - q["E"] + 2 * O)
        score = m.var("iso_degree", 0, f.hi * T)
        ge(q["L"] * iso + f * D / 2, score)
        ge(score, (2 - y) * iso - f * (e + y))
        if inherited:
            si = 0 if q is a else 1
            rscore = get("alt_a", 1 - si) + 2 * (q["x"] - get("alt_r", 1 - si))
            ge(score + 2 * (f * q["x"] - iso), f * rscore)
            ge(score, (2 - y + get("boost", si)) * iso - f * (e + y))
        sw = m.var("iso_w", 0, W.hi)
        ge(sw, score - y * iso - f * q["dup"])
        for c, (S, P, Pw, Pb, Pa) in q["cores"].items():
            for K, ck in SLOPES:
                lhs = K * (f - y / 2 - ck * r["phi"]) * S
                ge(
                    c * f * (W + B + O)
                    + (K - 1 - c) * Pw
                    + (K - c) * Pb
                    - (c - 1) * sw,
                    lhs,
                )
                K1 = K * (1 - y / 2 - ck * r["phi"])
                ge(
                    c * f * t
                    + (K - 1 - c) * P
                    + c * (1 + q["z"]) * (B + O)
                    + c * f * q["C"]
                    - (c - 1) * score,
                    K1 * S,
                )
        if inherited:
            J = get("J", si)
            I = get("I", si)
            bix = m.var("packed_iso_w", 0, W.hi)
            ge(bix, J - y * I - y * q["dup"])
        else:
            bix = 0
        for c, (S, P, Pw, Pb, Pa) in q["cores"].items():
            ge(
                c * f * (W + B + O) + (1 - c) * Pw + (2 - c) * Pb - (c - 1) * sw,
                (2 * f - ry) * S,
            )
        ge(W + f * q["phi"] / 2 + 3 * B / 4 + (q["C"] + O) / 4, (2 * f - ry) * q["phi"])
        # Exact token moments shared by every row inequality.
        av = m.var("aw", 0, T)
        az = m.var("az", 0, T)
        ab = m.var("ab", 0, T)
        ge(y * W, av)
        ge(y * B, ab)
        ge(q["f"] * q["a"], az)
        ge(av, az)
        ge(az + y * O, av)
        bs, bm, bw, bb, ba = q["block"]
        # b-block core <= b_g/l; the difference has total <= 7B/3.
        ge(ab, ba)
        ge(ba + y * F(7, 3) * q["B"], ab)
        ge((1 + q["z"]) * q["a"] + y * q["defect"] + y * q["a"], 2 * (av + ab))
        # a+b_distinct <= y and z <= f.  Use min(b_g/l, y-a_g/l)
        # when multiplying by w_g; errors of the two truncations are separately charged.
        ge(y * W, av + bw)
        for c, (S, P, Pw, Pb, Pa) in q["cores"].items():
            # a_g*(p_g-z_g/l) = a_g*(b_g+o_g-C_g-delta_g)/l.
            loss = t - q["a"] - q["C"] - S
            ge(ab + av, Pa)
            ge(Pa + y * (q["C"] + loss + O), ab + av)
            # w_g*v_block <= b_g*(p_g+C_g/l+delta_g/l) after truncation
            ge(Pb + y * (q["C"] + loss), bw)
        ma = m.var("mu_a", 0, q["a"].hi / 2)
        mb = m.var("mu_b", 0, B.hi / 2)
        q["mu_b_param"] = mb
        q["mu_a_param"] = ma
        mw = q["mu"] - ma - mb
        ge(mw, 0)
        ge(W / 2, mw)
        ge(f * q["phi"] + (q["C"] + O) / 2, 2 * mw + mb)
        ge(y * q["phi"] + q["dup"] / 2, ma + mb)
        for K, ck in SLOPES:
            target = K * (f - y / 2 - ck * r["phi"])
            if strong_credit and inherited:
                target = K * (f - r["rhoW"] / 2 - ck * r["phiW"])
            ge(2 * y * W - 2 * av + (K - 1) * bw + K * bb - bix, target * bs)
            # Reverse which measure supplies the neighborhood bound.
            for c, (S, P, Pw, Pb, Pa) in q["cores"].items():
                loss = t - q["a"] - q["C"] - S
                ge(
                    c * f * bs
                    - c * bw
                    + c * y * O
                    + 2 * y * (q["C"] + loss)
                    + (K - 1) * bw
                    + K * bb,
                    target * bs,
                )
                # No block term is needed for the nonnegative neighbor contribution of b.
                ge(
                    c * f * q["phi"]
                    + (K - 1 - c) * mw
                    + K * mb
                    + c * O / 2
                    + q["C"]
                    + loss,
                    target * q["phi"],
                )
        if inherited:
            J = get("J", si)
            I = get("I", si)
            alpha = get("alpha", si)
            ja = m.var("inc_a", 0, q["a"].hi * y.hi)
            jb = m.var("inc_b", 0, B.hi * y.hi)
            jw = m.var("inc_w", 0, W.hi * y.hi)
            q.update(base_I=I, base_F0=get("F0", si), inc_a=ja, inc_b=jb, inc_w=jw)
            eq(J, ja + jb + jw)
            ge(y * I + y * q["dup"], ja + jb)
            ge(f * I + y * (q["C"] + O), 2 * jw + jb)
            ge(y * I, ja)
            ge(y * B, jb)
            ge(y * W, jw)
            ge(ab, ja)
            ge(ja + y * (B - I), ab)
            for K, ck in SLOPES:
                target = K * (f - r["rhoW"] / 2 - ck * r["phiW"])
                ge(y * W - av + (K - 1) * jw + K * jb, target * I)
            # d*a = a*a + a*(b+w); bound a*a on opposite packed rows.
            for val in (F(i, 12) for i in range(13)):
                ge(alpha, ab + av + 2 * val * cell("a", "a") - val * val * q["x"])
        # Hou--Lu's residual cover lives on W tokens plus at most A extra tokens.
        # Its neighborhood has load at least 1-y in every row.
        zw = m.var("zw", 0, min(T, f.hi * W.hi))
        q["zw_param"] = zw
        ge(W, zw)
        ge(t - y, (1 - y) * q["phi"])
        ge(t - y - cell("a", "w"), (1 - y) * q["phiW"])
        for c, (S, P, Pw, Pb, Pa) in q["cores"].items():
            ge(zw, Pw + Pb - f * (B + O))
            ge(c * f * (t - y) - c * zw - (c - 1) * sw, (1 - y) * S)
        # Steiner's supported integral 2-packing (halved) also sees none of T_i.
        ge(f * (t - y) - zw, (1 - y) * (3 * (f - W + O) - (t - q["a"] - q["C"])) / 2)
        ge(y * (t - y) - av, (1 - y) * (3 * (y - q["a"]) - B) / 2)
        ge(f * (t - y) - zw, (1 - y) * iso)
        ge(y * (t - y) - av, (1 - y) * bs / 2)
        for v in (F(i, 12) for i in range(13)):
            ge(zw, 2 * v * (cell("a", "w") - O) - v * v * q["x"])
            ge(zw, 4 * v * (mw - O / 2) - 2 * v * v * q["phi"])
        if inherited:
            ge(y * (t - y) - av, (1 - y) * I)
            ge(f * (t - y) - zw, (1 - y) * get("Y", si))
            for c, (S, P, Pw, Pb, Pa) in q["cores"].items():
                ge(
                    zw,
                    Pw
                    - jw
                    - f * (B - I) / 2
                    - y * (q["C"] + O) / 2
                    - f * (O + q["dup"]),
                )
        if inherited:
            Y, JY = get("Y", 0 if q is a else 1), get("JY", 0 if q is a else 1)
            for c, (S, P, Pw, Pb, Pa) in q["cores"].items():
                loss = t - q["a"] - q["C"] - S
                ge((1 + q["z"]) * Y + Pa + y * loss + f * D, 2 * JY)
                if c >= 3:
                    ge(P, JY)
                else:
                    ge(P + L * loss + f * D / 2, JY)
                ge(P + L * loss + f * D / 2, score)
        if "cross" in modes:
            for c, (S, P, *_) in q["cores"].items():
                for j, (Sr, Pr, *_) in r["cores"].items():
                    U = (1 + q["z"]) / 2
                    V = (1 + r["z"]) / 2
                    corr = m.var("token_product", 0, T)
                    ge(
                        corr,
                        V * P
                        + U * Pr
                        - U * V * t
                        - V * q["f"] * (O + q["dup"])
                        - U * r["f"] * (r["O"] + r["dup"]),
                    )
                    # Tokenwise missed-part subtractions in each orientation.
                    uv = m.var("cross_z", 0, T)
                    vu = m.var("cross_rz", 0, T)
                    # p-z/l <= (b+o)/l. On a row, d/l <= 1+z+C_g/l.
                    # Clamp d/l first; on the excess p-z/l <= f.
                    ge(
                        uv,
                        corr - f * ((1 + r["z"]) * (r["b"] + r["O"]) + r["f"] * r["C"]),
                    )
                    ge(vu, corr - r["f"] * ((1 + q["z"]) * (q["b"] + O) + f * q["C"]))
                    ge(j * r["f"] * P + c * f * Pr - corr - j * uv - c * vu, S * Sr)
    # Horizontally and vertically missed cells have disjoint support; tokens
    # are in neither set.  Use complementary weights to charge each open miss.
    missing = []
    for q, r in [(a, b), (b, a)]:
        u = m.var("missing_mu", 0, T)
        for K, ck in SLOPES:
            ge(u, K * (1 - q["y"] / 2 - ck * r["phi"]) * q["phi"] - K * q["mu"])
        ge(t - q["mu"], u)
        missing.append(u)
    corr = m.var("mu_corr", 0, T / 4)
    for q in (a, b):
        ge(q["mu"] / 2, corr)
    ge(t + a["phi"] * b["phi"] - F(3, 2) * (a["mu"] + b["mu"]) + corr, sum(missing) / 2)
    for i, (q, r) in enumerate(((a, b), (b, a))):
        vp = m.var("missing_packed", 0, q["b"].hi)
        for K, ck in SLOPES:
            ge(vp, K * (1 - q["x"] / 2 - ck * q["phi"]) * q["y"] - K * q["a"])
        ge(
            q["phi"] * q["y"] + t - q["a"] - q["mu"] + q["b"] / 2 - q["mu_b_param"],
            missing[i] + vp / 2,
        )
    # Mixed weights and packed sets for the same disjoint-miss argument.
    sources = []
    for q, r in [(a, b), (b, a)]:
        src = []
        for c, (S, P, Pw, Pb, Pa) in q["cores"].items():
            # Truncation controls vertex weights even on rows with repeated parts.
            U = (1 + q["z"]) / 2
            ex = q["dup"] + q["O"]
            s = m.var("clip_s" + str(c), 0, S.hi)
            v = m.var("clip_m" + str(c), 0, P.hi)
            ge(S, s)
            ge(s, S - ex / 2)
            ge(P, v)
            ge(v, P - q["f"] * ex)
            miss = m.var("miss" + str(c), 0, c * T)
            for K, ck in SLOPES:
                ge(miss, K * (1 - q["y"] / 2 - ck * r["phi"]) * s - K * v)
                ge(
                    miss,
                    K * (q["f"] - r["rhoW"] / 2 - ck * r["phiW"]) * s - K * (Pw + Pb),
                )
            src.append(
                (
                    s,
                    v,
                    U,
                    [
                        (c * q["f"], 1, 0),
                        (
                            c * (q["f"] + q["y"]),
                            c + 1,
                            c * ((1 + q["z"]) + q["f"]) * ex,
                        ),
                    ],
                    miss,
                )
            )
        sources.append(
            [(q["phi"], q["mu"], F(1, 2), [(1, 1, 0)], missing[0 if q is a else 1])]
            + src
        )
    for i, (s, v, U, opts, miss) in enumerate(sources[0]):
        for j, (ss, vv, V, opts2, miss2) in enumerate(sources[1]):
            if i == j == 0:
                continue
            co = m.var("clip_corr", 0, T)
            ge(U * vv, co)
            ge(V * v, co)
            for h, beta, err in opts:
                for hh, bbeta, err2 in opts2:
                    ge(
                        s * ss
                        + (V * h + U * hh) * t
                        - (h + U * bbeta) * vv
                        - (hh + V * beta) * v
                        + (beta + bbeta - 1) * co
                        + V * err
                        + U * err2,
                        V * miss + U * miss2,
                    )
    # All four full / leftover half-packing rectangles, retaining token moments.
    partial = []
    for q, r in ((a, b), (b, a)):
        cell = lambda i, j: cells[i, j] if q is a else cells[j, i]
        vec = {j: m.var("Wmu_" + j, 0, cell("w", j).hi / 2) for j in "abw"}
        for j in "abw":
            ge(cell("w", j) / 2, vec[j])
        ge(q["y"] * q["phiW"] + q["dup"] / 2, vec["a"] + vec["b"])
        ge(q["f"] * q["phiW"] + (q["cparts"][2] + q["O"]) / 2, 2 * vec["w"] + vec["b"])
        full = {
            "a": q["mu_a_param"],
            "b": q["mu_b_param"],
            "w": q["mu"] - q["mu_a_param"] - q["mu_b_param"],
        }
        partial.append([(q["phi"], full), (q["phiW"], vec)])
    for i, (s, v) in enumerate(partial[0]):
        for j, (ss, vv) in enumerate(partial[1]):
            if i == j == 0:
                continue
            R = "w" if i else "abw"
            C = "w" if j else "abw"
            NR = "bw" if i else "abw"
            NC = "bw" if j else "abw"
            tv = sum(cells[a0, b0] for a0 in NR for b0 in C)
            th = sum(cells[a0, b0] for a0 in R for b0 in NC)
            own = sum(v[h] for h in NC)
            own2 = sum(vv[g] for g in NR)
            moment = sum(v[h] for h in C)
            moment2 = sum(vv[g] for g in R)
            co = m.var("partial_corr", 0, t.hi / 4)
            ge(moment / 2, co)
            ge(moment2 / 2, co)
            mv = m.var("partial_v", 0, t.hi)
            mh = m.var("partial_h", 0, t.hi)
            ge(tv - moment, mv)
            ge(th - moment2, mh)
            for K, ck in SLOPES:
                target1 = K * (
                    (a["f"] if j else 1) - (b["rhoW"] if j else b["x"]) / 2 - ck * ss
                )
                target2 = K * (
                    (b["f"] if i else 1) - (a["rhoW"] if i else a["x"]) / 2 - ck * s
                )
                ge(mv, target1 * s - K * own)
                ge(mh, target2 * ss - K * own2)
            ge(
                s * ss + (tv + th) / 2 - own - own2 - (moment + moment2) / 2 + co,
                (mv + mh) / 2,
            )
    if scored and inherited:
        from r3_scored import add

        scores = []
        for i, (q, r) in enumerate(((a, b), (b, a))):
            d0 = {
                n: get("alt_" + n, i)
                for n in ("a", "b", "w", "z", "f", "A", "B", "C", "E", "O", "S")
            }
            d0.update(
                du=get("alt_dup", i),
                pw=get("alt_Pw", i),
                pb=get("alt_Pb", i),
                p=get("alt_r", i),
                pp=get("alt_PP", i),
                otherp=get("alt_r", 1 - i),
                x=q["x"],
                y=q["y"],
                phi=q["phi"],
                opp_max_a=r["a"],
            )
            d0["score"] = d0["a"] + 2 * (q["y"] - d0["p"])
            scores.append(d0)
        add(m, scores, t, SLOPES)
        from r3_scored import next_partitions, Scoped

        walk = scores
        for generation in range(generations):
            walk = next_partitions(
                Scoped(m, "gen" + str(generation) + "_"), walk, (a, b), t, SLOPES
            )
        for i, q in enumerate((a, b)):
            other = scores[1 - i]
            for c, (S, *_) in q["cores"].items():
                ge(c * q["f"] * scores[i]["phiW"] + t - q["a"] - S, other["w"] - q["a"])
            s = scores[i]
            r = b if i == 0 else a
            ge(2 * s["f"] * q["phiW"] + t - s["a"] - s["S"], r["w"] - s["a"])

    if bins:
        from r3_bins import add_bins

        add_bins(
            m, a, b, lambda i, j: cells[i, j], False, bins, bin_incidence and inherited
        )
        add_bins(
            m, b, a, lambda i, j: cells[j, i], True, bins, bin_incidence and inherited
        )
    if layers:
        from r3_layers import add_layers

        add_layers(m, a, b, cells, t, SLOPES, layers)
    if strong_credit and inherited:
        for si, (q, r) in enumerate(((a, b), (b, a))):
            if 3 in q["cores"] and 4 in q["cores"]:
                h3, h4, h5 = (get("h" + str(j), si) for j in (3, 4, 5))
                s2, s3, s4 = (q["cores"][j][0] for j in (2, 3, 4))
                loss4 = t - q["a"] - q["C"] - s4
                ge(loss4, h5)
                eq(s4 - s3, 2 * h4)
                ge(s3 - s2, h3)
                ge(F(7, 3) * h3, s3 - s2)
                ge(s3 - 3 * h3, get("Y", si))
            zw_credit = get("ZC", si)
            isolated_w = get("iso_w", si)
            for cap, (S, _, Pw, Pb, _) in q["cores"].items():
                for K, ck in SLOPES:
                    required = K * (q["f"] - r["rhoW"] / 2 - ck * r["phiW"]) * S
                    available = (
                        cap * q["f"] * (q["w"] + q["b"] + q["O"])
                        + (K - 1 - cap) * Pw
                        + (K - cap) * Pb
                    )
                    corrected = available - cap * zw_credit - (cap - 1) * isolated_w
                    ge(corrected, required)
                    ge(
                        corrected,
                        K * (q["f"] - r["rhoW"] / 2) * S
                        - K * ck * get("local" + str(cap), si),
                    )
            mu_w = q["mu"] - q["mu_a_param"] - q["mu_b_param"]
            for K, ck in SLOPES:
                required = K * (q["f"] - r["rhoW"] / 2) * q["phi"] - K * ck * get(
                    "local0", si
                )
                ge(
                    q["w"]
                    + (K - 1) * q["f"] * q["phi"] / 2
                    + (K + 1) * q["b"] / 4
                    + (K - 1) * (q["C"] + q["O"]) / 4,
                    required,
                )
                for cap, (S, *_) in q["cores"].items():
                    loss = t - q["a"] - q["C"] - S
                    ge(
                        cap * q["f"] * q["phi"]
                        + (K - 1 - cap) * mu_w
                        + K * q["mu_b_param"]
                        + cap * q["O"] / 2
                        + q["C"]
                        + loss,
                        required,
                    )

    return m


def main():
    parser = argparse.ArgumentParser(
        description="Replay the obstruction and prove the universal bound by rational box exclusions."
    )
    parser.add_argument(
        "--quick", action="store_true", help="check only the exact old and new points"
    )
    parser.add_argument("--target", type=F, default=F(1387, 2000))
    parser.add_argument("--workers", type=int, default=8)
    args = parser.parse_args()
    from r3_ablation import verify as old_point
    from r3_obstruction import verify as new_point

    old_point()
    new_point()
    if args.quick:
        return
    from r3_frontier import staged_cover

    T = args.target
    assert F(2, 3) <= T <= F(7, 10)
    if T == F(1387, 2000):
        from r3_refine import certify, HIGH, REGIONS

        ok, upper_regions, lower_leaves, unresolved = certify(T, args.workers)
        if not ok:
            raise RuntimeError("unresolved boxes", unresolved)
        assert upper_regions == 290 and len(REGIONS) == 7
        print(f"starting regions excluded at {HIGH}: {upper_regions}", flush=True)
        print(f"remaining starting regions covered at {T}: {len(REGIONS)}", flush=True)
        print(
            "lower-slice parameter boxes excluded by exact arithmetic:",
            lower_leaves,
            flush=True,
        )
        print("universal lower bound by disjoint copies and padding:", T, flush=True)
        return
    ok, n, unresolved = staged_cover(T, args.workers)
    if not ok:
        raise RuntimeError("unresolved boxes", unresolved)
    print("fixed ratio excluded by rational certificates:", T, flush=True)
    print("parameter boxes excluded by exact arithmetic:", n, flush=True)
    print("universal lower bound by disjoint copies and padding:", T, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the rational verifier with Python assertions enabled.")
    main()
