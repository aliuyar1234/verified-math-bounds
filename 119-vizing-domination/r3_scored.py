"""Partial-demand and residual-cover inequalities for the scored packing pair."""

from fractions import Fraction as F


def add(m, sides, t, slopes):
    ge, eq = m.ge, m.equal
    for q, r in ((sides[0], sides[1]), (sides[1], sides[0])):
        q["phiW"] = m.var("scored_phiW", 0, q["phi"].hi)
        q["pxW"] = m.var("scored_pxW", 0, q["x"].hi)
        ge(q["phi"], q["phiW"])
        ge(q["x"], q["pxW"])
        ge(2 * q["phi"], q["otherp"] + q["pxW"])
    tags = "abw"
    cells = {
        (i, j): m.var("scored_cell_" + i + j, 0, min(sides[1][i].hi, sides[0][j].hi))
        for i in tags
        for j in tags
    }
    for i in tags:
        eq(sum(cells[i, j] for j in tags), sides[1][i])
        eq(sum(cells[j, i] for j in tags), sides[0][i])
    ge(
        cells["a", "a"] + cells["a", "b"] + cells["b", "a"],
        sides[0]["p"] * sides[1]["p"],
    )
    for q, r in ((sides[0], sides[1]), (sides[1], sides[0])):
        cell = lambda i, j: cells[i, j] if q is sides[0] else cells[j, i]
        p, f, C, O, W = q["p"], q["f"], q["C"], q["O"], q["w"]
        z = q["z"]
        D = C + O + q["du"]
        L = (1 + p + z) / 2
        zw = m.var("scored_zw", 0, W.hi)
        ge(zw, q["pw"] + q["pb"] - f * (q["b"] + O))
        for v in (F(i, 8) for i in range(9)):
            ge(zw, 2 * v * (cell("a", "w") - O) - v * v * r["p"])
            ge(zw, 2 * v * (q["opp_max_a"] - q["x"] * p - q["du"] - O) - v * v * q["x"])
        ge(f * (t - p) - zw, (1 - p) * (3 * (f - W + O) - (t - q["a"] - C)) / 2)
        ge(2 * (f * (t - p) - zw), (1 - p) * q["S"])
        ge(t - p, (1 - p) * q["phi"])
        ge(t - p - cell("a", "w"), (1 - p) * q["phiW"])
        ge(2 * f * q["phiW"] + t - q["a"] - q["S"], cell("w", "b") + cell("w", "w"))
        for K, c in slopes:
            val = K * (r["f"] - q["pxW"] / 2 - c * q["phiW"])
            ge(K * (W - cell("a", "w")) + cell("w", "w") + cell("w", "b"), val * f)
            ge(K * (q["a"] - cell("a", "a")) + cell("w", "b"), val * p)
            ge(
                W
                + (K - 1) * f * q["phi"] / 2
                + (K + 1) * q["b"] / 4
                + (K - 1) * (C + O) / 4,
                K * (f - r["pxW"] / 2 - c * r["phiW"]) * q["phi"],
            )
        I = m.var("scored_I", 0, p.hi * q["x"].hi)
        q["I"] = I
        deficit = p * q["x"] - I
        ge(deficit, 0)
        ge(q["B"], deficit + q["du"])
        J = m.var("scored_J", 0, t.hi * p.hi)
        q["J"] = J
        ge(J + 2 * deficit, p * r["score"])
        ge(z * t + L * (C + q["B"] - deficit - q["du"]) + p * (q["du"] + O) / 2, J)
        ge(z * t + L * (C + 2 * q["A"]) + p * (q["du"] + O) / 2, J)
        ge(p * (t - p), (1 - p) * I)
        alpha = m.var("scored_alpha", 0, q["a"].hi * L.hi + p.hi * D.hi / 2)
        ge(alpha, p * q["opp_max_a"] - L * (p * q["x"] - q["pp"]) - p * D / 2)
        for K, c in slopes:
            ge(p * t - alpha + (K - 1) * J, K * (1 - q["y"] / 2 - c * r["phi"]) * I)
    q, r = sides
    ge(
        q["w"] + r["w"] - cells["a", "w"] - cells["w", "a"] + 2 * q["phiW"] * r["phiW"],
        (2 * q["f"] - r["pxW"]) * q["phiW"] + (2 * r["f"] - q["pxW"]) * r["phiW"],
    )


def next_partitions(m, old, primary, t, slopes):
    ge, eq = m.ge, m.equal
    new = []
    for i, (q, r) in enumerate(((old[0], old[1]), (old[1], old[0]))):
        X, Y = q["x"], q["y"]
        v = lambda n, hi: m.var("next_" + n, 0, max(F(0), hi))
        p = v("p", Y.hi)
        a = v("a", t.hi)
        eq(r["p"] * p, r["I"])
        eq(r["p"] * a, r["J"])
        ge(Y, p)
        ge(a + 2 * (Y - p), q["score"])
        cap = 3 * t.hi - 2 + X.hi
        A, B, C, E = [v(n, cap) for n in ("A", "B", "C", "E")]
        du = v("dup", cap / 2)
        O = v("O", cap / 2)
        z = v("z", min(Y.hi, cap / (2 - X.hi)))
        ge(p, z)
        ge(A, du)
        ge(B, du)
        ge(E, 2 * O)
        eq(A + B + C + E + (2 - X) * z, 3 * t - 2 + X - p)
        eq(a, p * (1 - X) + B - A)
        f = m.var("next_f", 1 - Y.hi, 1)
        eq(f, 1 - p + z)
        b = v("b", t.hi)
        w = v("w", t.hi)
        eq(b, p * X + 2 * A - B)
        eq(w, t - p - A)
        loss = v("loss", t.hi)
        ge(F(7, 3) * (E - 2 * O), loss)
        S = v("S", t.hi)
        eq(S, t - a - C - loss)
        pw = v("Pw", t.hi)
        pb = v("Pb", t.hi)
        ge(f * w, pw)
        ge(f * b, pb)
        ge(f * (S + C + O), 2 * pw + pb)
        ge(2 * f * q["phi"], S)
        pp = v("pp", X.hi * Y.hi)
        ge(X * p, pp)
        ge(a, pp)
        ge((1 + z) * X + pp + C + du + O, 2 * q["opp_max_a"])
        for K, c in slopes:
            ge(
                2 * f * (w + b + O) + (K - 3) * pw + (K - 2) * pb,
                K * (f - Y / 2 - c * r["phi"]) * S,
            )
        new.append(
            dict(
                x=X,
                y=Y,
                p=p,
                a=a,
                b=b,
                w=w,
                z=z,
                f=f,
                A=A,
                B=B,
                C=C,
                E=E,
                O=O,
                du=du,
                S=S,
                pw=pw,
                pb=pb,
                pp=pp,
                phi=q["phi"],
                opp_max_a=q["opp_max_a"],
                score=q["score"],
            )
        )
    for i in (0, 1):
        new[i]["otherp"] = new[1 - i]["p"]
    add(m, new, t, slopes)
    return new


class Scoped:
    def __init__(self, m, prefix):
        self.m = m
        self.prefix = prefix
        self.ge = m.ge
        self.equal = m.equal

    def var(self, n, lo, hi):
        return self.m.var(self.prefix + n, lo, hi)
