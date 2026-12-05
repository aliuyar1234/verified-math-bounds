"""Allocate the Hou--Lu auxiliary tokens to their true packing row layers."""

from fractions import Fraction as F
from collections import defaultdict
from r2_certificates import Expr
from r4_select import index


def add(m, bins, levels):
    ix = defaultdict(list)
    for i, n in enumerate(m.names):
        ix[n].append(i)

    def val(i):
        return Expr(m, {i: F(1)}, *m.bounds[i])

    tags = [q + str(i) for i in range(levels) for q in "pb"] + ["tail"]
    for side in (0, 1):
        g = lambda n: val(index(ix, n, side))
        p = val(index(ix, "x" if side else "y", 0))

        def cell(i, j):
            a, b = (j, i) if side else (i, j)
            ids = ix["layer_" + a + "_" + b]
            if len(ids) != 1:
                raise ValueError(("layer coordinate", a, b))
            return val(ids[0])

        def weight(i):
            return sum(cell(i, j) for j in tags[2:])

        w = {i: weight(i) for i in tags}
        u = {}
        for i in tags:
            limit = cell(i, "b0")
            u[i] = m.var("r4_cover_u_" + i, 0, limit.hi)
            m.ge(limit, u[i])
        m.ge(g("A"), sum(u.values()))
        supply = {i: w[i] + u[i] for i in tags}
        for j in range(levels + 1):
            usable = sum(supply[k] for k in tags if k not in tags[: 2 * j : 2])
            pack = (
                val(index(ix, "y" if side else "x", 0))
                if j == 0
                else g("rhoW")
                if j == 1
                else g("layer_pack" + str(j))
            )
            phi = (
                g("phi") if j == 0 else g("phiW") if j == 1 else g("layer_phi" + str(j))
            )
            m.ge(usable, (1 - p) * phi)
            if j < levels:
                m.ge(
                    supply["p" + str(j)]
                    + sum(supply["b" + str(h)] for h in range(j + 1)),
                    (1 - p) * pack,
                )
        packed = {i: sum(cell(i, j) for j in ("p0", "b0")) - u[i] for i in tags}
        for j in range(levels + 1):
            usable = sum(packed[k] for k in tags if k not in tags[: 2 * j : 2])
            pack = (
                val(index(ix, "y" if side else "x", 0))
                if j == 0
                else g("rhoW")
                if j == 1
                else g("layer_pack" + str(j))
            )
            phi = (
                g("phi") if j == 0 else g("phiW") if j == 1 else g("layer_phi" + str(j))
            )
            m.ge(usable, p * phi)
            if j < levels:
                m.ge(
                    packed["p" + str(j)]
                    + sum(packed["b" + str(h)] for h in range(j + 1)),
                    p * pack,
                )
        classes = {"a": tags[:1], "b": tags[1:2], "w": tags[2:]}

        def total(cl, field, new=False):
            return sum(
                g(("r4_" if new else "") + f"bin_{cl}{j}_" + field)
                for j in range(bins + 1)
            )

        f = g("f")
        for tag, wkey, bkey, big, cap in [
            ("mu", "muw", "mub", 1, F(1, 2)),
            ("inc", "incw", "incb", p, p),
            ("e", "ew", "eb", f, f),
            ("Y", "Yw", "Yb", f, f),
            ("v", "vw", "vb", 2 * p, p),
            ("core", "Pw", "Pb", 2 * f, f),
        ]:
            masses = {}
            own = {}
            sup = {}
            kept = {}
            regular = {}
            for cl in "abw":
                fresh = tag in ("e", "Y", "v", "core")
                if tag == "core":
                    mass = (
                        total(cl, "b")
                        + total(cl, "w")
                        - total(cl, "C")
                        - total(cl, "loss")
                    )
                else:
                    mass = total(
                        cl,
                        {"mu": "phi", "inc": "inc"}.get(tag, tag),
                        tag in ("e", "Y", "v"),
                    )
                masses[cl] = mass
                U = sum(u[k] for k in classes[cl])
                W = sum(w[k] for k in classes[cl])
                B = total(cl, bkey, fresh)
                ownw = total(cl, wkey, fresh)
                uv = m.var("r4_cover_own_" + tag + cl, 0, B.hi)
                m.ge(B, uv)
                m.ge(cap * U, uv)
                own[cl] = ownw + uv
                center = total(
                    cl,
                    {"mu": "mua", "inc": "inca", "core": "Pa"}.get(tag, tag + "a"),
                    fresh,
                )
                kept[cl] = center + B - uv
                regular[cl] = big * sum(packed[k] for k in classes[cl])
                sup[cl] = big * (U + W)
                if tag in ("e", "Y", "core"):
                    sup[cl] -= (2 if tag == "core" else 1) * total(cl, "zw")
                if tag == "core":
                    sup[cl] -= total(cl, "ew", True)
                if tag == "v":
                    sup[cl] -= total(cl, "incw")
            only_b = sum(supply[k] for k in classes["b"])
            m.ge(own["a"] + cap * only_b, (1 - p) * masses["a"])
            m.ge(sup["b"] - own["b"] + sup["w"], (1 - p) * masses["w"])
            m.ge(
                own["a"] + sup["b"] - own["b"] + sup["w"],
                (1 - p) * (masses["a"] + masses["w"]),
            )
            m.ge(kept["a"] + cap * packed["b0"], p * masses["a"])
            m.ge(regular["b"] - kept["b"] + regular["w"], p * masses["w"])
            m.ge(
                kept["a"] + regular["b"] - kept["b"] + regular["w"],
                p * (masses["a"] + masses["w"]),
            )
    return m
