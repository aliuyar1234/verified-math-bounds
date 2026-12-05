"""Price inverse moves using the shape of the entropy growth of three or four copies."""

from r3_search import *
from r2_search import freeze
from r3_lift import chosen
from math import ceil
import argparse


def measures(m, f, n, side):
    f = compress(f)
    w, v = f
    size = (supp(w) | v).bit_length()
    if size * n > 125:
        raise ValueError(size)
    copies = [shifted(f, j * size) for j in range(n)]

    def entropy(k):
        fs = copies[:k]
        labels = space(tuple(t for z, u in fs for t in z))
        if side == "plus":
            return m.h((labels, sum(u for z, u in fs)))
        ev = space(labels + tuple(fs[0][1] ^ z[1] for z in fs[1:]))
        return m.h((ev, fs[0][1]))

    a, b, c = entropy(1), entropy(2), entropy(n)
    sign = 1 if side == "plus" else -1
    d = times(sign, diff(b, a))
    u = times(F(sign, n - 2), diff(c, b))
    return u, diff(d, u)


def build(mode):
    p = json.load(open("r3_final_menu.json"))
    s = old.Search.empty(mode)
    for n in p[mode]:
        register(s, freeze(n))
    s.inverse(("match", ((), 1), ((), 1)))
    return s


if __name__ == "__main__":
    d = json.load(open("r3_final_profile.json"))
    c = F(d["c"])
    ab = [tuple(map(F, a)) for a in d["curve"]][::3]
    s = build("outer")
    inn = build("inner")
    sets = [("plus", 3), ("plus", 4), ("minus", 3), ("minus", 4)]
    for mode, model in [("outer", s), ("inner", inn)]:
        fs = chosen(model, mode, 95)
        fs.append(((), 1))
        for f in fs:
            for side, n in sets:
                if n * (supp(f[0]) | f[1]).bit_length() > 125:
                    continue
                u, v = measures(model.m, f, n, side)
                model.base += [
                    (("profile_nonneg", f, side, n, j), r) for j, r in enumerate([u, v])
                ]
    for step in range(3):
        p = StaticSolver(s, float(c), np.asarray(ab, float))
        val, _, _ = p.solve(s.m.primary())
        print("outer", step, val, flush=True)
        profiles = []
        for side, n in sets:
            u, v = measures(s.m, ((), 1), n, side)
            for ratio in (0.05, 0.2, 0.4, 0.6, 0.8, 1, 1.3, 1.7, 2.2, 3, 5, 10, 20):
                norm = lin((ratio, u), (1, v))
                k, _, _ = p.solve(norm)
                profiles.append((side, n, k * ratio + 0.00001, k + 0.00001))
        print("profiles", profiles[::4], flush=True)
        for mode, model in [("outer", s), ("inner", inn)]:
            if mode == "inner":
                p0 = StaticSolver(model, float(c), np.asarray(ab, float))
                vv, _, _ = p0.solve(0.3, 0.7)
                print("inner", step, vv, flush=True)
            fs = chosen(model, mode, 95)
            fs.append(((), 1))
            for f in fs:
                for side, n, a, b in profiles:
                    if n * (supp(f[0]) | f[1]).bit_length() > 125:
                        continue
                    u, v = measures(model.m, f, n, side)
                    model.base.append(
                        (
                            ("profile", side, n, a, b, f),
                            lin((a, u), (b, v), (1, model.m.cost(f)), (-1, goal)),
                        )
                    )
