"""Re-root a conditional-copy star at the other variable in the triple."""

from r3_search import *
from functools import lru_cache


class OtherStar(Diagram):
    def __init__(self, parent):
        super().__init__("inner")
        self.parent = parent
        self.e = lin((F(1, 2), ss), (-1, xx))
        self.d = diff(parent.RU((2,), 1), parent.hu((2,), 1))
        self.maps = {
            -1: diff(goal, self.d),
            -2: times(F(1, 2), ss),
            -3: lin((1, xx), (F(1, 2), ss)),
        }

    def var(self, k):
        r = super().var(k)
        v = next(iter(r))
        if v not in self.maps:
            self.maps[v] = self.parent.var(("rot", k))
        return r

    def external(self, r):
        if not r:
            return {}
        k = ("shared", tuple(sorted(r.items())))
        ans = super().var(k)
        self.maps[next(iter(ans))] = r
        return ans

    @staticmethod
    def tr(v, endpoint):
        # C' = A, A' = C or B throughout all pairs in an orientation.
        out = 0
        for j in range((v.bit_length() + 1) // 2):
            c = (v >> (2 * j)) & 1
            a = (v >> (2 * j + 1)) & 1
            out |= ((2 * c) ^ (a * endpoint)) << (2 * j)
        return out

    def shared(self, w, v=None, paired=False):
        root = self.parent
        f = root.PH if paired else root.U
        g = root.PR if paired else root.RU
        obs = []
        for ep in (1, 3):
            z = space(tuple(self.tr(t, ep) for t in w))
            obs.append(f(z) if v is None else g(z, self.tr(v, ep)))
        r = times(F(1, 2), add(*obs))
        if v is None:
            r = diff(r, times(len(w), self.e))
        else:
            r = lin((1, r), (-1, self.d), (-1, self.e))
        return self.external(r)

    @lru_cache(maxsize=20000)
    def U(self, w):
        if supp(w) <= 3:
            return self.shared(w)
        return super().U(w)

    @lru_cache(maxsize=20000)
    def RU(self, w, v):
        if (supp(w) | v) <= 3:
            return self.shared(w, v)
        return super().RU(w, v)

    @lru_cache(maxsize=10000)
    def PH(self, w):
        return self.shared(w, paired=True)

    @lru_cache(maxsize=10000)
    def PR(self, w, v):
        return self.shared(w, v, True)

    def render(self, n, c, ab, general=None):
        row = self.row(n, c, ab, general)
        return lin(*[(v, self.maps[k]) for k, v in row.items()])


def insert(s, mode, pool):
    star = OtherStar(s.m)
    for n in pool:
        tag = n[0]
        head = ("ro_" + tag, *n[1:])
        if tag in BRANCH:
            b, x, y = [star.render((*n, j), F(0), s.ab) for j in range(3)]
            s.brs.append((head, b, diff(x, b), diff(y, b)))
        elif tag in INVERSE:
            b = star.render(n, F(0), s.ab, F(0))
            s.invs.append((head, b, diff(star.render(n, F(1), s.ab, F(1)), b)))
        else:
            r = star.render(n, F(0), s.ab, F(0))
            if r:
                s.base.append((head, r))


if __name__ == "__main__":
    d = json.loads(Path("r3_sparse.json").read_text())
    c = F(d["c"])
    curve = [tuple(map(F, a)) for a in d["curve"]][::4]
    s = old.Search.empty("inner")
    pool = old.stored_names(str(ROOT / "r2_weights.json"), "inner")
    for n in pool:
        register(s, n)
    s.paired_diagram()
    paired = (
        [n for n, b in s.base if n[0].startswith("p")]
        + [n for n, *_ in s.brs if n[0] == "pcyc"]
        + [n for n, *_ in s.invs if n[0].startswith("p")]
    )
    for flag_ in (False, True):
        if flag_:
            insert(s, "inner", list(set(pool + paired)))
        p = StaticSolver(s, float(c), np.asarray(curve, float))
        print(len(p.rows), flush=True)
        for t in (0.3, 0.5, 0.9, 0.99, 0.1):
            v, ab, sol = p.solve(t, 1 - t)
            print(
                flag_,
                t,
                v,
                ab,
                sum(
                    w < -1e-8 and p.rows[p.active[i]][0][0].startswith("ro_")
                    for i, w in enumerate(sol.row_dual[:-2])
                ),
                flush=True,
            )
