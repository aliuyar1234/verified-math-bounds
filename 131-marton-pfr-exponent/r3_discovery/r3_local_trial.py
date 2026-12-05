"""Find out how much is lost by projecting a cyclic copy diagram onto only x,s."""

from r3_search import *
from r2_search import freeze
from collections import Counter
import os
from functools import lru_cache


class Source(Diagram):
    def __init__(self, parent, outerflag):
        super().__init__("inner")
        self.parent = parent
        w, v, k = outerflag
        self.w, self.v, self.k = w, v, k
        self.b = next(r for r in w if reduce(r, k))
        x, s = parent.cyclic(parent.H, w, v, k)
        self.maps = {-1: diff(goal, parent.cost((w, v))), -2: x, -3: s}
        self.rootR = parent.R((w, v))
        if parent.kl:
            self.rootR = times(2, add(self.rootR, parent.h((w, v))))
        wt, vt = flag(w, v)
        self.key = code_key(
            space(tuple(t << 1 for t in wt) + ((vt << 1 | 1),)), parent.special
        )
        self.context = (w, v, k)

    def var(self, k):
        r = super().var(k)
        i = next(iter(r))
        if i not in self.maps:
            # E and R of conditional copies depend only on the selected posterior,
            # even if another cyclic quotient uses a different conditioning base.
            scope = self.key if k[0] in ("H", "R") else self.context
            self.maps[i] = self.parent.var(("star", scope, k))
        return r

    def ext(self, val):
        if not val:
            return {}
        k = ("parent", tuple(sorted(val.items())))
        ans = super().var(k)
        self.maps[next(iter(ans))] = val
        return ans

    def number(self, w, v=None):
        root = self.parent
        k = self.k

        def image(z):
            return (self.b if z & 1 else 0) ^ (self.v if z & 2 else 0)

        vals = []
        for flip in (0, 1):

            def t(z):
                return image(z ^ (flip * ((z >> 1) & 1)))

            z = space(k + tuple(t(r) for r in w))
            if v is None:
                vals.append(
                    lin(
                        (1, root.H(z)),
                        (-1, root.H(k)),
                        (-len(w), root.h((self.w, self.v))),
                    )
                )
            else:
                g = (z, t(v))
                R = root.R(g)
                if root.kl:
                    R = times(2, add(R, root.h(g)))
                vals.append(diff(R, self.rootR))
        return self.ext(times(F(1, 2), add(*vals)))

    @lru_cache(maxsize=20000)
    def U(self, w):
        if supp(w) <= 3:
            return self.number(w)
        return super().U(w)

    @lru_cache(maxsize=20000)
    def RU(self, w, v):
        if (supp(w) | v) <= 3:
            return self.number(w, v)
        return super().RU(w, v)

    def render(self, n, c, ab, gen):
        row = self.row(n, c, ab, gen)
        return lin(*[(v, self.maps[k]) for k, v in row.items()])


def trial(args):
    d = json.loads(Path(args.seed).read_text())
    c = F(d["c"])
    curve = [tuple(map(F, a)) for a in d["curve"]]
    s = old.Search.empty(args.mode)
    names = [
        freeze(n) for n in json.loads(Path("r3_static_menu.json").read_text())["outer"]
    ]
    for n in names:
        if s.m.kl and n[0] == "direct":
            continue
        register(s, n)
    for n in old.stored_names(str(ROOT / "r2_weights.json"), args.mode):
        if not n[0].startswith("klself_"):
            register(s, n)
    root = [n for n in names if n[0] == "cyc"]
    original = json.load(open(ROOT / "r3_weights.json"))["identities"][0]
    totals = Counter()
    for n, v in original["weights"]:
        if n[0] == "cyc":
            totals[freeze(n[:-1])] += float(F(v))
    root = sorted(root, key=lambda n: -totals[n])[: args.limit]
    inner = [
        freeze(n) for n in json.loads(Path("r3_static_menu.json").read_text())["inner"]
    ]
    if args.small:
        inner = old.stored_names(str(ROOT / "r2_weights.json"), "inner")
    used = {}

    def addstar(base):
        star = Source(s.m, base)
        for n in inner:
            tag = n[0]
            new = ("attached", base, n)
            if tag in BRANCH:
                if tag == "rotate":
                    continue
                b, x, y = [star.render((*n, j), F(0), s.ab, F(0)) for j in range(3)]
                x = diff(x, b)
                y = diff(y, b)
                h = (
                    "br",
                    tuple(sorted(b.items())),
                    tuple(sorted(x.items())),
                    tuple(sorted(y.items())),
                )
                if h in used:
                    continue
                s.brs.append((new, b, x, y))
            elif tag in INVERSE:
                b = star.render(n, F(0), s.ab, F(0))
                x = diff(star.render(n, F(1), s.ab, F(1)), b)
                h = ("inv", tuple(sorted(b.items())), tuple(sorted(x.items())))
                if h in used:
                    continue
                s.invs.append((new, b, x))
            else:
                r = star.render(n, F(0), s.ab, F(0))
                h = ("base", tuple(sorted(r.items())))
                if not r or h in used:
                    continue
                s.base.append((new, r))
            used[h] = True

    curve = [
        curve[i]
        for i in sorted(
            set(np.linspace(0, len(curve) - 1, args.sources).round().astype(int))
        )
    ]
    for count in (0, len(root)):
        for n in root[:count]:
            addstar(tuple(n[1:]))
        p = StaticSolver(s, float(c) + args.offset, np.asarray(curve, float))
        print("lp", len(p.rows), len(p.idx), flush=True)
        v, _, sol = p.solve(s.m.primary())
        acts = [
            p.rows[p.active[i]][0] for i, w in enumerate(sol.row_dual[:-1]) if w < -1e-8
        ]
        print(count, v, len(acts), sum(n[0] == "attached" for n in acts), flush=True)
        if count:
            Path(args.output).write_text(json.dumps(acts, separators=(",", ":")))


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", default="r3_static.json")
    ap.add_argument("--mode", default="outer")
    ap.add_argument("--small", action="store_true")
    ap.add_argument("--limit", type=int, default=5)
    ap.add_argument("--offset", type=float, default=0.05)
    ap.add_argument("--sources", type=int, default=12)
    ap.add_argument("--output", default="r3_local_support.json")
    trial(ap.parse_args())
