"""Numerical control for a fully symmetric triple with a fixed cyclic curve."""

from bootstrap import *
from r4_cert import Diagram


class Tri(Diagram):
    def RU(self, w, v):
        if (supp(w) | v) >> 1 and ((supp(w) | v) >> 1).bit_count() == 1:
            if len(space(w)) == 1 and reduce(v, space(w)):
                return {}
            if not w:
                return self.var(("root-marginal",))
        if not w and v == 1:
            return self.var(("root-marginal",))
        return super().RU(w, v)

    def row(self, *a):
        r = super().row(*a)
        if -3 not in r:
            return r
        r = r.copy()
        z = r.pop(-3)
        r[-2] = r.get(-2, 0) + 2 * z
        return {k: v for k, v in r.items() if v}


def main():
    prof = json.load(open(HERE / "sym_profile.json"))
    curve = [tuple(map(F, a)) for a in prof["curve"]]
    c = F(prof["c"])
    d = json.load(open(ROOT / "r3_weights.json"))
    for t in (False, True):
        s = old.Search.empty("inner")
        if t:
            s.m = Tri("inner")
        ns = get_menu(
            d,
            "inner",
            [HERE / "sym_support.json"]
            + ([HERE / "flips.json"] if (HERE / "flips.json").exists() else []),
        )
        for n in sorted(ns, key=repr):
            register(s, n)
        p = StaticSolver(s, float(c), np.asarray(curve, float))
        if t:
            v, _, sol = p.solve(lin((3, xx)))
        else:
            v, _, sol = p.solve(1 / 3, 2 / 3)
        print(t, v, flush=True)
        if t:
            nodes = set()
            for i, z in enumerate(sol.row_dual[: -p.extra]):
                if z >= -1e-10:
                    continue
                n = p.rows[p.active[i]][0]
                nodes.add(n[:-1] if n[0] in BRANCH else n)
            (HERE / "tri.json").write_text(
                json.dumps({"tri": sorted(nodes, key=repr)}, separators=(",", ":"))
            )


if __name__ == "__main__":
    main()
