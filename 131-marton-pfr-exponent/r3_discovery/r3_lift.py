"""Price quotient and fibre geometries on posterior ensembles found by previous solves."""

from r3_search import *
from r3_network import families
from r2_search import freeze
from collections import Counter
import os


def chosen(s, mode, limit):
    pool = json.loads(Path("r3_static_menu.json").read_text())[mode]
    nets = {}
    rank = Counter()

    def add(f, value):
        f = compress(f)
        w, v = f
        k = code_key(space(tuple(t << 1 for t in w) + ((v << 1 | 1),)), s.m.special)
        rank[k] += value
        nets[k] = f

    for n in map(freeze, pool):
        if n[0] in ("match", "conv", "revconv", "bridge", "mix"):
            for f in n[1:3]:
                add(f, 4 if n[0] == "match" else 1)
        if n[0] in ("cyc", "cond", "revcond"):
            add((n[1], n[2]), 1)
    return [nets[k] for k, n in rank.most_common(limit)]


def local(s, fs, branches=True):
    pp = []
    off = 0
    for f in fs:
        pp.append(shifted(f, off))
        off += (supp(f[0]) | f[1]).bit_length()
    if off > 63:
        return
    labels = space(tuple(t for w, v in pp for t in w))

    def lv(v):
        return sum(pp[j][1] for j in indices(v))

    def lift(w):
        return space(labels + tuple(lv(t) for t in w))

    kernel = (
        tuple(str(i) for i in range(len(fs))) if len(set(fs)) > 1 else ("Z",) * len(fs)
    )
    for t in old.spaces(len(fs), kernel):
        if len(set(fs)) == 1 and not s.m.ref:
            s.push(("fiberpos", fs[0], t))
        pls = list(hyperplanes(t))
        for (u, _), (w, _) in combinations(pls, 2):
            s.push(("sub", lift(u), lift(w)))
        for w, v in pls:
            W = lift(w)
            V = lv(v)
            f = flag(W, V)
            s.inverse(("match", f, f))
            if not s.m.ref and not s.m.kl:
                for a in vectors(w):
                    s.push(("direct", f, V ^ lv(a))) if not reduce(
                        (V ^ lv(a)) ^ f[1], f[0]
                    ) else None
            if s.m.kl:
                s.push(("klpos", f))
                for a in (0, *f[0]):
                    for j in indices(f[1] ^ a):
                        s.push(("klflag", f, f[0], j, a))
            for z, b in hyperplanes(w):
                Z = lift(z)
                if branches:
                    s.branch(("cyc", W, V, Z))
                if not s.m.ref:
                    for h in (0, b):
                        for tag in ("cond", "revcond"):
                            s.push((tag, W, V, Z, lv(h)))
            b = supp(f[0]) | f[1]
            for mask in parts(f[0]) + [1 << i for i in indices(f[1] & ~supp(f[0]))]:
                if not (mask & f[1] and ~mask & f[1]):
                    continue
                g = tuple(x for x in f[0] if x & mask), f[1] & mask
                h = tuple(x for x in f[0] if not x & mask), f[1] & ~mask
                if not s.m.ref:
                    for tag in ("conv", "revconv"):
                        s.push((tag, g, h))
                        s.push((tag, h, g))
                if max((supp(j[0]) | j[1]).bit_count() for j in (g, h)) <= 16:
                    s.inverse(("mix", g, h, "1/2"))


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", default="outer")
    ap.add_argument("--limit", type=int, default=30)
    ap.add_argument("--size", type=int, default=4)
    ap.add_argument("--hetero", action="store_true")
    ap.add_argument("--seed", default="r3_static.json")
    ap.add_argument("--sources", type=int, default=16)
    ap.add_argument("--output", required=True)
    a = ap.parse_args()
    d = json.loads(Path(a.seed).read_text())
    c = F(d["c"])
    curve = [tuple(map(F, a)) for a in d["curve"]]
    s = old.Search.empty(a.mode)
    mode = a.mode if a.mode != "kl" else "outer"
    for n in old.stored_names(str(ROOT / "r2_weights.json"), a.mode):
        if not n[0].startswith("klself_"):
            register(s, n)
    for n in json.loads(Path("r3_static_menu.json").read_text())[mode]:
        n = freeze(n)
        if a.mode == "kl" and n[0] == "direct":
            continue
        register(s, n)
    fs = chosen(s, mode, a.limit)
    for f in fs:
        local(s, [f] * a.size)
        if a.hetero:
            for g in [((), 1), ((), 3), ((3,), 1)]:
                if g != f:
                    local(s, [f, g, g, f] if a.size == 4 else [f, g, f])
    print("geoms", len(s.base), len(s.invs), len(s.brs), flush=True)
    ns = set()
    curve = [
        curve[i]
        for i in sorted(
            set(np.linspace(0, len(curve) - 1, a.sources).round().astype(int))
        )
    ]
    for cap in (float(c) + 0.07, float(c), float(c) - 0.07):
        p = StaticSolver(s, cap, np.asarray(curve, float))
        print("lp", len(p.rows), len(p.idx), flush=True)
        for t in [None] if a.mode != "inner" else [0.3, 0.7, 0.95, 0.999, 0.1]:
            v, _, sol = p.solve(s.m.primary()) if t is None else p.solve(t, 1 - t)
            for i, z in enumerate(sol.row_dual[: -p.extra]):
                if z >= -1e-8:
                    continue
                n = p.rows[p.active[i]][0]
                ns.add(n[:-1] if n[0] in BRANCH else n)
            Path(a.output).write_text(
                json.dumps({a.mode: sorted(ns, key=repr)}, separators=(",", ":"))
            )
            print(cap, t, v, len(ns), flush=True)
