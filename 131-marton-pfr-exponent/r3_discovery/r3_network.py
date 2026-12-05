"""Generate conditioned sums and fibres of series/parallel binary copy diagrams."""

from r3_search import *
from itertools import combinations_with_replacement
from collections import Counter
import os


def merge(f, g, op):
    w, v = f
    z, u = g
    return flag(
        space(w + z) if op == "P" else join(space(w + z), v ^ u),
        v ^ u if op == "P" else v,
    )


def families(size, level):
    nets = {}

    def add(f):
        f = compress(f)
        w, v = f
        k = code_key(
            space(tuple(t << 1 for t in w) + ((v << 1 | 1),)), ("C",) + ("X",) * 128
        )
        if k not in nets:
            nets[k] = f

    for j in range(1, size + 1):
        add(((), (1 << j) - 1))
        add((space(tuple(1 ^ (1 << i) for i in range(1, j))), 1))
    first = list(nets.values())
    if level:
        for i, f in enumerate(first):
            m = (supp(f[0]) | f[1]).bit_length()
            for g in first[: i + 1]:
                n = (supp(g[0]) | g[1]).bit_length()
                if n + m > 12 or min(n, m) > 3:
                    continue
                for op in ("S", "P"):
                    add(merge(f, shifted(g, m), op))
    return list(nets.values())


def network(s, size, level, pairlimit):
    inner = s.mode == "inner"
    root = ((), 1)
    ref = s.m.ref
    kl = s.m.kl
    seen = set()

    def shape(f):
        w, v = flag(*f)
        k = code_key(space(tuple(a << 1 for a in w) + ((v << 1) | 1,)), s.m.special)
        return k

    def st(f):
        f = flag(*f)
        key = shape(f)
        if key in seen:
            return
        seen.add(key)
        w, v = f
        s.inverse(("match", f, f))
        if not ref and not kl:
            for a in (0, *w):
                s.push(("direct", f, v ^ a))
        if kl:
            s.push(("klpos", f))
            for a in (0, *w):
                for i in indices(v ^ a):
                    s.push(("klflag", f, w, i, a))

    def combine(f, g):
        p = merge(f, g, "P")
        sr = merge(f, g, "S")
        st(p)
        st(sr)
        for a, b in ((f, g), (g, f)):
            if not ref:
                for t in ("conv", "revconv"):
                    s.push((t, a, b))
                K = space(f[0] + g[0])
                W = join(K, f[1] ^ g[1])
                for t in ("cond", "revcond"):
                    s.push((t, W, a[1], a[0], 0))
        return p, sr

    fam = families(size, level)
    lens = [(supp(f[0]) | f[1]).bit_length() for f in fam]
    print("network species", len(fam), Counter(lens), flush=True)
    for i, j, k in combinations_with_replacement(range(len(fam)), 3):
        lengths = (lens[i], lens[j], lens[k])
        if sum(lengths) > size or sorted(lengths)[1] > pairlimit:
            continue
        if level and min(lengths) > 1 and sum(lengths) > 10:
            continue
        if level and max(lengths) > 16 and sum(lengths) > max(lengths) + 3:
            continue
        a = fam[i]
        b = shifted(fam[j], lengths[0])
        c = shifted(fam[k], sum(lengths[:2]))
        fs = (a, b, c)
        K = space(tuple(t for w, v in fs for t in w))
        tri = tuple(a[1] ^ b[1] for a, b in ((a, b), (a, c), (b, c)))
        total = join(K, tri[0], tri[1])
        high = join(K, a[1] ^ b[1] ^ c[1])
        for a, b, c in (
            (fs[0], fs[1], fs[2]),
            (fs[1], fs[2], fs[0]),
            (fs[2], fs[0], fs[1]),
        ):
            p, sr = combine(b, c)
            pp, sp = combine(a, p)
            ps, ssr = combine(a, sr)
            # Conditional entropy and R of the two presentations coincide by
            # independent labels and the known parity. All rows use literal flags.
            for W, V, low in [
                (join(K, b[1] ^ c[1]), a[1] ^ b[1], K),
                (join(high, a[1]), b[1], high),
            ]:
                s.branch(("cyc", W, V, low))
                st(flag(W, V))
            if s.mode in ("outer", "inner", "kl"):
                for r, t in ((a, p), (a, sr)):
                    if (supp(r[0]) | r[1]).bit_count() + (
                        supp(t[0]) | t[1]
                    ).bit_count() <= 12:
                        s.inverse(("mix", r, t, "1/2"))
            s.push(("sub", join(K, a[1] ^ b[1]), join(K, a[1] ^ c[1])))
            s.push(("sub", join(high, b[1]), join(high, c[1])))
            s.push(("sub", join(K, a[1] ^ b[1], c[1]), join(K, a[1], b[1] ^ c[1])))
            # Diminishing entropy gains for adding a third independent block.
            s.push(
                ("sub", join(K, a[1] ^ b[1], c[1]), join(K, a[1] ^ b[1] ^ c[1], b[1]))
            )
            if inner:
                for f in (p, sr, ps, sp):
                    w, v = f
                    W = join(tuple(t << 1 for t in w), 1)
                    for low, z in [(space(tuple(t << 1 for t in w)), 1)]:
                        s.branch(("ucyc", W, v << 1, low))
    print("network finished", len(s.base), len(s.invs), len(s.brs), flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", default="outer")
    ap.add_argument("--level", type=int, default=0)
    ap.add_argument("--size", type=int, default=36)
    ap.add_argument("--pairlimit", type=int, default=4)
    ap.add_argument("--seed", default="r3_static.json")
    ap.add_argument("--sources", type=int, default=10)
    ap.add_argument("--output", required=True)
    args = ap.parse_args()
    d = json.loads(Path(args.seed).read_text())
    c = F(d["c"])
    curve = [tuple(map(F, a)) for a in d["curve"]]
    s = old.Search.empty(args.mode)
    for n in old.stored_names(str(ROOT / "r2_weights.json"), args.mode):
        register(s, n)
    for n in json.loads(Path("r3_static_menu.json").read_text())[args.mode]:
        register(s, old.freeze(n))
    network(s, args.size, args.level, args.pairlimit)
    subset = [
        curve[i]
        for i in sorted(
            set(np.linspace(0, len(curve) - 1, args.sources).round().astype(int))
        )
    ]
    ns = set()
    for cap in (float(c) + 0.12, float(c), float(c) - 0.075):
        p = StaticSolver(s, cap, np.asarray(subset, float))
        print("program", len(p.rows), len(p.idx), flush=True)
        for t in [None] if args.mode == "outer" else [0.3, 0.7, 0.999, 0.1, 0.95]:
            v, _, sol = p.solve(s.m.primary()) if t is None else p.solve(t, 1 - t)
            for i, z in enumerate(sol.row_dual[: -p.extra]):
                if z >= -1e-8:
                    continue
                n = p.rows[p.active[i]][0]
                ns.add(n[:-1] if n[0] in BRANCH else n)
            print(cap, t, v, len(ns), flush=True)
            Path(args.output).write_text(
                json.dumps({args.mode: sorted(ns, key=repr)}, separators=(",", ":"))
            )
