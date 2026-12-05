"""Enumerate quotient planes in nested four-channel polar diagrams."""

from search import *
from itertools import combinations_with_replacement
from r3_network import merge
from r3_finish import round_up


def parity(n):
    return (), (1 << n) - 1


def star(n):
    return space(tuple(1 | (1 << i) for i in range(1, n))), 1


def subs(s, fs, top=36):
    os = []
    base = []
    off = 0
    for f in fs:
        g = shifted(f, off)
        os.append(g[1])
        base.extend(g[0])
        off += widths(f)
    if off > top:
        return
    cache = {}

    def lift(v):
        return sum(u for j, u in enumerate(os) if v >> j & 1)

    def L(z):
        if z not in cache:
            cache[z] = space(tuple(base) + tuple(lift(v) for v in z))
        return cache[z]

    def inverse(f, g):
        if s.mode == "kl":
            n = ("klself_match", f, f)
            row = s.m.row(n, s.m.kl_cap, [])
            k = tuple(sorted(row.items()))
            if k not in s.seen:
                s.seen.add(k)
                s.base.append((n, row))
        else:
            s.inverse(("match", f, f))

    for w0, v in [
        ((3,), 1),
        ((12,), 4),
        ((3,), 5),
        ((12,), 5),
        ((3, 12), 5),
        ((5, 10), 3),
        ((9, 6), 3),
        ((15,), 3),
        ((15,), 5),
        ((15,), 6),
        ((3, 5, 9), 1),
        ((3, 5), 9),
        ((3, 9), 5),
        ((3, 12), 1),
        ((15, 3), 5),
        ((7,), 9),
        ((14,), 3),
        ((15,), 1),
        ((3,), 13),
        ((7,), 1),
        ((14,), 2),
        ((3, 5), 1),
        ((3, 12, 5), 1),
        ((3, 5, 9), 1),
        ((), 15),
        ((), 3),
        ((), 7),
    ]:
        w0 = space(w0)
        W = L(w0)
        V = lift(v)
        if not reduce(V, W):
            continue
        f = flag(W, V)
        inverse(f, f)
        if s.mode == "inner":
            cw = join(tuple(r << 1 for r in W), 1)
            lo = space(tuple(r << 1 for r in W))
            s.branch(("ucyc", cw, V << 1, lo))
        if not s.m.kl:
            for t in (0, *f[0][:3]):
                s.push(("direct", f, t ^ f[1]))
        else:
            s.push(("klpos", f))
            for t in (0, *f[0][:3]):
                for i in list(indices(t ^ f[1]))[:2]:
                    s.push(("klflag", f, f[0], i, t))
        for z, b in hyperplanes(w0):
            Z = L(z)
            s.branch(("cyc", W, V, Z))
            for h in (0, lift(b)):
                for tag in ("cond", "revcond"):
                    s.push((tag, W, V, Z, h))
            s.push(("sub", join(Z, V), join(Z, V ^ lift(b))))
        pieces = parts(f[0]) + [1 << i for i in indices(f[1] & ~supp(f[0]))]
        for j in range(1, len(pieces)):
            m = sum(pieces[:j])
            if not f[1] & m or not f[1] & ~m:
                continue
            g = tuple(r for r in f[0] if r & m), f[1] & m
            h = tuple(r for r in f[0] if r & ~m), f[1] & ~m
            for b, d in ((g, h), (h, g)):
                for tag in ("conv", "revconv"):
                    s.push((tag, b, d))


def run(a):
    d = json.load(open(ROOT / "r3_weights.json"))
    prof = json.load(open(HERE / "profile.json"))
    mode = a.mode
    curve = [tuple(map(F, t)) for t in prof["curve"]]
    c = F(prof["c"])
    s = old.Search.empty(mode)
    gen = c + 1
    if mode == "kl":
        cap = F("4.395")
        s.m.kl_cap = cap
        curve.extend(tuple(map(F, t)) for t in d["kl_curve"])
        gen = F("5.0881")
    names = (
        collect(d, mode, [HERE / "outer.json", HERE / "kl.json", HERE / "kernels.json"])
        if mode != "inner"
        else set(map(freeze, json.load(open(HERE / "support.json"))["inner"]))
    )
    make(s, names, c, curve, gen)
    lo = [parity(1), parity(2), star(2), parity(3), star(3), parity(4), star(4)]
    fs = (
        lo
        + [parity(j) for j in [5, 6, 8, 9, 12, 16, 18]]
        + [star(j) for j in [5, 6, 8, 9, 12, 16, 18]]
    )
    fs.extend(
        [
            compress(merge(x, shifted(y, widths(x)), k))
            for x in lo
            for y in lo[1:]
            for k in ("P", "S")
            if widths(x) + widths(y) <= 7
        ]
    )
    fs = list(dict.fromkeys(fs))
    combos = set()
    for f in fs:
        for g in lo[: a.breadth]:
            for seq in [
                (f, g, f, g),
                (f, f, g, g),
                (f, g, g, f),
                (f, g, g, g),
                (g, f, f, f),
                (f, g, lo[0], lo[0]),
                (f, g, lo[1], lo[2]),
            ]:
                if sum(map(widths, seq)) <= 36:
                    combos.add(seq)
    if a.shapes:
        combos = {u for u in combos if min(map(widths, u)) >= a.shapes}
    print("patterns", len(combos), flush=True)
    for i, seq in enumerate(sorted(combos)):
        subs(s, seq)
        if i % 400 == 0:
            print("at", i, "bases", len(s.base), "branches", len(s.brs), flush=True)
    print("geoms", len(s.base), len(s.invs), len(s.brs), flush=True)
    sel = np.unique(np.linspace(0, len(curve) - 1, a.sources).round().astype(int))
    sel = np.unique(np.r_[sel, [int(len(curve) * 0.74)]])
    targets = [None] if mode != "inner" else [F(1, 10), F(2, 5), F(4, 5), F(97, 100)]
    p = StaticSolver(
        s, float(c), np.asarray([curve[i] for i in sel], float), float(gen)
    )
    chosen = set()
    for t in targets:
        v, _, sol = (
            p.solve(s.m.primary()) if t is None else p.solve(float(t), 1 - float(t))
        )
        for i, z in enumerate(sol.row_dual[: -p.extra]):
            if z >= -1e-10:
                continue
            n = p.rows[p.active[i]][0]
            chosen.add(n[:-1] if n[0] in BRANCH else n)
        print("optimum", str(t), v, len(chosen), flush=True)
        (HERE / a.output).write_text(
            json.dumps({mode: sorted(chosen, key=repr)}, separators=(",", ":"))
        )


if __name__ == "__main__":
    a = argparse.ArgumentParser()
    a.add_argument("--mode", default="outer")
    a.add_argument("--sources", type=int, default=10)
    a.add_argument("--breadth", type=int, default=3)
    a.add_argument("--shapes", type=int, default=0)
    a.add_argument("--output", required=True)
    run(a.parse_args())
