"""Close active diagrams under dual intervals and test rectangular binary codes."""

from separate import *


def main(a):
    prev = json.load(open(ROOT / "r3_weights.json"))
    prof = json.load(open(a.profile))
    ab = [tuple(map(F, p)) for p in prof["curve"]]
    c = F(prof["c"])
    s = old.Search.empty(a.mode)
    mode = s.mode
    gen = F("4.69") if mode == "kl" else c + 1
    pools = set()
    for path in [
        Path(a.support),
        HERE / "polar_kl.json",
        HERE / "polar_outer.json",
        HERE / "fibring_outer.json",
        HERE / "fibring_kl.json",
        HERE / "separated_kl.json",
        HERE / "separated_outer.json",
    ]:
        data = json.load(open(path))
        pools.update(
            freeze(n)
            for mode, ns in data.items()
            if mode in ("outer", "kl")
            for n in ns
        )
        for n in map(freeze, data.get(mode, [])):
            if n[0].startswith("klself_"):
                n = (n[0][7:], *n[1:])
            register(s, n)

    def state(f):
        f = flag(*f)
        w, v = f
        s.inverse(("match", f, f))
        if mode == "kl":
            s.push(("klpos", f))
        for sh in (0, *w[:3]):
            rep = v ^ sh
            if mode == "kl":
                s.push(("klupper", f, rep))
                for j in list(indices(rep))[:3]:
                    s.push(("klflag", f, w, j, sh))
            else:
                s.push(("direct", f, rep))
        for block in parts(w) + [1 << i for i in indices(v & ~supp(w))]:
            if not v & block or not v & ~block:
                continue
            g = tuple(r for r in w if r & block), v & block
            h = tuple(r for r in w if r & ~block), v & ~block
            for b, d in ((g, h), (h, g)):
                for tag in ("conv", "revconv"):
                    s.push((tag, b, d))
        return f

    def chain(k, v, b):
        for u, t in ((v, b), (b, v), (v ^ b, b)):
            W = join(k, t)
            state((W, u))
            s.branch(("cyc", W, u, k))
            for z in (0, t):
                for tag in ("cond", "revcond"):
                    s.push((tag, W, u, k, z))
            s.push(("sub", join(k, u), join(k, u ^ t)))

    def cy(k, w, top):
        v = next(r for r in top if reduce(r, w))
        b = next(r for r in w if reduce(r, k))
        chain(k, v, b)

    def dualf(f):
        w, v = compress(f)
        n = widths((w, v))
        u = orth(join(w, v), n)
        z = orth(w, n)
        return flag(u, next(r for r in z if reduce(r, u)))

    for row in sorted(pools, key=repr):
        typ, *q = row
        if typ.startswith("klself_"):
            typ = typ[7:]
        if typ in ("sub", "cond", "revcond", "cyc"):
            m = supp(q[0]) | (supp(q[1]) if typ == "sub" else q[1] | supp(q[2]))
            ii = tuple(indices(m))
            n = len(ii)
            if n > 45:
                continue

            def red(w):
                return space(tuple(remap(r, ii) for r in w))

            def D(w):
                return orth(red(w), n)

            if typ == "sub":
                s.push(("sub", D(q[0]), D(q[1])))
                continue
            W, v, K = q[:3]
            w = red(W)
            v = remap(v, ii)
            k = red(K)
            if typ == "cyc":
                cy(orth(join(w, v), n), orth(w, n), orth(k, n))
            else:
                u = remap(q[1] ^ q[3], ii)
                low, high = orth(join(w, v), n), orth(join(k, u), n)
                if low == high:
                    continue
                t = next(r for r in orth(w, n) if reduce(r, low))
                for tag in ("cond", "revcond"):
                    s.push((tag, high, t, low, 0))
                state((high, t))
                state((low, t))
        elif typ in ("match", "conv", "revconv", "mix", "general", "bridge"):
            f, g = dualf(q[0]), dualf(q[1])
            state(f)
            state(g)
            if typ in ("conv", "revconv", "mix", "general"):
                f, g = product(f, g)
                K = space(f[0] + g[0])
                chain(K, f[1], g[1])
                s.inverse(("mix", f, g, "1/2"))
    for nr, nc in [(3, 3), (4, 4), (6, 6), (4, 9), (2, 4)]:
        n = nr * nc
        generators = [
            sum(1 << (i * nc + j) for i in range(nr) for j in range(nc) if test(i, j))
            for test in (
                lambda i, j: i % 2,
                lambda i, j: j % 2,
                lambda i, j: i >= nr // 2,
                lambda i, j: j >= nc // 2,
                lambda i, j: (i + j) % 3 == 0,
                lambda i, j: True,
            )
        ]
        for choice in combinations(generators, 4):
            t = space(choice)
            if len(t) != 4:
                continue
            for w, v in hyperplanes(t):
                for k, b in hyperplanes(w):
                    chain(k, v, b)
                    cy(orth(t, n), orth(w, n), orth(k, n))
    print("geoms", len(s.base), len(s.invs), len(s.brs), flush=True)
    sel = np.unique(np.linspace(0, len(ab) - 1, a.sources).round().astype(int))
    sub = [ab[i] for i in sel]
    p = StaticSolver(s, float(c), np.asarray(sub, float), float(gen))
    val, _, sol = p.solve(s.m.primary())
    chosen = set()
    for i, z in enumerate(sol.row_dual[: -p.extra]):
        if z >= -1e-10:
            continue
        n = p.rows[p.active[i]][0]
        chosen.add(n[:-1] if n[0] in BRANCH else n)
    print("fixed", val, len(chosen), flush=True)
    (HERE / a.output).write_text(
        json.dumps({mode: sorted(chosen, key=repr)}, separators=(",", ":"))
    )


if __name__ == "__main__":
    a = argparse.ArgumentParser()
    a.add_argument("--mode", default="kl")
    a.add_argument("--profile", default=str(HERE / "kl_improved.json"))
    a.add_argument("--support", default=str(HERE / "kl_improved_support.json"))
    a.add_argument("--output", required=True)
    a.add_argument("--sources", type=int, default=10)
    main(a.parse_args())
