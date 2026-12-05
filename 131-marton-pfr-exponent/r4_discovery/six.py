"""Enumerate six-copy colored flags and price transfer costs on their full lattice."""

from typed import *
from itertools import combinations


def main(a):
    prev = json.load(open(ROOT / "r3_weights.json"))
    prof = json.load(open(a.profile))
    ab = [tuple(map(F, p)) for p in prof["curve"]]
    c = F(prof["c"])
    gen = F(a.general)
    s = old.Search.empty(a.mode)
    mode = s.mode
    tw = mode == "tworec"
    ks = ("X", "Y") if tw else ("X",)
    s.m.reference_cap = F(a.one)
    s.m.pair_cap = F(a.two)

    def reg(n):
        if n[0] in BRANCH:
            s.branch(n)
        elif n[0] in INVERSE and n[0] != "proxymatch":
            s.inverse(n)
        elif n[0].startswith(("q", "tr_", "proxymatch")):
            r = s.m.row(n, c, ab, gen)
            key = tuple(sorted(r.items()))
            if r and key not in s.seen:
                s.seen.add(key)
                s.base.append((n, r))
        else:
            s.push(n)

    for n in sorted(
        get_menu(
            prev,
            mode,
            [
                HERE / ("typed_new_two.json" if tw else "typed_new_one.json"),
                HERE / "mirror.json",
            ],
        ),
        key=repr,
    ):
        reg(n)
    T = old.spaces(a.size, s.m.colors[: a.size])
    fs = {}
    for t in T:
        s.shannon(t, False)
        for w, v in hyperplanes(t):
            f = flag(w, v)
            enc = space(tuple(t << 1 for t in f[0]) + ((f[1] << 1 | 1),))
            fs.setdefault(code_key(enc, s.m.special), f)
            for k, b in hyperplanes(w):
                for tag in ("cyc", "proxycyc"):
                    reg((tag, w, v, k))
                for u in (0, b):
                    for tag in ("cond", "revcond"):
                        for kind in ks:
                            reg(
                                ("qbound", kind, tag, w, v, k, u)
                                if tw
                                else ("tr_" + tag, w, v, k, u)
                            )
    flags = list(fs.values())
    small = [f for f in flags if (supp(f[0]) | f[1]).bit_count() <= 3]
    print("spaces", len(T), "flags", len(fs), "small", len(small), flush=True)
    for f in flags:
        used = supp(f[0]) | f[1]
        width = used.bit_length()
        off = width + (width % 2 if tw else 0)
        reg(("match", f, f))
        reg(("proxymatch", f))
        if tw:
            reg(("qmatch", f))
        else:
            reg(("tr_match", f, f))
        w, v = f
        for extra in set([0, *range(1, 1 << a.size)]):
            z = join(w, extra)
            if not reduce(v, z):
                continue
            for sh in vectors(z):
                for i in indices(v ^ sh):
                    reg(
                        ("qbound", "XY"[i % 2], "klflag", f, z, i, sh)
                        if tw
                        else ("tr_klflag", f, z, i, sh)
                    )
        for kind in ks:
            reg(("qbound", kind, "klpos", f) if tw else ("tr_klpos", f))
        for g in small:
            gz = shifted(g, off)
            for kind in ks:
                reg(("proxycap", kind, f, g))
            reg(("general", f, gz))
            reg(("mix", f, gz, "1/2"))
            if tw:
                for kind in ks:
                    reg(("qpair", f, gz, kind))
                for alpha in (0, 1):
                    reg(("qcouple", f, gz, "1/2", str(alpha)))
            else:
                reg(("tr_mix", f, gz, "1/2"))
                reg(("tr_general", f, gz))
        blocks = parts(w) + [1 << i for i in indices(v & ~supp(w))]
        for k in range(1, len(blocks)):
            for cut in combinations(blocks, k):
                mask = sum(cut)
                if not v & mask or not v & ~mask:
                    continue
                g = tuple(r for r in w if r & mask), v & mask
                h = tuple(r for r in w if r & ~mask), v & ~mask
                for tag in ("conv", "revconv"):
                    for kind in ks:
                        reg(("qbound", kind, tag, g, h) if tw else ("tr_" + tag, g, h))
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
    a.add_argument("--profile", default=str(HERE / "improved.json"))
    a.add_argument("--output", required=True)
    a.add_argument("--mode", default="tworec")
    a.add_argument("--size", type=int, default=5)
    a.add_argument("--sources", type=int, default=14)
    a.add_argument("--one", default="5.224")
    a.add_argument("--two", default="5.61")
    a.add_argument("--general", default="4.682")
    main(a.parse_args())
