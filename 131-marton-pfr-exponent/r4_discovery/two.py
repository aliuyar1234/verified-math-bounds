"""Price mirrored posterior ensembles and explicit colorings of short quotient kernels."""

from typed import *
from itertools import product as assignments
from r3_finish import price_mixtures
from r3_cert import hyperplanes


def main(a):
    prev = json.load(open(ROOT / "r3_weights.json"))
    prof = json.load(open(a.profile))
    ab = [tuple(map(F, p)) for p in prof["curve"]]
    c = F(prof["c"])
    gen = F(a.general)
    s = old.Search.empty("tworec")
    s.m.reference_cap = F(a.one)
    s.m.pair_cap = F(a.two)
    names = get_menu(prev, "tworec", [])
    raw = set()
    for path in [
        HERE / "polar_kl.json",
        HERE / "polar_outer.json",
        HERE / "improved_support.json",
    ]:
        data = json.load(open(path))
        raw.update(
            freeze(n)
            for mode, ns in data.items()
            if mode in ("outer", "kl")
            for n in ns
        )
    fs = {}

    def addflag(f):
        f = compress(f)
        w, v = f
        if widths(f) > 24:
            return
        key = code_key(
            space(tuple(t << 1 for t in w) + ((v << 1 | 1),)), ("C",) + ("X",) * 128
        )
        fs.setdefault(key, f)

    for n in raw:
        if n[0] in ("match", "klself_match", "klflag", "klpos"):
            addflag(n[1])
        if n[0] == "cyc":
            addflag((n[1], n[2]))
    for n in raw:
        if n[0].startswith("klself_"):
            n = (n[0][7:], *n[1:])
        t = n[0]
        if t in (
            "sub",
            "cond",
            "revcond",
            "cyc",
            "conv",
            "revconv",
            "bridge",
            "klflag",
            "klpos",
        ):
            if t == "sub":
                used = supp(n[1]) | supp(n[2])
            elif t in ("cond", "revcond", "cyc"):
                used = supp(n[1]) | n[2]
            elif t in ("klflag", "klpos"):
                used = supp(n[1][0]) | n[1][1] | (supp(n[2]) if t == "klflag" else 0)
            else:
                used = supp(n[1][0]) | n[1][1] | supp(n[2][0]) | n[2][1]
            ii = tuple(indices(used))
            size = len(ii)
            if size > a.size:
                continue
            for colors in assignments((0, 1), repeat=size - 1):
                mask = sum(1 << j for j, b in zip(ii, (0, *colors)) if b)
                try:
                    z = renamed(n, lambda i: (mask >> i) & 1)
                except IndexError:
                    continue
                if t in ("cyc", "sub"):
                    names.add(z)
                    if t == "cyc":
                        names.add(("proxycyc", *z[1:]))
                else:
                    for kind in ("XY"[z[3] % 2],) if t == "klflag" else ("X", "Y"):
                        names.add(("qbound", kind, *z))

    def colored(f, k):
        def vec(v):
            return sum(1 << (2 * j + k) for j in indices(v))

        return tuple(vec(r) for r in f[0]), vec(f[1])

    Fset = sorted(fs.values(), key=lambda f: (widths(f), f))
    print("flag types", len(Fset), flush=True)
    for i, f in enumerate(Fset):
        a0 = colored(f, 0)
        b0 = colored(f, 1)
        # Disjoint supports of different color can be freely interleaved.
        for g in set([f, *Fset[:12]]):
            b = colored(g, 1)
            names.add(("qpair", a0, b, "X"))
            names.add(("general", a0, b))
            names.add(("qcouple", a0, b, "1/2", "1"))
            names.add(("qcouple", a0, b, "1/2", "0"))
        names.add(("qmatch", a0))
        names.add(("proxymatch", a0))
        for k, r in (("X", 0), ("Y", 1)):
            for g in Fset[:8]:
                names.add(("proxycap", k, a0, colored(g, r)))
        for f0 in (a0, b0):
            w, v = f0
            bits = supp(w) | v
            for sh in vectors(w) if len(w) <= 4 else (0, *w):
                for j in list(indices(v ^ sh))[:4]:
                    names.add(("qbound", "XY"[j % 2], "klflag", f0, w, j, sh))
            for z, b in hyperplanes(w) if len(w) <= 4 else []:
                for k in ("X", "Y"):
                    for tag in ("cond", "revcond"):
                        for sh in (0, b):
                            names.add(("qbound", k, tag, w, v, z, sh))
        # Attach prior R4 elementary entropy rows to differences of the two flags.
        W = space(a0[0] + b0[0])
        v, u = a0[1], b0[1]
        for root, aux in ((v, u), (u, v), (v ^ u, u)):
            names.add(("cyc", join(W, aux), root, W))
            names.add(("proxycyc", join(W, aux), root, W))
            names.add(("sub", join(W, root), join(W, root ^ aux)))
        # Entropic cost of the same-type convolutions is constrained by observing
        # the two independent sums of a polar parallelogram of different types.
        A = a0
        B = b0
        off = 2 * widths(f)
        fs4 = [A, B, shifted(A, off), shifted(B, off)]
        labels = space(tuple(r for w, v in fs4 for r in w))
        o = [z[1] for z in fs4]

        def vec(z):
            return sum(o[j] for j in indices(z))

        def lv(w):
            return space(labels + tuple(vec(r) for r in w))

        for w0, v0, k0 in [
            ((3, 12), 5, (15,)),
            ((5, 10), 3, (15,)),
            ((9, 6), 3, (15,)),
            ((3, 5), 9, (6,)),
            ((15,), 3, ()),
            ((5,), 10, ()),
            ((3, 12), 5, (3,)),
        ]:
            w = lv(w0)
            v = vec(v0)
            k = lv(k0)
            names.add(("cyc", w, v, k))
            names.add(("proxycyc", w, v, k))
            for r in (0, *w0):
                for typ in ("cond", "revcond"):
                    for kind in ("X", "Y"):
                        names.add(("qbound", kind, typ, w, v, k, vec(r)))
            for kind, r in (("X", 0), ("Y", 1)):
                names.add(("proxycap", kind, flag(w, v), ((), 1 << r)))
        for w, z in [
            ((3, 12), (5, 10)),
            ((3, 12), (9, 6)),
            ((5, 10), (9, 6)),
            ((5, 2, 8), (10, 1, 4)),
            ((3, 4, 8), (12, 1, 2)),
        ]:
            names.add(("sub", lv(w), lv(z)))
    for n in sorted(names, key=repr):
        try:
            if n[0] in BRANCH:
                s.branch(n)
            elif n[0] in INVERSE and n[0] != "proxymatch":
                s.inverse(n)
            elif n[0].startswith(("q", "proxymatch")):
                s.base.append((n, s.m.row(n, c, ab, gen)))
            else:
                s.push(n)
        except IndexError:
            continue
    print("geoms", len(s.base), len(s.invs), len(s.brs), flush=True)
    sel = np.unique(np.linspace(0, len(ab) - 1, a.sources).round().astype(int))
    sub = [ab[i] for i in sel]
    p = StaticSolver(s, float(c), np.asarray(sub, float), float(gen))
    v, _, sol = p.solve(s.m.primary())
    chosen = set()
    for i, z in enumerate(sol.row_dual[: -p.extra]):
        if z >= -1e-10:
            continue
        n = p.rows[p.active[i]][0]
        chosen.add(n[:-1] if n[0] in BRANCH else n)
    print("value", v, len(chosen), flush=True)
    (HERE / a.output).write_text(
        json.dumps({"tworec": sorted(chosen, key=repr)}, separators=(",", ":"))
    )


if __name__ == "__main__":
    a = argparse.ArgumentParser()
    a.add_argument("--profile", default=str(HERE / "improved.json"))
    a.add_argument("--output", default="mirror.json")
    a.add_argument("--size", type=int, default=6)
    a.add_argument("--sources", type=int, default=12)
    a.add_argument("--one", default="5.18")
    a.add_argument("--two", default="5.66")
    a.add_argument("--general", default="4.7")
    main(a.parse_args())
