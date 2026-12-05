"""Price typed lifts of successful diagonal four-channel geometries."""

from search import *
from bootstrap import get_menu
from functools import lru_cache


def renamed(n, pattern):
    @lru_cache(None)
    def ix(i):
        # Keep the axes compressed within each type. Replicating both colors
        # can otherwise exceed the checker's diagram with no new information.
        j = pattern(i)
        return 2 * sum(pattern(k) == j for k in range(i)) + j

    def vec(x):
        return sum(1 << ix(i) for i in indices(x))

    def code(w):
        return space(tuple(map(vec, w)))

    def fl(f):
        return code(f[0]), vec(f[1])

    t, *a = n
    if t in ("sub",):
        return (t, *map(code, a))
    if t in ("minor",):
        return (t, code(a[0]), vec(a[1]))
    if t == "column_gain":
        return (t, code(a[0]), a[1], vec(a[2]), ix(a[3]))
    if t == "cyc":
        return t, code(a[0]), vec(a[1]), code(a[2])
    if t in ("cond", "revcond"):
        return t, code(a[0]), vec(a[1]), code(a[2]), vec(a[3])
    if t in ("match", "mix", "conv", "revconv", "bridge", "general"):
        return (t, fl(a[0]), fl(a[1]), *a[2:])
    if t == "klflag":
        oldf = decode_f(a[0])
        f = decode_f(fl(oldf))
        return t, f, code(a[1]), ix(a[2]), vec(oldf[1] ^ a[3]) ^ f[1]
    if t in ("direct", "klupper"):
        return t, fl(a[0]), vec(a[1])
    if t == "klpos":
        return t, fl(a[0])
    return None


def main(a):
    prev = json.load(open(ROOT / "r3_weights.json"))
    prof = json.load(open(a.profile))
    curve = [tuple(map(F, p)) for p in prof["curve"]]
    c = F(prof["c"])
    gen = F(a.general)
    s = old.Search.empty(a.mode)
    mode = s.mode
    s.m.reference_cap = F(a.one)
    s.m.pair_cap = F(a.two)
    names = get_menu(prev, mode, [])
    pool = set()
    for path in [
        HERE / "polar_outer.json",
        HERE / "polar_kl.json",
        HERE / "outer.json",
        HERE / "kl.json",
    ]:
        for vs in json.load(open(path)).values():
            pool.update(map(freeze, vs))
    fs = set()
    for n in pool:
        if n[0].startswith("klself_"):
            n = (n[0][7:], *n[1:])
        patterns = [
            lambda i: 0,
            lambda i: i % 2,
            lambda i: (i // 2) % 2,
            lambda i: (i // 3) % 2,
            lambda i: (i // 4) % 2,
            lambda i: (i // 6) % 2,
            lambda i: i % 3 == 0,
            lambda i: i % 4 == 0,
            lambda i: i == 0,
            lambda i: int(i >= 2),
            lambda i: int(i >= 4),
        ]
        if mode == "symrec":
            patterns = [None]
        for pat in patterns:
            z = renamed(n, pat) if pat else n
            if not z:
                continue
            t = z[0]
            if t in ("sub", "minor", "column_gain", "cyc", "match", "mix", "general"):
                names.add(z)
            if t in ("cond", "revcond", "conv", "revconv", "bridge", "klflag", "klpos"):
                if mode == "tworec":
                    for kind in ("XY"[z[3] % 2],) if t == "klflag" else ("X", "Y"):
                        names.add(("qbound", kind, *z))
                elif mode == "symrec":
                    names.add(("tr_" + t, *z[1:]))
                elif mode == "gen" and t in (
                    "cond",
                    "revcond",
                    "conv",
                    "revconv",
                    "bridge",
                ):
                    names.add(z)
            if mode == "gen" and t == "direct":
                names.add(z)
            if t == "cyc" and mode in ("symrec", "tworec"):
                names.add(("proxycyc", *z[1:]))
                fs.add(flag(z[1], z[2]))
            if t == "match" and mode in ("symrec", "tworec"):
                f = z[1]
                fs.add(f)
                names.add(("proxymatch", f))
                if mode == "tworec":
                    names.add(("qmatch", f))
            if t == "mix" and mode in ("symrec", "tworec"):
                if mode == "tworec":
                    f, g = z[1:3]
                    for w in (F(1, 2), F(z[3])):
                        for u in (max(0, 2 * w - 1), min(1, 2 * w)):
                            names.add(("qcouple", f, g, str(w), str(u)))
                else:
                    names.add(("tr_mix", *z[1:]))
            if t in ("match", "general") and mode == "symrec":
                names.add(("tr_" + t, *z[1:]))
            if t in ("mix", "conv", "revconv", "general") and mode == "tworec":
                f, g = z[1:3]
                for kind in ("X", "Y"):
                    names.add(("qpair", f, g, kind))
    if mode in ("symrec", "tworec"):
        kinds = ["X"] if mode == "symrec" else ["X", "Y"]
        for f in fs:
            for kind in kinds:
                for g in [((), 1), ((), 2), ((), 3), ((3,), 1), ((3,), 5)]:
                    names.add(("proxycap", kind, f, g))
    for n in sorted(names, key=repr):
        try:
            if n[0] in BRANCH:
                s.branch(n)
            elif n[0] in INVERSE and n[0] != "proxymatch":
                s.inverse(n)
            elif n[0].startswith(("klself_", "tr_", "q", "proxymatch")):
                s.base.append((n, s.m.row(n, c, curve, gen)))
            else:
                s.push(n)
        except IndexError:
            # Very widely spaced typed outputs do not fit the literal copy frame.
            continue
    sel = sorted(set([*range(0, len(curve), 7), 60, len(curve) - 1]))
    ab = [curve[i] for i in sel]
    print("geoms", len(s.base), len(s.invs), len(s.brs), flush=True)
    p = StaticSolver(s, float(c), np.asarray(ab, float), float(gen))
    v, _, sol = p.solve(s.m.primary())
    chosen = set()
    for i, z in enumerate(sol.row_dual[: -p.extra]):
        if z >= -1e-10:
            continue
        n = p.rows[p.active[i]][0]
        chosen.add(n[:-1] if n[0] in BRANCH else n)
    print(v, len(chosen), flush=True)
    (HERE / a.output).write_text(
        json.dumps({mode: sorted(chosen, key=repr)}, separators=(",", ":"))
    )


if __name__ == "__main__":
    a = argparse.ArgumentParser()
    a.add_argument("--mode", required=True)
    a.add_argument("--output", required=True)
    a.add_argument("--profile", default=str(HERE / "sym_profile.json"))
    a.add_argument("--general", default="4.95")
    a.add_argument("--one", default="5.30")
    a.add_argument("--two", default="5.70")
    main(a.parse_args())
