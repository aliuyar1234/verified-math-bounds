"""Substitute posterior flags into each input of active 4–9 copy diagrams."""

from separate import *
from polar import parity, star
from itertools import cycle


def main(a):
    prev = json.load(open(ROOT / "r3_weights.json"))
    prof = json.load(open(a.profile))
    ab = [tuple(map(F, p)) for p in prof["curve"]]
    c = F(prof["c"])
    s = old.Search.empty(a.mode)
    mode = s.mode
    gen = F("4.85") if mode == "kl" else c + 1
    menu = set(map(freeze, json.load(open(a.support))[mode]))
    raw = set(menu)
    for path in [HERE / "polar_kl.json", HERE / "polar_outer.json"]:
        for vs in json.load(open(path)).values():
            raw.update(map(freeze, vs))
    for n in sorted(menu, key=repr):
        register(s, n)
    flags = sorted(
        {
            compress(n[1])
            for n in raw
            if n[0] in ("match", "klself_match") and widths(compress(n[1])) <= 6
        },
        key=lambda f: (widths(f), f),
    )
    leaves = list(
        dict.fromkeys(
            [
                ((), 1),
                parity(2),
                star(2),
                parity(3),
                star(3),
                ((3,), 5),
                ((6, 10), 3),
                *flags,
            ]
        )
    )
    print("leaves", len(leaves), "seeds", len(raw), flush=True)
    tested = 0
    for name in sorted(raw, key=repr):
        typ, *args = name
        if typ.startswith("klself_"):
            typ = typ[7:]
        if typ in ("sub",):
            mask = supp(args[0]) | supp(args[1])
        elif typ in ("cond", "revcond", "cyc"):
            mask = supp(args[0]) | args[1] | supp(args[2])
        elif typ in ("bridge", "match", "mix", "conv", "revconv", "general"):
            mask = supp(args[0][0]) | args[0][1] | supp(args[1][0]) | args[1][1]
        elif typ in ("direct", "klflag", "klupper", "klpos"):
            mask = supp(args[0][0]) | args[0][1]
        else:
            continue
        axis = tuple(indices(mask))
        n = len(axis)
        if not 2 <= n <= a.kernel:
            continue
        patterns = set()
        for f in leaves[: a.leaves]:
            for g in leaves[: a.partners]:
                for block in (1, 2, 3, n):
                    for off in (0, 1):
                        patterns.add(
                            tuple((f, g)[(j // block + off) % 2] for j in range(n))
                        )
                patterns.add((g,) + (f,) * (n - 1))
                patterns.add((f,) + (g,) * (n - 1))
        for pattern in patterns:
            if sum(map(widths, pattern)) > 36:
                continue
            pp = {}
            offset = 0
            for j, f in zip(axis, pattern):
                pp[j] = shifted(f, offset)
                offset += widths(f)

            def vec(r):
                return sum(pp[j][1] for j in indices(r))

            def code(w, used=mask):
                return space(
                    tuple(r for i in indices(used) for r in pp[i][0])
                    + tuple(vec(r) for r in w)
                )

            def fl(f):
                return flag(code(f[0], supp(f[0]) | f[1]), vec(f[1]))

            if typ == "sub":
                s.push(("sub", code(args[0]), code(args[1])))
            elif typ == "cyc":
                s.branch(("cyc", code(args[0]), vec(args[1]), code(args[2])))
            elif typ in ("cond", "revcond"):
                s.push((typ, code(args[0]), vec(args[1]), code(args[2]), vec(args[3])))
            elif typ in ("match", "mix", "general"):
                s.inverse((typ, fl(args[0]), fl(args[1]), *args[2:]))
            elif typ in ("conv", "revconv", "bridge"):
                f, g = fl(args[0]), fl(args[1])
                if typ == "bridge" and not reduce(
                    f[1], space(f[0] + g[0] + (f[1] ^ g[1],))
                ):
                    continue
                s.push((typ, f, g))
            else:
                f = fl(args[0])
                w, v = f
                if mode == "kl":
                    s.push(("klpos", f))
                    for shift in (0, *w[:3]):
                        for j in list(indices(v ^ shift))[:3]:
                            s.push(("klflag", f, w, j, shift))
                else:
                    for shift in (0, *w[:3]):
                        s.push(("direct", f, v ^ shift))
            tested += 1
    print("tested", tested, "geoms", len(s.base), len(s.invs), len(s.brs), flush=True)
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
    a.add_argument("--profile", default=str(HERE / "klprofile.json"))
    a.add_argument("--support", default=str(HERE / "klsupport.json"))
    a.add_argument("--output", required=True)
    a.add_argument("--sources", type=int, default=10)
    a.add_argument("--leaves", type=int, default=9)
    a.add_argument("--partners", type=int, default=3)
    a.add_argument("--kernel", type=int, default=9)
    main(a.parse_args())
