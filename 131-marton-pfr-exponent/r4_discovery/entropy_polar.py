"""Generate polar rows directly in the entropic reference programs."""

from typed import *
from polar import parity, star
from itertools import permutations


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
            row = s.m.row(n, c, ab, gen)
            key = tuple(sorted(row.items()))
            if row and key not in s.seen:
                s.seen.add(key)
                s.base.append((n, row))
        else:
            s.push(n)

    names = get_menu(
        prev, mode, [HERE / ("typed_new_two.json" if tw else "typed_new_one.json")]
    )
    for n in sorted(names, key=repr):
        reg(n)
    top = json.load(open(HERE / "improved_support.json"))["outer"]
    leaves = set(
        [parity(k) for k in (1, 2, 3, 4, 5, 6, 8)]
        + [star(k) for k in (1, 2, 3, 4, 5, 6, 8)]
    )
    for raw in top:
        n = freeze(raw)
        if n[0] == "match":
            f = compress(n[1])
            if widths(f) <= 8:
                leaves.add(f)
    seen = set()

    def state(f):
        f = decode_f(f)
        key = code_key(
            space(tuple(t << 1 for t in f[0]) + ((f[1] << 1 | 1),)), s.m.special
        )
        if key in seen:
            return
        seen.add(key)
        reg(("match", f, f))
        reg(("proxymatch", f))
        if tw:
            reg(("qmatch", f))
            # Mirror each input type and make an independent replica.
            n = widths(f)
            offset = n + (n % 2)

            def flip(v):
                return sum(1 << ((j ^ 1) + offset) for j in indices(v))

            g = space(tuple(flip(r) for r in f[0])), flip(f[1])
            for kind in ks:
                reg(("qpair", f, g, kind))
            reg(("qcouple", f, g, "1/2", "1"))
            reg(("qcouple", f, g, "1/2", "0"))
        else:
            reg(("tr_match", f, f))
        w, v = f
        for kind in ks:
            axis = 2 if kind == "Y" else 1
            for g in (((), axis), ((3,), 1)):
                reg(("proxycap", kind, f, g))
            reg(("qbound", kind, "klpos", f) if tw else ("tr_klpos", f))
        for sh in (0, *w[:3]):
            for i in list(indices(v ^ sh))[:4]:
                reg(
                    ("qbound", "XY"[i % 2], "klflag", f, w, i, sh)
                    if tw
                    else ("tr_klflag", f, w, i, sh)
                )
        parts_ = parts(w) + [1 << i for i in indices(v & ~supp(w))]
        for j in range(1, len(parts_)):
            mask = sum(parts_[:j])
            if not v & mask or not v & ~mask:
                continue
            g = (tuple(t for t in w if t & mask), v & mask)
            h = (tuple(t for t in w if t & ~mask), v & ~mask)
            for x, y in ((g, h), (h, g)):
                for tag in ("conv", "revconv"):
                    for k in ks:
                        reg(("qbound", k, tag, x, y) if tw else ("tr_" + tag, x, y))
            if tw:
                for k in ks:
                    reg(("qpair", g, h, k))
            else:
                reg(("tr_mix", g, h, "1/2"))

    def diagram(seq, colors):
        by = [0, 0]
        xs = []
        low = []
        for f, kind in zip(seq, colors):
            off = by[kind]
            by[kind] += widths(f)

            def vv(z):
                return sum(
                    1 << ((2 * (off + j) + kind) if tw else off + j) for j in indices(z)
                )

            low.extend(vv(r) for r in f[0])
            xs.append(vv(f[1]))

        def vec(z):
            return sum(xs[j] for j in indices(z))

        def lv(w):
            return space(tuple(low) + tuple(vec(r) for r in w))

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
            ((3, 5, 9), 1),
            ((3, 5), 9),
            ((3, 9), 5),
            ((15, 3), 5),
            ((7,), 9),
            ((14,), 3),
            ((15,), 1),
            ((3,), 13),
            ((7,), 1),
            ((3, 5), 1),
            ((), 15),
            ((), 3),
            ((), 7),
        ]:
            w0 = space(w0)
            W = lv(w0)
            V = vec(v)
            f = flag(W, V)
            state(f)
            for z, b in hyperplanes(w0):
                Z = lv(z)
                for tag in ("cyc", "proxycyc"):
                    reg((tag, W, V, Z))
                for t in (0, vec(b)):
                    for tag in ("cond", "revcond"):
                        for k in ks:
                            reg(
                                ("qbound", k, tag, W, V, Z, t)
                                if tw
                                else ("tr_" + tag, W, V, Z, t)
                            )
                reg(("sub", join(Z, V), join(Z, V ^ vec(b))))

    count = 0
    for f in sorted(leaves, key=lambda z: (widths(z), z))[: a.leaves]:
        for g in [parity(1), parity(2), star(2), parity(3), star(3)][: a.partners]:
            for seq in set(
                [
                    (f, g, f, g),
                    (f, f, g, g),
                    (f, g, g, f),
                    (f, g, g, g),
                    (f, f, f, g),
                    (f, parity(1), g, star(2)),
                ]
            ):
                for colors in (
                    [(0, 1, 0, 1), (0, 0, 1, 1), (0, 1, 1, 0), (0, 0, 0, 1)]
                    if tw
                    else [(0,) * 4]
                ):
                    diagram(seq, colors)
                    count += 1
    print("diagrams", count, "geoms", len(s.base), len(s.invs), len(s.brs), flush=True)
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
    a.add_argument("--mode", required=True)
    a.add_argument("--leaves", type=int, default=10)
    a.add_argument("--partners", type=int, default=3)
    a.add_argument("--sources", type=int, default=10)
    a.add_argument("--one", default="5.224")
    a.add_argument("--two", default="5.609")
    a.add_argument("--general", default="4.682")
    main(a.parse_args())
