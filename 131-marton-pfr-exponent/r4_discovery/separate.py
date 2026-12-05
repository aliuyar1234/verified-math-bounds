"""Complete the rank and corank diamonds around a newly active support."""

from bootstrap import *
from search import price_cols, mixrows, product, widths
from polar import subs


def compress_space(w):
    used = tuple(indices(supp(w)))
    return space(tuple(remap(x, used) for x in w))


def main(a):
    prev = json.load(open(ROOT / "r3_weights.json"))
    prof = json.load(open(a.profile))
    ab = [tuple(map(F, z)) for z in prof["curve"]]
    c = F(prof["c"])
    s = old.Search.empty(a.mode)
    mode = s.mode
    gen = F("4.95") if mode == "kl" else c + 1
    src = json.load(open(a.support))
    ns = list(map(freeze, src[mode]))
    if mode == "kl":
        s.m.kl_cap = c

    def reg(n):
        if mode == "kl" and n[0].startswith("klself_"):
            n = (n[0][7:], *n[1:])
        if mode == "kl" and n[0] == "direct":
            n = ("klupper", *n[1:])
        register(s, n)

    # Price along the full sparse certificate to prioritize its actual multipliers.
    for n in ns:
        reg(n)
    p = StaticSolver(s, float(c), np.asarray(ab, float), float(gen))
    _, _, sol = p.solve(s.m.primary())
    weights = Counter()
    for i, z in enumerate(sol.row_dual[: -p.extra]):
        if z >= -1e-10:
            continue
        n = p.rows[p.active[i]][0]
        weights[n[:-1] if n[0] in BRANCH else n] -= z
    top = {}
    score = Counter()
    fls = {}
    fscores = Counter()
    H, R = s.m.H, s.m.R
    wgt = 0

    def observe(w):
        z = compress_space(space(w))
        if z:
            key = code_key(z, s.m.colors)
            top.setdefault(key, z)
            score[key] += wgt
        return H(w)

    def observeR(f):
        f = compress(f)
        w, v = f
        key = code_key(space(tuple(t << 1 for t in w) + ((v << 1 | 1),)), s.m.special)
        fls.setdefault(key, f)
        fscores[key] += wgt
        return R(f)

    # Clear the expensive expression caches once so all active marginals are seen.
    s.m.h.cache_clear()
    s.m.R = observeR
    s.m.H = observe
    for n, wgt in weights.items():
        s.m.row(n + (0,) if n[0] in BRANCH else n, c, ab, gen)
    s.m.H = H
    s.m.R = R
    fset = [fls[k] for k, v in fscores.most_common(a.flags)]
    fset = list(dict.fromkeys([((), 1), *fset]))
    print("observed", len(top), len(fls), "flags used", len(fset), flush=True)
    for m in ["polar_kl", "polar_outer", "outer", "kl"]:
        dd = json.load(open(HERE / (m + ".json")))
        for n in map(freeze, dd.get(mode, [])):
            reg(n)
    if a.mixes:
        mixrows(s, fset, c, ab, gen, c)
        # In a universal diagonal KL comparison all ordinary matches below use
        # the previous KL coefficient, so only one copy of each row is needed.
        for i, f in enumerate(fset):
            for g in fset[:i]:
                b, z = product(f, g)
                s.inverse(("general", b, z))

    def diamond(k, v, b):
        for v1, b1 in ((v, b), (b, v), (v ^ b, b)):
            W = join(k, b1)
            f = flag(W, v1)
            s.branch(("cyc", W, v1, k))
            for sh in (0, b1):
                for typ in ("cond", "revcond"):
                    s.push((typ, W, v1, k, sh))
            if mode == "kl":
                s.push(("klpos", f))
                for sh in (0, *f[0][:2]):
                    for j in list(indices(f[1] ^ sh))[:2]:
                        s.push(("klflag", f, f[0], j, sh))
            else:
                s.push(("direct", f, f[1]))

    for at, (key, _) in enumerate(score.most_common(a.limit)):
        w = top[key]
        if len(w) <= 6:
            s.shannon(w, False)
        n = supp(w).bit_length()
        if n > 36:
            continue
        if n <= 15:
            price_cols(s, w, False)
        # Every codimension-two upper interval of this bottom is parameterized
        # by a two-plane of the ambient quotient. For top intervals use duality.
        for side in ("up", "down"):
            mat = w if side == "down" else orth(w, n)
            if not 2 <= len(mat) <= 5:
                continue
            for k0, b in hyperplanes(mat):
                for h, v in hyperplanes(k0):
                    if side == "down":
                        k, u, z = h, b, v
                    else:
                        k = w
                        u = next(t for t in orth(k0, n) if reduce(t, k))
                        z = next(t for t in orth(h, n) if reduce(t, join(k, u)))
                    if len(mat) <= a.cycrank:
                        diamond(k, u, z)
                    for x, y in ((u, z), (u, u ^ z), (z, u ^ z)):
                        s.push(("sub", join(k, x), join(k, y)))
        if at % 30 == 0:
            print("at", at, len(s.base), len(s.brs), flush=True)
    if a.nested:
        fs = [f for f in fset if widths(f) <= 10]
        for f in fs:
            for g in [((), 1), ((), 3), ((3,), 1), ((3,), 5), ((6, 10), 3)]:
                for seq in (
                    (f, g, f, g),
                    (f, g, g, f),
                    (f, f, g, g),
                    (((), 1), g, f, f),
                ):
                    subs(s, seq)
    print("menu", len(s.base), len(s.invs), len(s.brs), flush=True)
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
    a.add_argument("--flags", type=int, default=32)
    a.add_argument("--limit", type=int, default=70)
    a.add_argument("--cycrank", type=int, default=3)
    a.add_argument("--sources", type=int, default=12)
    a.add_argument("--mixes", action="store_true")
    a.add_argument("--nested", action="store_true")
    main(a.parse_args())
