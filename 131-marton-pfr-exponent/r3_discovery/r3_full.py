"""Small complete quotient kernels and KL fresh-coordinate comparisons."""

from r3_search import *
from r2_search import freeze
from r3_columns import observe, price_cols
import os


def run(a):
    d = json.loads(Path(a.seed).read_text())
    c = F(d["c"])
    curve = [tuple(map(F, a)) for a in d["curve"]]
    s = old.Search.empty(a.mode)
    mode = a.mode if a.mode != "kl" else "outer"
    menu = list(map(freeze, json.loads(Path("r3_deep_support.json").read_text())[mode]))
    if a.mode == "kl":
        menu = [n for n in menu if n[0] != "direct"] + [
            n
            for n in old.stored_names(str(ROOT / "r2_weights.json"), "kl")
            if not n[0].startswith("klself_")
        ]
    for n in menu:
        register(s, n)
    n = a.size
    fs = {}
    zs = {}
    ks = []
    for w in old.spaces(n, ("X",) * n):
        for v in range(1, 1 << n):
            if reduce(v, w) != v:
                continue
            f = flag(w, v)
            enc = space(tuple(x << 1 for x in f[0]) + ((f[1] << 1 | 1),))
            fs.setdefault(code_key(enc, s.m.special), f)
    print("flags", len(fs), flush=True)
    for w, v in fs.values():
        f = (w, v)
        s.inverse(("match", f, f))
        if a.mode == "kl":
            s.push(("klpos", f))
        zlist = [k for k, b in hyperplanes(w)]
        for k in zlist:
            s.branch(("cyc", w, v, k))
            for lift in vectors(w):
                # Using every representative permits direct conditioning to a
                # convolution, even when removing more than one observation.
                for tag in ("cond", "revcond"):
                    s.push((tag, w, v, k, lift))
            s.push(("sub", join(k, v), join(k, v ^ next(r for r in w if reduce(r, k)))))
        for lift in vectors(w):
            if a.mode == "kl":
                for i in indices(v ^ lift):
                    s.push(("klflag", f, w, i, lift))
            else:
                s.push(("direct", f, v ^ lift))
        pieces = parts(w) + [1 << i for i in indices(v & ~supp(w))]
        for bit in pieces:
            if not (v & bit and v & ~bit):
                continue
            g = (tuple(t for t in w if t & bit), v & bit)
            h = (tuple(t for t in w if t & ~bit), v & ~bit)
            for tag in ("conv", "revconv"):
                s.push((tag, g, h))
                s.push((tag, h, g))
            for p in ("1/5", "1/2", "4/5"):
                s.inverse(("mix", g, h, p))
    if a.mode == "kl":
        for w, v in fs.values():
            if len(w) > 3:
                continue
            # Every one-step refinement and every choice of the fresh pivot.
            for e in range(1, 1 << n):
                if reduce(e, w) != e:
                    continue
                z = join(w, e)
                if not reduce(v, z):
                    continue
                for shift in vectors(z):
                    for j in indices(v ^ shift):
                        s.push(("klflag", (w, v), z, j, shift))
    print(len(s.base), len(s.invs), len(s.brs), flush=True)
    sub = [
        curve[i]
        for i in sorted(set(np.linspace(0, len(curve) - 1, 16).round().astype(int)))
    ]
    ns = set()
    for cap in (float(c) + 0.06, float(c), float(c) - 0.055):
        p = StaticSolver(s, cap, np.asarray(sub, float))
        print("lp", len(p.rows), len(p.idx), flush=True)
        for t in [None] if a.mode != "inner" else [0.3, 0.7, 0.95, 0.1]:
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


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", default="r3_deep.json")
    ap.add_argument("--size", type=int, default=6)
    ap.add_argument("--mode", default="outer")
    ap.add_argument("--output", required=True)
    run(ap.parse_args())
