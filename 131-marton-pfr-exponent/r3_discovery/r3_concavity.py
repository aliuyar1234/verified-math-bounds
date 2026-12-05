"""Complete the entropy-increment constraints along the axes of a copy diagram."""

from r3_search import *
from r2_search import freeze
from r3_lift import chosen
from r3_cert import orth
from itertools import combinations_with_replacement
from functools import lru_cache


def profiles(s, fs, top):
    for base in fs:
        w, v = base
        size = (supp(w) | v).bit_length()
        for n in range(2, min(top, 60 // size) + 1):
            copies = [shifted(base, size * j) for j in range(n)]
            labels = space(tuple(a for z, u in copies for a in z))
            outs = [u for z, u in copies]
            if n > 2:
                # A cut by two independent noises proves diminishing parallel gains.
                full = sum(outs)
                w = join(labels, full, outs[-1], outs[-2])
                s.push(
                    ("sub", join(labels, full, outs[-1]), join(labels, full, outs[-2]))
                )
                # Standard Shannon diamonds on two subsets of the star observations.
                differences = [outs[0] ^ o for o in outs[1:]]
                s.push(
                    (
                        "sub",
                        space(labels + tuple(differences[:-1])),
                        space(labels + tuple(differences[:-2] + differences[-1:])),
                    )
                )
            for j in (1, n // 2):
                left = (
                    space(tuple(t for z, u in copies[:j] for t in z)),
                    sum(outs[:j]),
                )
                right = (
                    space(tuple(t for z, u in copies[j:] for t in z)),
                    sum(outs[j:]),
                )
                for f, g in ((left, right), (right, left)):
                    for tag in ("conv", "revconv"):
                        s.push((tag, f, g))
                allc = space(labels + tuple(outs[0] ^ o for o in outs[1:]))
                less = space(labels + tuple(outs[0] ^ o for o in outs[1:j]))
                for tag in ("cond", "revcond"):
                    s.push((tag, allc, outs[0], less, 0))
            # Correct concavity of H(sum of n conditional copies) as column gain.
            if n >= 3:
                K = space(tuple(a for z, u in copies[:-2] for a in z))
                # joint entropy of (sum of first n-2 + last two, last one)
                core = sum(outs[:-2])
                a, b = outs[-2:]
                t = core ^ a ^ b
                s.push(("sub", join(labels, t, a), join(labels, t, b)))
            if n <= 12 or n % 4 == 0:
                summ = (labels, sum(outs))
                sr = (space(labels + tuple(outs[0] ^ o for o in outs[1:])), outs[0])
                for f in (summ, sr):
                    s.inverse(("match", f, f))


def grids(s, maximum, depth):
    # All rank-two column configurations. Their duals cover all corank-two cases.
    for a, b, c in combinations_with_replacement(range(maximum + 1), 3):
        if a + b + c > maximum or b == 0 or (a > depth and b > depth):
            continue
        n = a + b + c
        groups = [(1 << a) - 1, ((1 << b) - 1) << a, ((1 << c) - 1) << (a + b)]
        w = space((groups[0] | groups[2], groups[1] | groups[2]))
        full = (1 << n) - 1
        for direction, z in [("delete", w), ("contract", orth(w, n))]:
            fmask = supp(z)
            if fmask != full:
                continue
            for i, bi in enumerate(groups):
                if not bi:
                    continue
                j = next(indices(bi))
                bit = 1 << j
                for bk in groups:
                    ys = list(indices(bk & ~bit))
                    if not ys:
                        continue
                    k = ys[0]
                    mask = full ^ bit ^ (1 << k)
                    # Original and dual column ranks agree before and after j.
                    if len(space(tuple(v & mask for v in w))) != 2:
                        continue
                    s.push(("column_gain", z, direction, mask, j))
                s.push(("minor", z, bit))
                s.push(("minor", z, full ^ bit))
            if direction == "delete" and a:
                for W, v in hyperplanes(z):
                    s.branch(("cyc", W, v, ()))
                    f = flag(W, v)
                    for tag in ("cond", "revcond"):
                        for shift in (0, W[0]):
                            s.push((tag, W, v, (), shift))
                    for block in (groups[0], groups[1], groups[2]):
                        if not block:
                            continue
                        if (
                            not any(r & block and r & ~block for r in f[0])
                            and f[1] & block
                            and f[1] & ~block
                        ):
                            g = (tuple(r for r in f[0] if r & block), f[1] & block)
                            h = (tuple(r for r in f[0] if r & ~block), f[1] & ~block)
                            for tag in ("conv", "revconv"):
                                s.push((tag, g, h))
                                s.push((tag, h, g))
            elif direction == "contract" and a:
                # Quotient by independent within-block differences. Conditioning on
                # total parity of the three aliases gives the dual scalar triangle.
                blocks = []
                for g in groups:
                    ids = list(indices(g))
                    blocks.append(
                        space(tuple((1 << ids[0]) ^ (1 << j) for j in ids[1:]))
                    )
                k0 = space(tuple(row for block in blocks for row in block))
                vv = [1 << next(indices(g)) for g in groups]
                if not k0 or (s.mode == "outer" and a + b + c <= 22):
                    t = join(k0, *vv)
                    for i in range(3):
                        W = join(k0, vv[i] ^ vv[(i + 1) % 3])
                        s.branch(("cyc", W, vv[i] ^ vv[(i + 2) % 3], k0))


def run(a):
    s = old.Search.empty(a.mode)
    mode = a.mode if a.mode != "kl" else "outer"
    menu = list(
        map(freeze, json.loads(Path("r3_final_support.json").read_text())[mode])
    )
    if a.mode == "kl":
        menu = [n for n in menu if n[0] != "direct"] + [
            n
            for n in old.stored_names(str(ROOT / "r2_weights.json"), "kl")
            if not n[0].startswith("klself_")
        ]
    for n in menu:
        register(s, n)
    if a.grid:
        grids(s, a.top, a.depth)
    fs = chosen(s, mode, a.limit)
    profiles(s, list(dict.fromkeys([((), 1), *fs])), a.top)
    d = json.load(open(a.seed))
    curve = [tuple(map(F, a)) for a in d["curve"]]
    c = F(d["c"])
    curve = [
        curve[i]
        for i in sorted(set(np.linspace(0, len(curve) - 1, 16).round().astype(int)))
    ]
    print("geoms", len(s.base), len(s.invs), len(s.brs), flush=True)
    ns = set()
    for cap in (float(c) + 0.04, float(c), float(c) - 0.07):
        p = StaticSolver(s, cap, np.asarray(curve, float))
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
    ap.add_argument("--mode", default="outer")
    ap.add_argument("--seed", default="r3_final_profile.json")
    ap.add_argument("--limit", type=int, default=10)
    ap.add_argument("--grid", action="store_true")
    ap.add_argument("--top", type=int, default=36)
    ap.add_argument("--depth", type=int, default=3)
    ap.add_argument("--output", required=True)
    run(ap.parse_args())
