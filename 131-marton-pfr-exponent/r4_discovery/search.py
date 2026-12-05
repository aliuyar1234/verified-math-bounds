"""Discover sparse, reproducible supports on R3's certified directions."""

import argparse
import json
import sys
from pathlib import Path
from itertools import combinations
from functools import partial
from collections import Counter

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path[:0] = [str(ROOT), str(ROOT / "r3_discovery")]
from r3_search import *
from r3_finish import exact, round_up
from r3_modes import ensemble_rows
from r3_columns import price_cols
from r3_cert import orth
from r2_search import freeze
from r4_cert import Diagram

old.Diagram = Diagram


def flags_for(m, data, mode):
    flags = {}
    for entry in data["identities"]:
        if entry["id"] not in ({"outer"} if mode == "outer" else {"klstep32", "outer"}):
            continue
        for raw, wt in entry["weights"]:
            n = freeze(raw)
            if n[0] not in ("match", "klself_match", "mix", "klself_mix"):
                continue
            for f in n[1:3]:
                f = compress(f)
                w, v = f
                enc = space(tuple(t << 1 for t in w) + ((v << 1) | 1,))
                flags[code_key(enc, m.special)] = f
    return list(dict.fromkeys([((), 1), *flags.values()]))


def collect(data, mode, extras):
    names = set()
    for e in data["identities"]:
        if e["mode"] not in {mode, "outer"}:
            continue
        for raw, wt in e["weights"]:
            n = freeze(raw)
            names.add(n[:-1] if n[0] in BRANCH else n)
    for path in [*sorted((ROOT / "r3_discovery").glob("*menu.json")), *extras]:
        d = json.loads(Path(path).read_text())
        for key in {mode, "outer"}:
            names.update(map(freeze, d.get(key, ())))
    if mode == "kl":
        names = {
            ("klupper", *n[1:]) if n[0] == "direct" else n
            for n in names
            if n[0] != "klplus"
        }
        names.update(
            ("klself_" + n[0], *n[1:])
            for n in list(names)
            if n[0] in ("match", "mix", "ensemble")
        )
        names.update(
            ("revcond" if n[0] == "cond" else "cond", *n[1:])
            for n in list(names)
            if n[0] in ("cond", "revcond")
        )
    return names


def make(s, names, c, curve, general):
    for n in sorted(names, key=repr):
        if n[0].startswith("klself_"):
            s.base.append((n, s.m.row(n, c, curve, general)))
        else:
            register(s, n)


def cuts(s, flags):
    for f in flags:
        w, v = f
        for g in flags:
            z, u = g
            for k in {
                0,
                max(0, (supp(w) | v).bit_length() - (supp(z) | u).bit_length()),
            }:
                h = shifted(g, k)
                if reduce(v, space(w + h[0] + (v ^ h[1],))):
                    s.push(("bridge", f, h))
        for t in vectors(w) if len(w) <= 6 else (0, *w):
            if s.mode == "kl":
                s.push(("klupper", f, v ^ t))
                for i in indices(v ^ t):
                    s.push(("klflag", f, w, i, t))
            else:
                s.push(("direct", f, v ^ t))
    for (key, unc), w in list(s.tops.items()):
        if unc:
            continue
        size = supp(w).bit_count()
        if 2 <= len(w) <= 6:
            s.shannon(w, False)
        if size <= 12:
            ii = tuple(indices(supp(w)))
            price_cols(s, space(tuple(remap(r, ii) for r in w)), False)


def product(f, g):
    g = shifted(g, (supp(f[0]) | f[1]).bit_length())
    return f, g


def mixrows(s, flags, c, curve, gen, cap):
    for i, f in enumerate(flags):
        for g in flags[:i]:
            a, b = product(f, g)
            s.inverse(("mix", a, b, "1/2"))
            if s.mode == "kl":
                n = ("klself_mix", a, b, "1/2")
                s.base.append((n, s.m.row(n, c, curve, gen)))
            # The cross-distance introduces a new entropy variable in general.
            # Bound it by either marginal sum using subadditivity/conditioning.
            W = space(a[0] + b[0])
            v, u = a[1], b[1]
            for z, t in ((a, b), (b, a)):
                s.push(("sub", join(W, z[1]), join(W, t[1])))
                for r in ("conv", "revconv"):
                    s.push((r, z, t))
            W1 = join(W, v ^ u)
            for x in (a, b):
                for tag in ("cond", "revcond"):
                    s.push((tag, W1, x[1], x[0], 0))
            for W1, v1 in ((join(W, v ^ u), u), (join(W, v), u), (join(W, u), v)):
                s.branch(("cyc", W1, v1, W))


def widths(f):
    return (supp(f[0]) | f[1]).bit_length()


def kernels(s, sizes, f=((), 1)):
    """Lift low dimensional binary codes and their dual quotient diamonds."""
    k = len(sizes)
    groups = []
    off = 0
    fibers = []
    for n in sizes:
        if n:
            group = []
            for j in range(n):
                b = shifted(f, off)
                off += widths(f)
                group.append(b)
                fibers.append(b)
            groups.append(group)
        else:
            groups.append([])
    low = space(tuple(r for w, v in fibers for r in w))

    def emit(base, forms):
        ts = space(tuple(forms))
        if len(ts) < 2:
            return
        for w0, v in hyperplanes(ts):
            w = space(base + w0)
            fg = flag(w, v)
            s.inverse(("match", fg, fg))
            for z0, b in hyperplanes(w0):
                z = space(base + z0)
                s.branch(("cyc", w, v, z))
                for h in (0, b):
                    for tag in ("cond", "revcond"):
                        s.push((tag, w, v, z, h))
                s.push(("sub", join(z, v), join(z, v ^ b)))
            for mask in parts(fg[0]) + [1 << i for i in indices(fg[1] & ~supp(fg[0]))]:
                if not fg[1] & mask or not fg[1] & ~mask:
                    continue
                g = tuple(r for r in fg[0] if r & mask), fg[1] & mask
                h = tuple(r for r in fg[0] if r & ~mask), fg[1] & ~mask
                for a, b in ((g, h), (h, g)):
                    s.push(("conv", a, b))
                    s.push(("revconv", a, b))

    dim = k.bit_length()
    if k == 7:
        labels = list(range(1, 8))
    else:
        raise ValueError(k)
    output = [sum(v for w, v in block) for block in groups]
    forms = space(
        tuple(
            sum(output[j] for j, t in enumerate(labels) if t >> i & 1)
            for i in range(dim)
        )
    )
    emit(low, forms)
    # The dual of the weighted code is obtained by adding intra-block even
    # subspaces and lifting the dual of the unweighted code on block pivots.
    nonempty = [j for j in range(k) if sizes[j]]
    simple = space(
        tuple(
            sum(1 << p for p, j in enumerate(nonempty) if labels[j] >> i & 1)
            for i in range(dim)
        )
    )
    dual = orth(simple, len(nonempty))
    if 2 <= len(dual) <= 4:
        pivot = [groups[j][0][1] for j in nonempty]
        base = space(
            low + tuple(z[1] ^ groups[j][0][1] for j in nonempty for z in groups[j][1:])
        )
        emit(base, [sum(pivot[h] for h in indices(r)) for r in dual])


def price(p, s, flags, c, ab, gen):
    _, _, sol = p.solve(s.m.primary())
    y = sol.col_value

    def val(r):
        if not r.keys() <= p.idx.keys():
            return None
        return sum(float(v) * y[p.idx[k]] for k, v in r.items())

    tags = ["mix"] + (["klself_mix"] if s.mode == "kl" else [])
    new = []
    for i, f in enumerate(flags):
        for g in flags[:i]:
            a, b = product(f, g)
            for tag in tags:
                rs = [
                    s.m.row((tag, a, b, str(t)), c, ab, gen)
                    for t in (F(1, 4), F(1, 2), F(3, 4))
                ]
                q = list(map(val, rs))
                if None in q:
                    continue
                A = 8 * (q[0] - 2 * q[1] + q[2])
                B = 2 * (q[2] - q[0]) - A
                if A <= 0 or not 0 < -B < 2 * A:
                    continue
                ex = [rational_dot(r, p.idx, y) for r in rs]
                A = 8 * (ex[0] - 2 * ex[1] + ex[2])
                B = 2 * (ex[2] - ex[0]) - A
                t = priced_vertex(A, B)
                if t is None:
                    continue
                n = (tag, a, b, str(t))
                if val(s.m.row(n, c, ab, gen)) < -1e-8:
                    new.append(n)
    for tag in tags:
        new.extend(
            ensemble_rows(
                s, flags, c, ab, gen, "ensemble" if tag == "mix" else "klself_ensemble"
            )
        )
    return new


def run(a):
    data = json.loads((ROOT / "r3_weights.json").read_text())
    c = F(data["c"])
    ab = [tuple(map(F, t)) for t in data["curve"]]
    s = old.Search.empty(a.mode)
    cap = c
    gen = c + 1
    if a.mode == "kl":
        e = next(e for e in data["identities"] if e["id"] == "klstep32")
        c = F(e["diagonal"])
        gen = F(e["general"])
        cap = round_up(F(e["bound"]), 10**8)
        s.m.kl_cap = cap
        sc = max(F(1), cap / F(data["kl_trial"]))
        ab.extend(tuple(sc * F(z) for z in pair) for pair in data["kl_curve"])
    names = collect(data, a.mode, a.extra)
    make(s, names, c, ab, gen)
    flags = flags_for(s.m, data, a.mode)
    print("active flags", len(flags), "baseline", len(names), flush=True)
    if a.mix:
        mixrows(s, flags, c, ab, gen, cap)
    if a.kernels:
        sizes = [
            (1, 1, 1, 1, 1, 1, 1),
            (1, 1, 1, 1, 1, 1, 0),
            (1, 1, 1, 1, 1, 0, 0),
            (1, 1, 1, 1, 0, 0, 0),
        ]
        for t in [1, 2, 3, 4, 6, 8, 12]:
            sizes.extend(
                [
                    (t, 1, 1, 1, 1, 1, 1),
                    (t, t, 1, 1, 1, 1, 1),
                    (t, t, t, 1, 1, 1, 1),
                    (t, 1, 1, 1, 1, 0, 0),
                    (t, t, 1, 1, 1, 0, 0),
                ]
            )
        sizes.extend([(v,) * 7 for v in [2, 3, 4, 5]])
        for f in [((), 1), ((), 3), ((3,), 1), ((3,), 5), ((10, 6), 3)]:
            for t in dict.fromkeys(sizes):
                if widths(f) * sum(t) <= 36:
                    kernels(s, t, f)
    if a.cuts:
        cuts(s, flags)
    if getattr(a, "uniform", False):
        assert a.mode == "kl"
        for f in flags:
            s.push(("klplus", f))
    print("families", len(s.base), len(s.invs), len(s.brs), flush=True)
    # Explore at floating coefficients, then rebuild only the numerical support
    # at rational coefficients before exact linear algebra.
    for j in range(5):
        p = StaticSolver(s, float(c), np.asarray(ab, float), float(gen))
        v, _, sol = p.solve(s.m.primary())
        chosen = [
            p.rows[p.active[i]][0]
            for i, x in enumerate(sol.row_dual[: -p.extra])
            if x < -1e-10
        ]
        print(
            "optimum",
            j,
            v,
            "rows",
            len(p.rows),
            "variables",
            len(p.idx),
            "support",
            len(chosen),
            flush=True,
        )
        geom = set(n[:-1] if n[0] in BRANCH else n for n in chosen)
        (HERE / a.output).write_text(
            json.dumps({a.mode: sorted(geom, key=repr)}, separators=(",", ":"))
        )
        if not a.mix or j == 4:
            break
        new = price(p, s, flags, c, ab, gen)
        new = [n for n in new if n not in names]
        if not new:
            break
        print("priced", len(new), flush=True)
        names.update(new)
        make(s, new, c, ab, gen)


if __name__ == "__main__":
    a = argparse.ArgumentParser()
    a.add_argument("--mode", choices=["outer", "kl"], default="outer")
    for key in ["cuts", "mix", "kernels", "uniform"]:
        a.add_argument("--" + key, action="store_true")
    a.add_argument("--extra", nargs="*", default=[])
    a.add_argument("--output", required=True)
    run(a.parse_args())
