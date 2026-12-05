"""Price entropy inequalities obtained by deleting or shortening columns of a code."""

from r3_search import *
from r2_search import freeze
from collections import Counter
import os


def observe(s, menu):
    samples = {}
    counts = Counter()
    H = s.m.H

    def track(w):
        w = space(w)
        for t in parts(w):
            z = space(tuple(v for v in w if v & t))
            ii = tuple(indices(t))
            if len(ii) < 3 or len(ii) > 64:
                continue
            k = code_key(z, s.m.colors)
            if k not in samples:
                samples[k] = space(tuple(remap(v, ii) for v in z))
            counts[k] += 1
        return H(w)

    s.m.H = track
    for n in menu:
        register(s, n)
    s.m.H = H
    return [samples[k] for k, n in counts.most_common()]


def price_cols(s, w, extend):
    full = supp(w)
    n = full.bit_length()
    if n < 3:
        return
    cache = {}

    def restrict(mask, shorten):
        k = mask, shorten
        if k not in cache:
            cache[k] = (
                intersection(w, tuple(1 << j for j in reversed(tuple(indices(mask)))))
                if shorten
                else space(tuple(v & mask for v in w))
            )
        return cache[k]

    # Enumerate small witness circuits and blocks of parallel columns, also in the dual.
    from r3_cert import orth

    for typ, shorten, code, cycles in [
        ("delete", False, w, orth(w, n)),
        ("contract", True, orth(w, n), w),
    ]:
        rels = (
            vectors(cycles)
            if len(cycles) <= 7
            else [*cycles, *[a ^ b for a, b in combinations(cycles, 2)]]
        )
        rels = sorted((r for r in rels if r), key=lambda r: (r.bit_count(), r))
        cols = [sum(1 << i for i, v in enumerate(code) if v >> j & 1) for j in range(n)]
        groups = [sum(1 << k for k, y in enumerate(cols) if y == x) for x in cols]
        for j in range(n):
            bit = 1 << j
            large = full ^ bit
            if len(w) - len(restrict(large, shorten)) != int(shorten):
                continue
            short = [r ^ bit for r in rels if r & bit][:5]
            masks = set(short)
            masks.add(groups[j] ^ bit)
            for k in range(n):
                if k != j:
                    masks.add(large ^ (1 << k))
            for r in short:
                masks.add(sum(set(groups[k] for k in indices(r))) & large)
            for mask in masks:
                if mask & bit or mask == large:
                    continue
                if len(restrict(mask | bit, shorten)) - len(
                    restrict(mask, shorten)
                ) != int(shorten):
                    continue
                s.push(("column_gain", w, typ, mask, j))
        for mask in set(rels[:8] + groups):
            s.push(("minor", w, mask))
            s.push(("minor", w, full ^ mask))
    if extend:
        return {
            z
            for (mask, short), z in cache.items()
            if mask.bit_count() == n - 1 and len(z) > 0
        }


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", default="outer")
    ap.add_argument("--seed", default="r3_static.json")
    ap.add_argument("--limit", type=int, default=300)
    ap.add_argument("--sources", type=int, default=16)
    ap.add_argument("--output", required=True)
    a = ap.parse_args()
    d = json.loads(Path(a.seed).read_text())
    c = F(d["c"])
    curve = [tuple(map(F, a)) for a in d["curve"]]
    s = old.Search.empty(a.mode)
    mode = a.mode if a.mode != "kl" else "outer"
    menu = list(map(freeze, json.loads(Path("r3_deep_menu.json").read_text())[mode]))
    if a.mode == "kl":
        menu = [n for n in menu if n[0] != "direct"] + [
            n
            for n in old.stored_names(str(ROOT / "r2_weights.json"), "kl")
            if not n[0].startswith("klself_")
        ]
    spaces_ = observe(s, menu)
    print("codes", len(spaces_), flush=True)
    for w in spaces_[: a.limit]:
        price_cols(s, w, False)
    print("base", len(s.base), flush=True)
    curve = [
        curve[i]
        for i in sorted(
            set(np.linspace(0, len(curve) - 1, a.sources).round().astype(int))
        )
    ]
    ns = set()
    for cap in (float(c) + 0.04, float(c) - 0.02):
        p = StaticSolver(s, cap, np.asarray(curve, float))
        print("lp", len(p.rows), len(p.idx), flush=True)
        for t in [None] if a.mode != "inner" else [0.3, 0.7, 0.95, 0.999, 0.1]:
            v, _, sol = p.solve(s.m.primary()) if t is None else p.solve(t, 1 - t)
            for i, z in enumerate(sol.row_dual[: -p.extra]):
                if z >= -1e-8:
                    continue
                n = p.rows[p.active[i]][0]
                ns.add(n[:-1] if n[0] in BRANCH else n)
            Path(a.output).write_text(
                json.dumps({a.mode: sorted(ns, key=repr)}, separators=(",", ":"))
            )
            print(
                cap,
                t,
                v,
                len(ns),
                Counter(n[0] for n in ns if n[0] in ("minor", "column_gain")),
                flush=True,
            )
