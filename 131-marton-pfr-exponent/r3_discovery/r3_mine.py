"""Find useful large-diagram row supports before solving the full profile."""

import argparse
from time import monotonic
from r3_search import *
from r2_search import freeze
from contextlib import contextmanager
import os


def run(args):
    source = json.loads(Path(args.seed).read_text())
    c = F(source["c"])
    curve = [tuple(map(F, a)) for a in source["curve"]]
    idx = sorted(set(np.linspace(0, len(curve) - 1, args.sources).round().astype(int)))
    curve = [curve[j] for j in idx]
    s = old.Search.empty(args.mode)
    grow(s, args.mode, args.size)
    if args.geoms == "rect":
        s.rectangles(36 if args.mode == "outer" else 32)
    if args.geoms == "polar":
        s.polar(36 if args.mode == "outer" else 32)
    if args.geoms == "unequal":
        s.unequal(36 if args.mode == "outer" else 32)
    if args.geoms == "minors":
        s.flag_minors(str(ROOT / "r2_weights.json"))
    if args.geoms == "large":
        s.rectangles(36 if args.mode == "outer" else 32)
        s.polar(32)
    os.environ["R2_PEEL"] = "1"
    p = old.Program(s, float(c), np.asarray(curve, float))
    results = set()
    dest = Path(args.output)
    print("model", s.mode, len(p.idx), len(p.rows), flush=True)
    for t in map(float, args.directions.split(",")):
        start = monotonic()
        if args.mode == "outer":
            value, slope, sol = p.solve(s.m.primary())
        else:
            value, slope, sol = p.solve(t, 1 - t)
        for k, r in enumerate(sol.row_dual[: -p.extra]):
            if r >= -1e-8:
                continue
            n = p.rows[p.active[k]][0]
            results.add(n[:-1] if n[0] in BRANCH else n)
        dest.write_text(
            json.dumps({args.mode: sorted(results, key=repr)}, separators=(",", ":"))
        )
        print(t, value, slope, len(results), round(monotonic() - start, 2), flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=("outer", "inner"))
    ap.add_argument("--seed", default="r3_sparse.json")
    ap.add_argument("--size", type=int, default=10)
    ap.add_argument("--sources", type=int, default=8)
    ap.add_argument("--directions", default=".5,.3,.7,.85,.93,.97,.99,.999,.1,.02")
    ap.add_argument("--geoms", default="simple")
    ap.add_argument("--output", required=True)
    run(ap.parse_args())
