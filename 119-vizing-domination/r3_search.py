"""Branch in the two packing ratios. Verify proposals exclusively with rationals."""

from fractions import Fraction as F
from collections import Counter
import argparse
from concurrent.futures import ProcessPoolExecutor
from math import floor, ceil
from r3_certificates import make, EmptyBox
import r2_certificates as old


def impossible(m):
    from highspy import HighsModelStatus

    h = m.elastic_solver
    h.run()
    if h.getModelStatus() != HighsModelStatus.kOptimal:
        return False
    if h.getObjectiveValue() < 1e-12:
        return False
    grad = {}
    for d, row in zip(h.getSolution().row_dual, m.rows):
        if d >= 0:
            continue
        v = F(float(-d)).limit_denominator(10**9)
        for i, k in row.items():
            grad[i] = grad.get(i, 0) + k * v
    ub = grad.pop(-1, 0) + sum(v * m.bounds[i][v > 0] for i, v in grad.items())
    return ub < 0


def tighten(m, ref, names):
    count = Counter()
    for i, name in enumerate(m.names):
        if name not in names:
            continue
        j = count[name]
        count[name] += 1
        lo, hi = m.bounds[i]
        l = max(lo, F(floor(m.bound(i) * 10**7), 10**7))
        h = min(hi, F(ceil(-m.bound(i, -1) * 10**7), 10**7))
        if l > h:
            raise EmptyBox(name, l, h)
        ref[name, j] = l, h


def solve(job):
    T, lower, small, box = job
    eps = 3 * T - 2
    todo = [box]
    n = 0
    while todo:
        xl, xh, yl, yh = todo.pop()
        xl = max(xl, yl - eps)
        xh = min(xh, yh)
        yl = max(yl, xl)
        yh = min(yh, xh + eps)
        if xl > xh or yl > yh:
            continue
        box = xl, xh, yl, yh
        try:
            m = old.make(box, T, floor_t=lower)
            if impossible(m):
                n += 1
                continue
            ref = {}
            if max(xh - xl, yh - yl) < F(1, 35):
                tighten(
                    m,
                    ref,
                    {
                        "phi",
                        "z",
                        "S",
                        "A",
                        "B",
                        "C",
                        "a",
                        "Pw",
                        "Pb",
                        "loss",
                        "Y",
                        "JY",
                        "f",
                        "L",
                        "E",
                        "dup",
                        "O",
                        "defect",
                    },
                )
                m = make(box, T, ref, lower, inherited=True)
                if impossible(m):
                    n += 1
                    continue
                if max(xh - xl, yh - yl) < F(1, 300):
                    tighten(
                        m,
                        ref,
                        {
                            "phi",
                            "z",
                            "S",
                            "A",
                            "B",
                            "C",
                            "a",
                            "Pw",
                            "Pb",
                            "loss",
                            "P",
                            "S3",
                            "P3",
                            "S4",
                            "P4",
                            "mu",
                            "local2",
                            "local3",
                            "local0",
                        },
                    )
                    m = make(box, T, ref, lower, inherited=True)
                    if impossible(m):
                        n += 1
                        continue
        except EmptyBox:
            n += 1
            continue
        if max(xh - xl, yh - yl) < small:
            return False, n, box
        if xh - xl >= yh - yl:
            mid = (xl + xh) / 2
            todo.extend([(xl, mid, yl, yh), (mid, xh, yl, yh)])
        else:
            mid = (yl + yh) / 2
            todo.extend([(xl, xh, yl, mid), (xl, xh, mid, yh)])
    return True, n, ()


def cover(T, lower, small, workers):
    jobs = [
        (T, lower, small, (T * i / 32, T * (i + 1) / 32, F(0), T)) for i in range(32)
    ]
    with ProcessPoolExecutor(workers) as pool:
        results = list(pool.map(solve, jobs))
    return (
        all(r[0] for r in results),
        sum(r[1] for r in results),
        [r[2] for r in results if not r[0]],
    )


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("upper")
    ap.add_argument("--lower", default=".68885")
    ap.add_argument("--mesh", default="1/6000")
    ap.add_argument("--workers", type=int, default=8)
    args = ap.parse_args()
    print(cover(F(args.upper), F(args.lower), F(args.mesh), args.workers), flush=True)
