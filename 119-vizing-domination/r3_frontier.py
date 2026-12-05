"""Exact box exclusions, with warm-started hard-LP dual proposals."""

from fractions import Fraction as F
from collections import Counter
import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
from math import floor, ceil
import highspy
import numpy as np
from r3_certificates import make, EmptyBox
from r3_search import impossible
import r2_certificates as old


class Hard:
    def __init__(self, m):
        self.m = m
        M, b = m.matrix
        self.h = h = highspy.Highs()
        h.silent()
        h.setOptionValue("solver", "simplex")
        h.setOptionValue("threads", 1)
        h.setOptionValue("primal_feasibility_tolerance", 1e-9)
        h.setOptionValue("dual_feasibility_tolerance", 1e-9)
        h.addVars(
            len(m.bounds),
            np.array([float(v[0]) for v in m.bounds]),
            np.array([float(v[1]) for v in m.bounds]),
        )
        h.addRows(
            len(b),
            np.full(len(b), -highspy.kHighsInf),
            b,
            M.nnz,
            M.indptr,
            M.indices,
            M.data,
        )

    def bound(self, idx=None, sgn=1):
        m = self.m
        h = self.h
        if idx is not None:
            h.changeColCost(idx, float(sgn))
        h.run()
        status = h.getModelStatus()
        if status == highspy.HighsModelStatus.kInfeasible:
            _, ok, ray = h.getDualRay()
            if ok and self.replay(ray, {}) > 0:
                raise EmptyBox("hard dual")
            if impossible(m):
                raise EmptyBox("elastic dual")
            result = m.bound(idx, sgn) if idx is not None else F(0)
        elif status == highspy.HighsModelStatus.kOptimal:
            result = self.replay(
                h.getSolution().row_dual, {idx: F(sgn)} if idx is not None else {}
            )
        else:
            result = m.bound(idx, sgn) if idx is not None else F(0)
        if idx is not None:
            h.changeColCost(idx, 0.0)
        return result

    def replay(self, dual, grad):
        for j in np.flatnonzero(np.asarray(dual) < -1e-12):
            lam = F(float(-dual[j])).limit_denominator(10**8)
            for i, c in self.m.rows[j].items():
                grad[i] = grad.get(i, 0) - lam * c
        return grad.pop(-1, F(0)) + sum(
            v * self.m.bounds[i][v < 0] for i, v in grad.items()
        )

    def tighten(self, ref, names):
        count = Counter()
        for i, n in enumerate(self.m.names):
            if n not in names:
                continue
            k = (n, count[n])
            count[n] += 1
            lo, hi = self.m.bounds[i]
            lo = max(lo, F(floor(self.bound(i) * 10**6), 10**6))
            hi = min(hi, F(ceil(-self.bound(i, -1) * 10**6), 10**6))
            if lo > hi:
                raise EmptyBox("interval", k, lo, hi)
            ref[k] = lo, hi


mainvars = set(
    "phi z f L S A B C E a loss P Pw Pb Y JY O dup defect alt_r alt_z alt_f alt_a".split()
)
more = mainvars | set(
    "S3 S4 P3 P4 local0 local2 phiW rhoW scored_phiW scored_pxW mu iso iso_degree layer_demand2 layer_demand3 layer_pack2".split()
)


def testjob(job):
    T, L, mesh, box, *options = job
    strong = options[0] if options else True
    todo = [(box, {}, 0)]
    n = 0
    while todo:
        (xl, xh, yl, yh), ref, level = todo.pop()
        eps = 3 * T - 2
        xl = max(xl, yl - eps)
        xh = min(xh, yh)
        yl = max(yl, xl)
        yh = min(yh, xh + eps)
        if xl > xh or yl > yh:
            continue
        box = xl, xh, yl, yh
        width = max(xh - xl, yh - yl)
        try:
            cheap = old.make(box, T, ref, L)
            h = Hard(cheap)
            h.bound()
            if width < F(1, 28):
                if not ref:
                    h.tighten(ref, mainvars)
                model = make(box, T, ref, L, True, strong_credit=strong)
                h = Hard(model)
                h.bound()
                if width < F(1, 100) and (level % 3 == 0 or width <= mesh):
                    h.tighten(ref, more)
                    model = make(box, T, ref, L, True, strong_credit=strong)
                    h = Hard(model)
                    h.bound()
                if width <= mesh:
                    return (False, n, box)
        except EmptyBox:
            n += 1
            continue
        if xh - xl >= yh - yl:
            mid = (xl + xh) / 2
            bs = ((xl, mid, yl, yh), (mid, xh, yl, yh))
        else:
            mid = (yl + yh) / 2
            bs = ((xl, xh, yl, mid), (xl, xh, mid, yh))
        todo.extend((child, ref.copy(), level + 1) for child in bs)
    return True, n, ()


def staged_testjob(job):
    T, b, strong = job
    n = 0
    todo = [(b, {})]
    eps = 3 * T - 2
    while todo:
        (xl, xh, yl, yh), ref = todo.pop()
        xl = max(xl, yl - eps)
        xh = min(xh, yh)
        yl = max(yl, xl)
        yh = min(yh, xh + eps)
        if xl > xh or yl > yh:
            continue
        b = (xl, xh, yl, yh)
        w = max(xh - xl, yh - yl)
        try:
            m = old.make(b, T, ref, T)
            h = Hard(m)
            h.bound()
            if w < F(1, 28):
                if not ref:
                    h.tighten(ref, mainvars)
                m = make(b, T, ref, T, True, strong_credit=strong)
                h = Hard(m)
                h.bound()
                if w < F(1, 64):
                    for group in (
                        "phi S f phiW alt_r alt_f S3 A B C E z",
                        "layer_demand2 layer_pack2",
                        "a O dup S4",
                        "P Pw Pb Y JY alt_a layer_demand3 scored_phiW scored_pxW mu iso iso_degree",
                    ):
                        h.tighten(ref, set(group.split()))
                        m = make(b, T, ref, T, True, strong_credit=strong)
                        h = Hard(m)
                        h.bound()
                if w < F(1, 2500):
                    return False, n, b
        except EmptyBox:
            n += 1
            continue
        if xh - xl >= yh - yl:
            mid = (xl + xh) / 2
            bs = ((xl, mid, yl, yh), (mid, xh, yl, yh))
        else:
            mid = (yl + yh) / 2
            bs = ((xl, xh, yl, mid), (xl, xh, mid, yh))
        todo.extend((b, ref.copy()) for b in bs)
    return True, n, ()


def initial_boxes(T, subdivide=(13, 14, 15)):
    """Cover x<=y<=x+3T-2. Subdivide the slowest strips before parallel work."""
    for i in range(48):
        lo, hi = T * i / 48, T * (i + 1) / 48
        if i not in subdivide:
            yield (i,), (lo, hi, F(0), T)
            continue
        top = min(T, hi + 3 * T - 2)
        for a in range(6):
            for b in range(14):
                yield (
                    (i, a, b),
                    (
                        lo + (hi - lo) * a / 6,
                        lo + (hi - lo) * (a + 1) / 6,
                        lo + (top - lo) * b / 14,
                        lo + (top - lo) * (b + 1) / 14,
                    ),
                )


def cover(
    T,
    L,
    mesh,
    workers,
    verbose=False,
    subdivide=(13, 14, 15),
    strong=True,
    split_mesh=None,
):
    with ProcessPoolExecutor(workers) as pool:
        futures = {
            pool.submit(
                testjob,
                (
                    T,
                    L,
                    split_mesh if split_mesh and len(key) > 1 else mesh,
                    box,
                    strong,
                ),
            ): key
            for key, box in initial_boxes(T, subdivide)
        }
        out = []
        for task in as_completed(futures):
            r = task.result()
            out.append(r)
            if verbose:
                print(futures[task], r, flush=True)
    return (
        all(r[0] for r in out),
        sum(r[1] for r in out),
        [r[2] for r in out if not r[0]],
    )


def staged_cover(T, workers, strong=True):
    boxes = list(initial_boxes(T))
    boxes.sort(key=lambda t: (abs(t[1][2] - t[1][0]), abs(t[1][0] - F(213, 1000))))
    with ProcessPoolExecutor(workers) as pool:
        futures = [pool.submit(staged_testjob, (T, b, strong)) for _, b in boxes]
        results = [f.result() for f in as_completed(futures)]
    return (
        all(r[0] for r in results),
        sum(r[1] for r in results),
        [r[2] for r in results if not r[0]],
    )


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("T")
    ap.add_argument("--lower", default="2/3")
    ap.add_argument("--mesh", default="1/3000")
    ap.add_argument("--workers", type=int, default=10)
    ap.add_argument("--verbose", action="store_true")
    a = ap.parse_args()
    print(cover(F(a.T), F(a.lower), F(a.mesh), a.workers, a.verbose), flush=True)
