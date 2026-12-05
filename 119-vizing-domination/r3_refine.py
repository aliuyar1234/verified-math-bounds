"""Recheck the seven unresolved packing-ratio regions with narrower variable intervals."""

from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction as F
from math import ceil, floor
import argparse
import r2_certificates as old
from r3_certificates import EmptyBox, make
from r3_compact import compact
from r3_frontier import Hard, initial_boxes, mainvars, staged_testjob

HIGH = F(867, 1250)
REGIONS = {
    (15, 5, 2),
    (15, 4, 1),
    (15, 2, 0),
    (15, 5, 1),
    (15, 4, 2),
    (15, 3, 1),
    (16,),
}


def divide(box, nx, ny):
    a, b, c, d = box
    for i in range(nx):
        for j in range(ny):
            yield (
                a + (b - a) * i / nx,
                a + (b - a) * (i + 1) / nx,
                c + (d - c) * j / ny,
                c + (d - c) * (j + 1) / ny,
            )


def low_boxes():
    for key, b in initial_boxes(HIGH):
        if key not in REGIONS:
            continue
        if len(key) == 1:
            a, z, _, _ = b
            yield from divide((a, z, a, min(HIGH, z + 3 * HIGH - 2)), 6, 14)
        else:
            yield from divide(b, 2, 3)


def tighten(model, reduced, solver, ref, names):
    count = Counter()
    for i, name in enumerate(model.names):
        if name not in names:
            continue
        key = (name, count[name])
        count[name] += 1
        if i not in reduced.orig:
            continue
        j = reduced.orig[i]
        a, b = model.bounds[i]
        lo = max(a, F(floor(solver.bound(j) * 10**6), 10**6))
        hi = min(b, F(ceil(-solver.bound(j, -1) * 10**6), 10**6))
        if lo > hi:
            raise EmptyBox("coordinate bounds", key)
        ref[key] = lo, hi


def low_job(job):
    target, box = job
    todo = [(box, {})]
    rejected = 0
    groups = (
        "phi phiW rhoW S",
        "f alt_r alt_f S3 A B C E z",
        "gen0_next_p gen0_next_f scored_phiW gen0_scored_phiW layer_phi2 layer_pack2 layer_demand2",
        "S4 a O dup P Pw Pb Y JY alt_a layer_demand3 layer_phi3 scored_pxW gen0_scored_pxW mu iso iso_degree",
    )
    while todo:
        (xl, xh, yl, yh), ref = todo.pop()
        xl = max(xl, yl - (3 * target - 2))
        xh = min(xh, yh, target)
        yl = max(yl, xl)
        yh = min(yh, target, xh + 3 * target - 2)
        if xl > xh or yl > yh:
            continue
        box = (xl, xh, yl, yh)
        try:
            basic = old.make(box, target, ref, target)
            solver = Hard(basic)
            solver.bound()
            if not ref:
                solver.tighten(ref, mainvars)
            for names in (*groups, None):
                model = make(box, target, ref, target, True)
                reduced = compact(model)
                solver = Hard(reduced)
                solver.bound()
                if names is not None:
                    tighten(model, reduced, solver, ref, set(names.split()))
        except EmptyBox:
            rejected += 1
            continue
        if max(xh - xl, yh - yl) < F(1, 2500):
            return False, rejected, box
        if xh - xl >= yh - yl:
            children = divide(box, 2, 1)
        else:
            children = divide(box, 1, 2)
        todo.extend((child, ref.copy()) for child in children)
    return True, rejected, ()


def certify(target, workers, only_low=False, progress=False):
    assert F(2, 3) <= target <= HIGH
    with ProcessPoolExecutor(workers) as pool:
        tasks = {}
        if not only_low:
            for key, box in initial_boxes(HIGH):
                if key not in REGIONS:
                    tasks[pool.submit(staged_testjob, (HIGH, box, True))] = "high"
        for box in low_boxes():
            tasks[pool.submit(low_job, (target, box))] = "low"
        results = []
        for f in as_completed(tasks):
            row = f.result()
            results.append((tasks[f], row))
            if progress and (len(results) % 10 == 0 or not row[0]):
                print("finished", len(results), "of", len(tasks), row, flush=True)
    high_count = sum(label == "high" and row[0] for label, row in results)
    low_count = sum(row[1] for label, row in results if label == "low")
    return (
        all(row[0] for _, row in results),
        high_count,
        low_count,
        [row[2] for _, row in results if not row[0]],
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable Python assertions")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("target", type=F)
    p.add_argument("--workers", type=int, default=8)
    p.add_argument("--low-only", action="store_true")
    p.add_argument("--progress", action="store_true")
    a = p.parse_args()
    result = certify(a.target, a.workers, a.low_only, a.progress)
    print("targeted result", a.target, *result, flush=True)
