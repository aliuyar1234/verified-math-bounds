"""Recompute the positive R2 clearance on a coarser grid with signed integers."""

import argparse
from fractions import Fraction
import multiprocessing as mp
from pathlib import Path
import runpy
import sys
import time

sys.dont_write_bytecode = True


def check_leaf(task):
    i, box, shifts = task
    count = kernel["BINS"] * len(kernel["BANDS"])
    values = selectors[i * count : (i + 1) * count]
    return kernel["scalar_leaf"](box, shifts, values), i


def run(grids, stages, workers, target):
    global kernel, selectors
    kernel = runpy.run_path(str(Path(__file__).resolve().parents[1] / "verify_r2.py"))[
        "decode_certificate"
    ].__globals__
    t0 = time.monotonic()
    data, tree, raw = kernel["decode_certificate"]()
    kernel["EDGES"], kernel["BANDS"] = kernel["build_bands"](data)
    source_bins = tree["bins"]
    assert source_bins == 512
    kernel["BINS"] = source_bins
    cuts = kernel["cap_constraints"](kernel["coefficient_caps"](data["caps"]))
    q = kernel["qfun"](kernel["rat"](4, 5)).mul_int(2)
    assert q.hi * 5**3 < 4 * kernel["S"] * 4**3
    assert q.hi * 5**4 < 5 * kernel["S"] * 4**4
    tasks = kernel["all_leaves"](tree, cuts, raw)
    tasks.sort(key=lambda t: kernel["scale_box"](t[1]))
    kernel["LEVELS"] = kernel["LEVELS"][: stages + 1]
    accepted = []
    count = 0
    for bins in grids:
        stride = source_bins // bins
        selectors = bytes(raw[stride // 2 :: stride])
        kernel["BINS"] = bins
        print(f"{len(tasks)} leaves, {len(kernel['BANDS'])} bands, {bins} bins, "
              f"{stages} conditional stages", flush=True)
        with mp.get_context("fork").Pool(workers) as pool:
            checked = list(pool.imap(check_leaf, tasks, chunksize=4))
        keep = [(v, i) for v, i in checked
                if bins == grids[-1] or v * target.denominator >= kernel["DEN"] * target.numerator]
        accepted.extend(keep)
        count += len(keep) * bins * len(kernel["BANDS"])
        done = {i for _, i in keep}
        tasks = [t for t in tasks if t[0] not in done]
        print(f"Accepted {len(keep)} leaves at {bins} bins", flush=True)
        if not tasks:
            break
    assert len(accepted) == 444
    print(f"Total retained profile choices: {count}", flush=True)
    value, leaf = min(accepted)
    clearance = Fraction(value, kernel["DEN"])
    print(f"Minimum scalar clearance: {clearance} (leaf {leaf})", flush=True)
    print(f"Decimal: {kernel['terminating_decimal'](value, kernel['DEN'])}", flush=True)
    print(f"Elapsed seconds: {time.monotonic() - t0:.2f}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--bins", type=int, choices=[64, 128, 256, 512])
    mode.add_argument("--adaptive", action="store_true")
    parser.add_argument("--target", type=Fraction, default=Fraction("0.51501"))
    parser.add_argument("--stages", type=int, choices=range(15), required=True)
    parser.add_argument("--workers", type=int, default=4)
    args = parser.parse_args()
    grids = [64, 128, 256, 512] if args.adaptive else [args.bins]
    run(grids, args.stages, args.workers, args.target)
