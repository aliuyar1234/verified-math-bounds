# /// script
# requires-python = ">=3.13"
# dependencies = ["numpy==2.5.5", "scipy==1.18.1", "cvxopt==1.3.3", "threadpoolctl==3.8.0"]
# ///
"""Propose the R2 certificate with HiGHS or run joint random-offset SDP experiments."""

import argparse, gzip
from pathlib import Path
from r2_refine import F, hat, flow, source_kernel
from r2_verify import SPIN_FLOOR
from r1_record import source
from r2_rebase import capture
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import json


def build(out, J=18, L=24):
    src, v = source()
    leaf, rec, _, _ = capture(src, v, 0)
    base = rec["cert_exact_fr"]
    pi = v.v3.compute_certified_pi_bounds()
    n = leaf["n"]
    P = (J + 1) * L - 1
    tags = [("small", j) for j in range(1, P + 1)]
    for j in range(1, min(P, 2 * L + 1)):
        for k in range(j, P - j + 1):
            if k <= 2 * L or j < 5 or k % max(1, L // 4) == 0:
                tags.append(("triangle", j, k))
    for w in [1, 2, 3, 4, 6, 8, 12]:
        for m in range(2, min((P + 1) // (2 * w), 18) + 1):
            for j in range(1, (P + 1) // (w * m)):
                tags.append(("dilate", j, w, m))
    II = []
    JJ = []
    VV = []
    for i, tag in enumerate(tags):
        for j, w in flow(tag, P).items():
            II.append(i)
            JJ.append(j)
            VV.append(-float(w))
    sm = hat(0, L)
    for k in (0, 1):
        for j, w in sm.items():
            II.append(len(tags) + k)
            JJ.append(j)
            VV.append(float(w) * (1 if k == 0 else -1))
    A = coo_matrix((VV, (II, JJ)), shape=(len(tags) + 2, P + 1)).tocsr()
    theta = F(leaf["v4_subadd"]["theta"])
    N, cost, p, penalty = source_kernel(leaf, theta, J, L)
    cc = -np.array([float(p.get(i, 0)) for i in range(P + 1)]) * 1e7
    # Fixed fractions of the candidate cap; retain narrower central intervals at the true bottleneck.
    knots = sorted(
        {F(0), F(1)}
        | {F(j, 720) for j in range(4, 100, 2)}
        | {F(1, 3 * j) for j in range(1, 33)}
    )
    outrows = []
    for lo, hi in zip(knots, knots[1:]):
        res = linprog(
            cc,
            A_ub=A,
            b_ub=np.r_[np.zeros(len(tags)), float(hi), -float(lo)],
            bounds=(0, 1),
            method="highs",
            options={
                "dual_feasibility_tolerance": 1e-8,
                "primal_feasibility_tolerance": 1e-8,
            },
        )
        if not res.success:
            raise ValueError(res.message)
        mult = -res.ineqlin.marginals / 1e7
        outrows.append(
            dict(
                lo=str(lo),
                hi=str(hi),
                u=str(F(round(max(0, mult[-2]) * 1e17), 10**17)),
                l=str(F(round(max(0, mult[-1]) * 1e17), 10**17)),
                flows=[
                    [t, str(F(round(a * 1e17), 10**17))]
                    for t, a in zip(tags, mult)
                    if a > 5e-17
                ],
            )
        )
    row = dict(J=J, L=L, P=P, theta=str(theta), pieces=outrows)
    from r2_scalar import threshold

    floor = threshold(leaf, base, pi, row, SPIN_FLOOR)
    print("exact", floor, "pieces", len(outrows), flush=True)
    data = dict(format=1, target=str(F(floor, 10**15)), inner=row)
    payload = (json.dumps(data, separators=(",", ":")) + "\n").encode()
    Path(out).write_bytes(gzip.compress(payload, compresslevel=9, mtime=0))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--out", type=Path, default=Path(__file__).with_name("r2_certificate.json.gz")
    )
    p.add_argument("--coarse-lags", type=int, default=18)
    p.add_argument("--refinement", type=int, default=24)
    p.add_argument(
        "--sdp",
        type=int,
        metavar="N",
        help="run the full joint diagnostic SDP at grid N",
    )
    args = p.parse_args()
    if args.sdp:
        import os

        os.environ["R2_SPLIT"] = "1"
        from r2_diagnostic import run
        from threadpoolctl import threadpool_limits

        with threadpool_limits(1):
            run(args.sdp, "svt", (0, 1), 0.000375)
    else:
        build(args.out, args.coarse_lags, args.refinement)
