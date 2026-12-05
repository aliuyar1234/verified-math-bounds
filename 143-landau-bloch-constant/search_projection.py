"""Discover a candidate radial dual in the R1 row pool. Requires NumPy and SciPy."""

import argparse
import json
from math import isfinite

import numpy as np
from scipy.optimize import linprog

from verify_r1 import S, certificate, rows_from


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "upper", type=int, help="reference annulus upper radius in hundredths"
    )
    parser.add_argument(
        "x", type=float, help="real projection of the second log coefficient"
    )
    parser.add_argument(
        "y", type=float, help="real projection of the third log coefficient"
    )
    args = parser.parse_args()
    data, _, _ = certificate()
    allowed = {upper: lower for lower, upper, _ in data["bands"]}
    if args.upper not in allowed or not all(map(isfinite, (args.x, args.y))):
        parser.error(f"use finite projections and an upper radius in {sorted(allowed)}")
    upper = args.upper / 100
    lower = allowed[args.upper] / 100
    rows = rows_from(data)
    degrees = np.arange(2, data["n"] + 1)
    matrix = np.array(
        [[(z.lo + z.hi) / (2 * S) for z in vector] for _, _, vector in rows]
    )
    scales = np.array([scale / 1000 for scale, _, _ in rows])
    tails = np.array([cost / S for _, cost, _ in rows])

    # The averaged cost only guides discovery. The proof uses pointwise costs.
    nodes, weights = np.polynomial.legendre.leggauss(16)
    normalized_radii = (upper + lower + (upper - lower) * nodes) / (2 * upper)
    costs = (
        -weights @ np.log1p(-((normalized_radii[:, None] * scales) ** 2)) / 2 + tails
    )
    bounds = [(-16, 16)] * len(degrees)
    for i, projection in enumerate((args.x, args.y)):
        power = int(degrees[i]) + 1
        moment = (1 - (lower / upper) ** power) / (power * (1 - lower / upper))
        bounds[i] = (moment * projection, moment * projection)
    result = linprog(upper**degrees, A_ub=matrix, b_ub=costs, bounds=bounds)
    if not result.success:
        raise SystemExit(result.message)
    sparse_dual = []
    for row, marginal in enumerate(result.ineqlin.marginals):
        integer = round(-marginal * 10**10)
        if integer > 0:
            sparse_dual.append([row, integer])
    print(json.dumps([round(1000 * result.fun), sparse_dual]))


if __name__ == "__main__":
    main()
