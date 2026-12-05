"""Generate and validate local subcell inequalities by binary enumeration."""

from functools import lru_cache
from math import lcm
from fractions import Fraction as F
import itertools


@lru_cache(maxsize=None)
def vertices(shape, k):
    import numpy as np

    span = sorted({k * i - r + s for i in shape for r in range(k) for s in range(k)})
    if len(span) > 19:
        raise ValueError("enumeration too large")
    indices = {s: i for i, s in enumerate(span)}
    signs = (
        2 * ((np.arange(1 << (len(span) - 1))[:, None] >> np.arange(len(span))) & 1) - 1
    )
    Z = np.stack(
        [
            sum(signs[:, indices[k * i - r + s]] for s in range(k))
            for i in shape
            for r in range(k)
        ],
        axis=1,
    ).reshape(len(signs), len(shape), k)
    pairs = list(itertools.combinations_with_replacement(range(len(shape)), 2))
    arr = np.stack([(Z[:, i] * Z[:, j]).sum(axis=1) for i, j in pairs], axis=1)
    return np.unique(arr, axis=0)


@lru_cache(maxsize=None)
def facets(shape, k):
    from scipy.spatial import ConvexHull
    import numpy as np

    pts = vertices(shape, k)
    pairs = list(itertools.combinations_with_replacement(range(len(shape)), 2))
    hull = ConvexHull(pts, qhull_options="Qx")
    out = set()
    for row in np.unique(np.round(hull.equations, 9), axis=0):
        v = row[:-1]
        v = v / abs(v).max()
        fr = [F(float(z)).limit_denominator(10000) for z in v]
        den = lcm(*(q.denominator for q in fr))
        b = tuple(int(x * den) for x in fr)
        if max(map(abs, b)) > 2000 or any(
            b[p] < 0 for p, (i, j) in enumerate(pairs) if i == j
        ):
            continue
        val = int((pts @ b).max())
        if min(b) == max(b) == 0:
            continue
        out.add((b, val))
    return sorted(out)


def study(Q, verbose=True):
    import numpy as np

    n = len(Q) - 1
    out = []
    for shape, k in [
        ((0, 1), 2),
        ((0, 1), 4),
        ((0, 1), 6),
        ((0, 1, 2), 2),
        ((0, 1, 2), 3),
        ((0, 1, 3), 2),
        ((0, 1, 4), 2),
    ]:
        fs = facets(shape, k)
        ij = list(itertools.combinations_with_replacement(shape, 2))
        v = np.array(
            [[Q[i + x, i + y] for x, y in ij] for i in range(1, n - shape[-1])]
        )
        worst = 0
        for b, c in fs:
            r = (v @ b - c / k**3) / max(map(abs, b))
            worst = max(worst, max(r))
            for ix in np.flatnonzero(r > 1e-6):
                out.append((r[ix], ("cell", tuple(ix + 1 + x for x in shape), k, b, c)))
        if verbose:
            print("shape", shape, k, "facets", len(fs), "worst", worst, flush=True)
    return out


if __name__ == "__main__":
    import sys, numpy as np

    x = study(np.load(sys.argv[1]))
    print("violated", len(x))
    print(sorted(x, reverse=True)[:3])
