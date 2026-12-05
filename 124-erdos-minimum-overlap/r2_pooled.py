# /// script
# requires-python = ">=3.13"
# dependencies = ["numpy==2.5.5","scipy==1.18.1","cvxopt==1.3.3","threadpoolctl==3.8.0"]
# ///
"""Search large grids using piecewise-linear parameterizations of lag and diagonal weights."""

import argparse, os, json

for key in ("OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"
from time import monotonic
from pathlib import Path
import numpy as np
from scipy.linalg import toeplitz, null_space
from cvxopt import solvers, matrix, spmatrix
from threadpoolctl import threadpool_limits


def hats(n, spacing):
    knots = sorted(
        set(range(0, n + 1, spacing))
        | set(range(min(10, n) + 1))
        | set(range(max(0, n - 10), n + 1))
        | {n // 2}
    )
    out = []
    for j in range(len(knots)):
        val = np.zeros(len(knots))
        val[j] = 1
        g = np.interp(np.arange(n + 1), knots, val)
        out.append(g / g.sum())
    return out


def solve(n, groups, hmax, out):
    start = monotonic()
    m = n + 1
    i = np.arange(m // 2)
    even = np.zeros((m, len(i) + m % 2))
    odd = np.zeros((m, len(i)))
    even[i, i] = even[n - i, i] = 1 / np.sqrt(2)
    odd[i, i] = 1 / np.sqrt(2)
    odd[n - i, i] = -1 / np.sqrt(2)
    if m % 2:
        even[len(i), -1] = 1
    even = even @ null_space(np.ones((1, m)) @ even)
    blocks = (even, odd)
    lag = hats(n, max(2, n // groups))
    dh = hats(n // 2, max(2, n // (groups * 2)))
    diag = [p[np.minimum(np.arange(m), np.arange(m)[::-1])] for p in dh]
    diag = [p / p.sum() for p in diag]
    k = np.arange(n, -1, -1, dtype=float) / (2 * n)
    k[0] -= 1 / (6 * n)
    k[-1] = 1 / (12 * n)
    cap = np.ones(m)
    cap[[0, -1]] = 1 / 3
    norm = np.ones(m)
    norm[-1] = 0.5
    rows = []
    cost = []
    normal = []
    sem = [[], []]

    def add(tag, objective, area, A):
        rows.append(tag)
        cost.append(objective)
        normal.append(area)
        for t, b in enumerate(blocks):
            sem[t].append((-n * (b.T @ A @ b)).T.ravel())

    def lagrow(p):
        col = -p / (4 * n)
        col[0] *= 2
        return toeplitz(col)

    for i, p in enumerate(lag):
        A = lagrow(p)
        a = k @ p
        add(("cap", i), a, norm @ p, A)
        add(("pos", i), -a, 0, -A)
    for i, p in enumerate(diag):
        add(("diag", i), -cap @ p, 0, np.diag(p))
    wh = -2 * (2 * np.arange(m) + 1 - n) / n**2
    Q = np.eye(m)
    Q[0, n] = Q[n, 0] = 1
    add(
        ("v",),
        -n * hmax * hmax - 1 / (3 * n),
        0,
        n * np.outer(wh, wh) + Q / (3 * n * n),
    )
    for j in range(1, 33):
        p = np.zeros(m)
        p[0] = -3
        p[j] = 1 / j
        add(("s", j), k @ p, 0, lagrow(p))
    solvers.options.update(
        show_progress=False,
        abstol=1e-10,
        reltol=1e-9,
        feastol=1e-9,
        maxiters=70,
        refinement=1,
    )
    sz = len(rows)
    G = [matrix(np.stack(seq, axis=1)) for seq in sem]
    hs = [matrix(0.0, (b.shape[1], b.shape[1])) for b in blocks]
    result = solvers.sdp(
        matrix(-np.asarray(cost)),
        spmatrix(-1.0, range(sz), range(sz)),
        matrix(0.0, (sz, 1)),
        G,
        hs,
        matrix(np.array(normal)[None, :]),
        matrix([1.0]),
        kktsolver="chol",
    )
    x = np.asarray(result["x"]).ravel()
    print(
        json.dumps(
            dict(
                n=n,
                groups=groups,
                variables=sz,
                dual=float(np.array(cost) @ x),
                status=result["status"],
                seconds=round(monotonic() - start, 3),
            )
        ),
        flush=True,
    )
    terms = {}
    for tag, a in zip(rows, x):
        if tag[0] in ("cap", "pos", "diag"):
            p = diag[tag[1]] if tag[0] == "diag" else lag[tag[1]]
            for j in np.flatnonzero(p):
                key = (tag[0], int(j))
                terms[key] = terms.get(key, 0) + p[j] * a
        else:
            terms[tag] = a
    data = dict(
        n=n,
        mode="pooled",
        zbox=[0, 1],
        hmax=hmax,
        names=list(terms),
        weights=list(terms.values()),
    )
    if out:
        Path(out).write_text(json.dumps(data))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--n", type=int, required=True)
    p.add_argument("--groups", type=int, default=80)
    p.add_argument("--out")
    p.add_argument("--hmax", type=float, default=0.000375)
    a = p.parse_args()
    with threadpool_limits(1):
        solve(a.n, a.groups, a.hmax, a.out)
