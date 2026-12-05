# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy", "cvxpy", "scipy", "threadpoolctl", "clarabel"]
# ///
"""Produce a feasible witness for a restricted continuum relaxation as a ceiling test."""

import argparse, json
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from r1_solve import Search, HERE, DIGITS


def propose(K, N):
    trial = Search(K, N * 2)
    trial.solve([(0, 0), (0.391, 0.391), (0, 0)])
    # Symmetric f: encode exact rational heights with exactly unit total mass.
    f = trial.f.value.reshape(2, -1)
    f = np.clip((f[0, ::-1] + f[1]) / 2, 0, 1)
    f = np.rint(f * 10**8).astype(int)
    residual = N * 10**8 // 2 - f.sum()
    pivot = np.argmax(np.minimum(f, 10**8 - f))
    f[pivot] += residual
    return fit(f, K, division=2)


def fit(f, K, division=4, reverse=(1, 2), extra=()):
    N = len(f)
    modes = np.unique(np.r_[np.arange(1, K * division // 2 + 1) / division, extra])
    w = np.pi * modes
    t = np.arange(N + 1) / N
    C = 2 * np.diff(np.sin(np.outer(w, t)) / w[:, None], axis=1) @ (f / 10**8)
    x = np.arange(2 * N + 1) / N
    A = 2 * np.diff(np.sin(np.outer(w, x)) / w[:, None], axis=1)
    rhs = 2 * np.sinc(modes) * C - C * C
    ids_mode = [list(modes).index(z) for z in reverse]
    eq = np.vstack((2 * np.diff(x), 2 * np.diff(x**3) / 3, A[ids_mode]))
    active = ~np.isin(np.arange(len(modes)), ids_mode)
    I = np.eye(2 * N)
    inequalities = np.vstack(
        (np.c_[A[active], np.zeros(active.sum())], np.c_[I, -np.ones(2 * N)])
    )
    bounds = [(0, max(0, 2 - v)) for v in x[1:]] + [(0, 1)]
    # Close to 0 and exact reverse modes the Fourier slack vanishes rapidly.
    dist = np.min(abs(modes[:, None] - np.array(reverse)[None, :]), axis=1)
    guard = 3e-8 * np.minimum(1, modes**4) * np.minimum(1, dist**2)
    res = linprog(
        np.r_[np.zeros(2 * N), 1],
        A_ub=inequalities,
        b_ub=np.r_[rhs[active] - guard[active], np.zeros(2 * N)],
        A_eq=np.c_[eq, np.zeros(len(eq))],
        b_eq=np.r_[1, 2 / 3, rhs[ids_mode]],
        bounds=bounds,
        method="highs",
        options={
            "primal_feasibility_tolerance": 1e-10,
            "dual_feasibility_tolerance": 1e-10,
        },
    )
    if not res.success:
        raise RuntimeError(res.message)
    values = res.x[:-1]
    limit = res.x[-1] + 1e-7
    from scipy.linalg import qr

    ids = np.flatnonzero(
        (values > 1e-5) & (values < np.minimum(limit, 2 - x[1:]) - 1e-5)
    )
    _, _, piv = qr(eq[:, ids], pivoting=True)
    adjust = ids[piv[: len(eq)]]
    encoded = np.rint(values * DIGITS).astype(int)
    # Downward rounding preserves the physical support cap at rational cell edges.
    for i in range(len(encoded)):
        encoded[i] = max(0, min(encoded[i], (2 * N - i - 1) * DIGITS // N))
    data = {
        "v": [int(round(10000 * v)) for v in modes],
        "reverse": list(reverse),
        "f": f.tolist(),
        "m": encoded.tolist(),
        "adjust": adjust.tolist(),
        "cap": int(np.ceil(limit * DIGITS)),
    }
    print(K, N, limit, adjust, flush=True)
    return data


def dense(N, division):
    import cvxpy as cp

    modes = np.unique(
        np.r_[np.arange(1, 19 * division + 1) / division, 0.371, 1.337, 4.715, 7.823]
    )
    w = np.pi * modes
    x = np.arange(2 * N + 1) / N
    A = 2 * np.diff(np.sin(np.outer(w, x)) / w[:, None], axis=1)
    f = cp.Variable(N)
    m = cp.Variable(2 * N)
    C = cp.Variable(len(modes))
    cap = cp.Variable()
    c0 = [
        f >= 0,
        f <= 1,
        m >= 0,
        m <= cap,
        m <= 2 - x[1:],
        cp.sum(f) == N / 2,
        cp.sum(m) == N / 2,
        2 * np.diff(x**3) @ m == 2,
        C == A[:, :N] @ f,
    ]
    av = A @ m
    s = 2 * np.sinc(modes)
    for k, target in [(1, 0.391), (2, -0.053)]:
        i = list(modes).index(k)
        c0.extend([av[i] == -(target**2), C[i] == target])
    ids = np.flatnonzero(~np.isin(modes, [1, 2]))
    c0.append(av[ids] - cp.multiply(s[ids], C[ids]) + cp.square(C[ids]) <= 0)
    prob = cp.Problem(cp.Minimize(cap), c0)
    prob.solve(
        solver="CLARABEL",
        tol_gap_abs=1e-10,
        tol_gap_rel=1e-10,
        tol_feas=1e-11,
        max_iter=200,
    )
    print("dense", N, division, prob.status, prob.value, flush=True)
    heights = np.rint(np.clip(f.value, 0, 1) * 10**8).astype(int)
    heights[np.argmax(np.minimum(heights, 10**8 - heights))] += N * 10**8 // 2 - sum(
        heights
    )
    return fit(heights, 38, division, extra=(0.371, 1.337, 4.715, 7.823))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--cells", type=int, default=192)
    p.add_argument("--output", type=Path, default=HERE / "r1_relaxed.json")
    args = p.parse_args()
    witnesses = [propose(38, args.cells), dense(args.cells, 4), dense(args.cells, 8)]
    args.output.write_text(json.dumps(witnesses, separators=(",", ":")) + "\n")
