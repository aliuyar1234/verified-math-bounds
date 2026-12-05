"""Optional floating-point searches. Run with phase, windows, grid, or primal."""

import numpy as np
from scipy.sparse import csr_matrix, kron, eye, vstack
from scipy.optimize import linprog
from scipy.optimize import minimize

TH = 4.493409457909


def score(control, n=1024):
    half = 2 * np.pi / TH
    delta = half / n
    # Positive half divided into n cells. The cutoff cell is charged as full.
    x = (np.arange(n) + 0.5) * delta
    floor = (np.arange(n) * delta < 1).astype(float)
    atom = control[0]
    orient = np.interp(x, np.linspace(0, 1, len(control) - 1), control[1:])
    y = floor / atom
    for _ in range(165):
        h = np.r_[y * orient, (y * (1 - orient))[::-1]]
        ft = np.fft.rfft(h)
        corr = np.fft.irfft(abs(ft) ** 2)[: n + 1] * delta
        z = np.maximum(0, (floor - np.minimum(corr[:-1], corr[1:])) / atom)
        if max(abs(z - y)) < 2e-10:
            break
        y = 0.7 * y + 0.3 * z
    return (atom + sum(y) * delta) ** 2


def trial(c, split, N=64, degree=12, exactgrid=False):
    t = 4.493409457909 / 2
    m = 1 / c
    b = 1 - 2 * m
    D = b + 2 * m * np.sinc(2 * t / np.pi)
    k = np.arange(1, degree + 1)
    cen = b + 2 * m * np.sinc(k * t / np.pi) - 2 * split * (k % 2)
    er = (k // 2) * ((k + 1) // 2) * D
    # grid errors each moment from independent interpolation of the two axes
    e1 = 0 if exactgrid else 0.5 * (np.pi / N) ** 2
    r = np.sqrt(cen[0])
    w = np.sqrt(max(0, D))
    x = np.arange(N) * 2 * np.pi / N
    diff = x[:, None] - x
    # symmetric coupling using both conditional row- and column constraints implicitly via variables upper triangular
    i, j = np.triu_indices(N)
    mult = np.where(i == j, 1, 2)

    def symrow(B):
        A = csr_matrix(B).tocoo()
        row = A.row
        first_cell = A.col // N
        second_cell = A.col % N
        first_cell, second_cell = (
            np.minimum(first_cell, second_cell),
            np.maximum(first_cell, second_cell),
        )
        ij = first_cell * N - first_cell * (first_cell + 1) // 2 + second_cell
        return csr_matrix((A.data, (row, ij)), shape=(B.shape[0], N * (N + 1) // 2))

    mats = []
    rhs = []
    for h, center, rad in [
        (np.cos(x), r, e1),
        (np.sin(x), 0, e1),
        (np.cos(2 * x), 0, w + 4 * e1),
        (np.sin(2 * x), 0, w + 4 * e1),
    ]:
        for sign in (-1, 1):
            mats.append(symrow(kron(eye(N), csr_matrix(sign * (h - center) - rad))))
            rhs.extend([0.0] * N)
    for n, h in enumerate(k):
        q = np.cos(h * diff[i, j]) * mult
        mats.append(csr_matrix(q))
        rhs.append(cen[n] + (er[n] if h % 2 else 0) + 2 * h * h * e1)
        mats.append(csr_matrix(-q))
        rhs.append(-cen[n] + er[n] + 2 * h * h * e1)
    a = vstack(mats, format="csr")
    res = linprog(
        np.zeros(len(mult)),
        A_ub=a,
        b_ub=rhs,
        A_eq=csr_matrix(mult),
        b_eq=[1.0],
        method="highs",
        options={"time_limit": 30},
    )
    return res.status


def reproduce_phases(degree=10):
    import gzip
    import json
    from pathlib import Path
    from scipy.linalg import eigh, toeplitz

    k = np.arange(degree + 1)
    frequency = TH / 2
    path = Path(__file__).with_name("r1_primal_witnesses.json.gz")
    w = np.array(json.loads(gzip.decompress(path.read_bytes()))["real"]) * 1e-9
    n = len(w) - 1
    line = 0.6266 + np.exp(1j * frequency * k[:, None] * (np.arange(n) + 0.5) / n) @ (
        (w[:-1] + w[1:]) / (2 * n)
    )
    c = 2 - 2 * np.sinc(TH / np.pi)
    u = np.sqrt(np.maximum(0, 1 - 2 / c + 2 / c * np.sinc(k * frequency / np.pi)))
    u[2] = 0

    def objective(x):
        z = u * np.exp(1j * np.r_[0, 0, x])
        vals, vecs = eigh(toeplitz(z))
        negative = np.minimum(vals - 3e-6, 0)
        error = (vecs * negative) @ vecs.conj().T
        grad = np.array([-4 * np.imag(z[j] * np.trace(error, j)) for j in k[2:]])
        return negative @ negative, grad

    start = np.angle(line[2:]) - k[2:] * np.angle(line[1])
    opt = minimize(
        objective,
        start,
        jac=True,
        method="L-BFGS-B",
        options={"ftol": 1e-25, "gtol": 1e-14, "maxiter": 6000, "maxcor": 25},
    )
    print(
        "candidate phases, in 10^-8 radians:", np.rint(opt.x * 1e8).astype(int).tolist()
    )


def compare_windows():
    from scipy.linalg import toeplitz

    c = 2.43452
    u = np.sqrt(1 - 2 / c + 2 / c * np.sinc(np.arange(25) * TH / np.pi))
    u[1] = 0.002
    for degree in (5, 8, 12, 16, 24):
        gram = toeplitz(u[: degree + 1])
        v = np.ones(degree + 1) / (degree + 1)
        opt = minimize(
            lambda x: x @ gram @ x,
            v,
            jac=lambda x: 2 * gram @ x,
            constraints=[dict(type="eq", fun=lambda x: x.sum() - 1)],
            bounds=[(0, 1)] * (degree + 1),
            tol=1e-14,
        )
        print(
            degree,
            "candidate atom cap",
            opt.fun,
            "curvature",
            TH**2
            * np.average(
                (
                    np.arange(degree + 1)
                    - np.average(np.arange(degree + 1), weights=opt.x)
                )
                ** 2,
                weights=opt.x,
            ),
        )


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("experiment", choices=["phase", "windows", "grid", "primal"])
    args = parser.parse_args()
    if args.experiment == "phase":
        reproduce_phases()
    elif args.experiment == "windows":
        compare_windows()
    elif args.experiment == "grid":
        for b in [0, 0.015, 0.03, 0.045, 0.055]:
            print(
                "antipodal split", b, "HiGHS status", trial(2.4346544, b, 40, 14, True)
            )
    else:
        rng = np.random.default_rng(42)
        for start in [np.ones(7), np.linspace(0.1, 1, 7), rng.uniform(size=7)]:
            v = np.r_[0.6266, start]
            result = minimize(
                score,
                v,
                method="L-BFGS-B",
                bounds=[(0.58, 0.68)] + [(0, 1)] * 7,
                options={"maxiter": 45, "ftol": 1e-12},
            )
            print(
                "diagnostic stepped costs",
                round(score(v), 8),
                round(result.fun, 8),
                "orientation",
                np.round(result.x, 4),
                flush=True,
            )
