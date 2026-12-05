"""Optional floating-point diagnostics. No result from this file is a proof."""

from argparse import ArgumentParser


def grid_relaxation(intervals):
    import cvxpy as cp

    size = intervals + 1
    pairs = cp.Variable((size, size), symmetric=True)
    floor = cp.Variable()
    constraints = [pairs >> 0, pairs >= 0, cp.sum(pairs) == 1]
    # The last hat has half the integral of each interior hat; the zero hat
    # is omitted. pairs relaxes an outer product of nonnegative bin masses.
    for lag in range(1, size):
        area = (0.5 if lag == intervals else 1.0) / intervals
        constraints.append(cp.sum(cp.diag(pairs, lag)) >= floor * area)
    problem = cp.Problem(cp.Maximize(floor), constraints)
    if intervals <= 40:
        problem.solve(solver="CLARABEL", tol_gap_abs=1e-10, tol_feas=1e-10)
    else:
        problem.solve(solver="SCS", eps=1e-7, max_iters=20000)
    print(
        f"{intervals} intervals: {problem.status}, relaxed cost {1 / floor.value:.8f}"
    )


def phase_fit(degree):
    import numpy as np
    from scipy.linalg import eigh, toeplitz
    from scipy.optimize import minimize

    rng = np.random.default_rng(42)
    theta = 4.493409457909064
    cost = 2 - 2 * np.sinc(theta / np.pi)
    powers = np.arange(degree + 1)
    magnitudes = np.sqrt(
        np.maximum(0, (cost - 2 + 2 * np.sinc(powers * theta / np.pi)) / cost)
    )

    def penalty(angles):
        moments = magnitudes * np.exp(1j * np.r_[0, 0, 0, angles])
        values, vectors = eigh(toeplitz(moments))
        negative = np.minimum(values, 0)
        error_matrix = (vectors * negative) @ vectors.conj().T
        gradient = np.array(
            [-4 * np.imag(moments[j] * np.trace(error_matrix, j)) for j in powers[3:]]
        )
        return negative @ negative, gradient

    best = float("inf")
    for trial in range(10):
        start = (
            rng.normal(size=degree - 2) * 0.01
            if trial == 0
            else rng.uniform(0, 2 * np.pi, degree - 2)
        )
        result = minimize(
            penalty,
            start,
            jac=True,
            method="L-BFGS-B",
            options={"ftol": 1e-14, "maxiter": 600},
        )
        best = min(best, result.fun)
        if best < 1e-13:
            break
    print(f"degree {degree}: squared negative-eigenvalue penalty {best:.5g}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--grid", nargs="*", type=int, default=[])
    parser.add_argument("--phase", nargs="*", type=int, default=[])
    args = parser.parse_args()
    for intervals in args.grid:
        grid_relaxation(intervals)
    for degree in args.phase:
        phase_fit(degree)
