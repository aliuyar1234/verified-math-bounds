"""Independent numerical tests for complex Grothendieck games. Requires NumPy and SciPy."""

import numpy as np
import itertools, math
from scipy.stats import qmc
from scipy.special import eval_genlaguerre
from scipy.optimize import linprog


def sample(grades, K, power, seed):
    n = len(grades)
    samples = qmc.Sobol(2 * n, scramble=True, seed=seed).random_base2(power)
    x = np.sqrt(-np.log1p(-samples[:, :n])) * np.exp(2j * np.pi * samples[:, n:])
    x = x.T
    all_features = []
    degrees = []

    def poly(z, p, q):
        if p < q:
            return poly(z, q, p).conj()
        return (
            (-1) ** q
            * math.sqrt(math.factorial(q) / math.factorial(p))
            * z ** (p - q)
            * eval_genlaguerre(q, p - q, abs(z) ** 2)
        )

    opts = [
        [
            (p, q, (p + q) * g, poly(z, p, q))
            for p in range((2 * K - 1) // g + 1)
            for q in range((2 * K - 1) // g - p + 1)
        ]
        for g, z in zip(grades, x)
    ]
    for inds in itertools.product(*opts):
        dg = sum(v[2] for v in inds)
        ch = sum(v[0] - v[1] for v in inds)
        if dg < 2 * K and ch == 1:
            h = np.array(inds[0][-1], copy=True)
            for v in inds[1:]:
                h *= v[-1]
            all_features.append(h)
            degrees.append((dg - 1) // 2)
    return x, np.array(all_features), np.array(degrees)


def phase(z):
    return z / np.maximum(np.abs(z), 1e-250)


def quadratic(x, H):
    return np.sum(x.conj() * (H @ x), axis=0).real


def twist(x, a, H, ome, eps):
    n = len(x)
    m = quadratic(x, H)
    J = (x[0].conj() * x[1]).imag if n > 1 else abs(x[0]) ** 2
    return phase(a @ x) * np.exp(
        1j * (m + eps[0] * np.sin(ome[0] * J) + eps[1] * np.sin(ome[1] * J))
    )


def block(a, b, d, k):
    return np.bincount(d, weights=(a.conj() * b).real, minlength=k)


def search_region(g, q, seed, train=12, test=15, steps=23, starts=4):
    k = len(q)
    X, A, d = sample(g, k, train, seed)
    T, H, dd = sample(g, k, test, seed + 57)
    X2, A2, d2 = sample(g, k, test, seed + 99)
    hq = q[d]
    rng = np.random.default_rng(seed)
    result = []

    def coeffs(F, psi):
        return F.conj() @ psi / F.shape[1]

    for st in range(starts):
        n = len(g)
        a = rng.normal(size=n) + 1j * rng.normal(size=n)
        C = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
        C = (C + C.T.conj()) * 0.11
        ome = rng.uniform(0.25, 2.4, 2)
        eps = rng.uniform(-0.35, 0.35, 2)
        f = twist(X, a, C, ome, eps) if st else phase(X[0])
        left = right = None
        # First record an asymmetric, fully Hermitian phase response on independent copies.
        bb = a.copy()
        bb[1:] *= -0.9 + 0.3j
        C2 = C.copy()
        C2[0, 0] *= -1.3
        l = coeffs(H, twist(T, a, C, ome, eps))
        r = coeffs(A2, twist(X2, bb, C2, ome[::-1], -eps))
        result.append(block(l, r, d, k))
        for step in range(steps):
            right = hq * coeffs(A, f)
            gphase = phase(right @ A)
            left = hq * coeffs(A, gphase)
            f = phase(left @ A)
        l = coeffs(H, phase(left @ H))
        r = coeffs(A2, phase(right @ A2))
        result.append(block(l, r, d, k))
    return result


def seed_pool():
    import verify_r2 as proof

    cols = []
    for _, row in proof.UPPER_ROWS:
        cols.append(np.array([float((l + h) / 2) for l, h in proof.row_prefix(row, 8)]))
    for rows in proof.GAME_ROWS.values():
        for sign, row in rows:
            cols.append(
                sign
                * np.array([float((l + h) / 2) for l, h in proof.row_prefix(row, 8)])
            )
    # Realized phase kernels of graded linear maps, including the independent pure grades.
    for g in range(1, 8):
        for a in np.linspace(0, np.pi / 2, 36):
            pp = np.zeros(8)
            pp[0] = np.cos(a) ** 2
            pp[g] = -(np.sin(a) ** 2)
            v = np.r_[0, np.convolve(pp, pp)[:7]]
            pw = np.array([1.0])
            out = np.zeros(8)
            h = np.pi / 4
            for j in range(8):
                z = np.convolve(pp, pw)[:8]
                out[: len(z)] += h * z
                pw = np.convolve(pw, v)[:8]
                h *= (2 * j + 1) ** 2 / (4 * (j + 1) * (j + 2))
            cols.append(out)
    return cols


def game_lp(cols, k):
    A = np.asarray(cols)[:, :k]
    A = np.r_[A, -A]
    res = linprog(
        np.r_[np.zeros(k - 1), 1.0],
        A_ub=np.c_[A[:, 1:], -np.ones(len(A))],
        b_ub=-A[:, 0],
        bounds=[(-1, 1)] * (k - 1) + [(0, 1)],
        method="highs",
        options={
            "dual_feasibility_tolerance": 1e-10,
            "primal_feasibility_tolerance": 1e-10,
        },
    )
    assert res.success
    return np.r_[1, res.x[:-1]], 1 / res.x[-1]


def go():
    seed = seed_pool()
    for n in [2, 3, 4, 8]:
        cols = [v[:n] for v in seed]
        k = n
        for it in range(3):
            u, bd = game_lp(cols, k)
            print("finite game", k, it, bd, u, flush=True)
            regions = (
                [(1,), (1, 3), (1, 1), (1, 3, 5), (1, 1, 3)]
                if k <= 4
                else [(1,), (1, 3), (1, 3, 5)]
            )
            for i, reg in enumerate(regions):
                newly = search_region(
                    reg, u, 216 + 557 * i + 3061 * it, 12 if k <= 4 else 13, 15, 28, 4
                )
                cols += newly
                print(
                    "trained+held scores",
                    k,
                    reg,
                    round(max(v @ u for v in newly), 9),
                    flush=True,
                )
        u, bd = game_lp(cols, k)
        print("FINAL", k, bd, u, flush=True)
    for reg in [(1,), (1, 1), (1, 1, 1), (1, 3), (1, 3, 5)]:
        n = search_region(reg, np.array([1.0, -0.74]), 914, 14, 17, 45, 7)
        print("fixed .74", reg, max(v @ np.array([1.0, -0.74]) for v in n), flush=True)


import numpy as np
from scipy.special import i0e, i1e, roots_legendre
from scipy.optimize import minimize_scalar

r, w = roots_legendre(450)
r = (r + 1) * 4.5
w = w * 9 * r * np.exp(-r * r)
h = r * (r * r - 2) / np.sqrt(2)
nu = np.sqrt(np.pi) / 2


def moments(v):
    a = v[0] * r + v[1] * h
    c = abs(v[2])
    if c < 1e-10:
        f = a / np.maximum(abs(a), 1e-150)
        f2 = 0
    else:
        x = 0.5 * (abs(a) / c) ** 2
        y = i0e(x)
        f = nu * a / c * (y + i1e(x))
        f2 = nu * (w @ y) * v[2] / c
    return np.array([w @ (r * f), w @ (h * f), f2])


def find(e, steps=1100):
    q = np.array([1, -e, -e])
    out = []
    for st in [
        [1, 0, 0],
        [1, 0.25j, 0.1],
        [1, 0.3, 0.2],
        [0, 0.1, 1],
        [1, 0.25j, 0],
        [0.01, -0.1j, 1],
    ]:
        g = np.array(st, complex)
        for i in range(steps):
            f = q * moments(g)
            gn = q * moments(f)
            if np.linalg.norm(g - gn) < 2e-14:
                break
            g = gn
        a, b = moments(f), moments(g)
        co = (a.conj() * b).real
        co = np.array([co[0], sum(co[1:])])
        out.append(
            (
                co @ np.array([1, -e]),
                f / f[0] if abs(f[0]) > 1e-15 else f,
                g / g[0] if abs(g[0]) > 1e-15 else g,
                co,
            )
        )
    return sorted(out, key=lambda a: a[0], reverse=True)


def two_term():
    for e in [0.735, 0.74, 0.745, 0.75, 0.755, 0.76, 0.765]:
        out = find(e)
        print("Two-term scalar maximization", e, out[0][0], 1 / out[0][0], flush=True)
    opt = minimize_scalar(
        lambda e: find(e)[0][0],
        bounds=(0.735, 0.765),
        method="bounded",
        options={"xatol": 3e-7},
    )
    print("Restricted two-term optimum", opt.x, 1 / opt.fun, flush=True)


def tilt_pool():
    """Direct small complex covariance inverses for full Hermitian and Fourier tilts."""
    from scipy.special import hyp2f1
    from collections import defaultdict

    rng = np.random.default_rng(20261204)
    s = 0.47 * np.exp(2j * np.pi * np.arange(48) / 48)
    t = np.sqrt(s)

    def invhaag(t):
        y = 0.711789806684997 * t
        v = y / (np.pi / 4)
        for _ in range(9):
            h = hyp2f1(0.5, 0.5, 2, v * v)
            hp = hyp2f1(1.5, 1.5, 3, v * v)
            v -= (np.pi / 4 * v * h - y) / (np.pi / 4 * (h + v * v * hp / 4))
        return v

    def cross(covdiag, l, r, A, B):
        n = len(l)
        I = np.eye(2 * n)
        sigma = np.broadcast_to(I, (len(t), 2 * n, 2 * n)).copy().astype(complex)
        ids = np.arange(n)
        sigma[:, ids, ids + n] = covdiag
        sigma[:, ids + n, ids] = covdiag
        Q = np.zeros((2 * n, 2 * n), complex)
        Q[:n, :n] = 1j * A
        Q[n:, n:] = -1j * B
        d = I - sigma @ Q
        C = np.linalg.solve(d, sigma)
        det = np.linalg.det(d)
        bil = lambda a, M, b: np.einsum("i,tij,j->t", a, M, b.conj())
        al = bil(l, C[:, :n, :n], l)
        be = bil(r, C[:, n:, n:], r)
        xi = bil(l, C[:, :n, n:], r)
        eta = bil(r, C[:, n:, :n], l)
        return (
            np.pi
            / 4
            * xi
            / (t * det * np.sqrt(al) * np.sqrt(be))
            * hyp2f1(0.5, 0.5, 2, xi * eta / (al * be))
        )

    def realcoeff(val):
        return (np.fft.fft(val).real / len(s))[:8] / 0.47 ** np.arange(8)

    base = seed_pool()
    u, baseline = game_lp(base, 8)

    def results(label, rows):
        best = max(abs(row @ u) for row in rows)
        _, bd = game_lp(base + rows, 8)
        print(
            label,
            len(rows),
            "best score against initial game",
            best,
            "combined finite-pool reciprocal",
            bd,
            flush=True,
        )

    for dim in [2, 3]:
        cols = []
        for i in range(500):
            pars = lambda: (lambda h: (h + h.T.conj()) / 2)(
                (rng.normal(size=(dim, dim)) + 1j * rng.normal(size=(dim, dim)))
                * 10 ** rng.uniform(-3, -0.25)
            )
            A = pars()
            B = pars()
            a = rng.uniform(0.12, 0.55)
            l = np.r_[
                np.cos(a), np.sin(a), ([rng.uniform(-0.2, 0.2)] if dim == 3 else [])
            ]
            r = l.copy()
            r[1:] *= -1
            r += rng.normal(0, 0.01, dim)
            l /= np.linalg.norm(l)
            r /= np.linalg.norm(r)
            diag = np.stack([t, t * s, *([t * s**2] if dim == 3 else [])], axis=1)
            cols.append(realcoeff(cross(diag, l, r, A, B)))
        results(f"Independent full Hermitian C^{dim}", cols)
    cols = []
    spirals = []
    J = np.array([[0, -1j], [1j, 0]])
    diag = np.stack([t, t * s], axis=1)
    for i in range(75):
        a = rng.uniform(0.28, 0.34)
        b = -a + rng.normal(0, 0.004)
        l = np.array([np.cos(a), np.sin(a)])
        r = np.array([np.cos(b), np.sin(b)])
        k, m = rng.normal(-0.002, 0.005, 2)
        f1, f2 = rng.uniform(0.3, 2.4, 2)
        e1, e2 = rng.uniform(-0.025, 0.025, 2)
        # Bounded physical polynomial 1+i h-h^2/2 where h is a sum of two sines.
        sinpoly = {(1, 0): e1 / 2, (-1, 0): -e1 / 2, (0, 1): e2 / 2, (0, -1): -e2 / 2}
        P = defaultdict(float, {(0, 0): 1.0})
        for key, x in sinpoly.items():
            P[key] += x
        for (i1, i2), x in sinpoly.items():
            for (j1, j2), y in sinpoly.items():
                P[i1 + j1, i2 + j2] += x * y / 2
        total = 0
        for (i1, i2), x in P.items():
            for (j1, j2), y in P.items():
                total += (
                    x
                    * y
                    * cross(
                        diag,
                        l,
                        r,
                        (k + i1 * f1 + i2 * f2) * J,
                        -(m + j1 * f1 + j2 * f2) * J,
                    )
                )
        cols.append(realcoeff(total / (1 + (abs(e1) + abs(e2)) ** 4 / 4)))
        diag2 = np.stack([invhaag(t), t * s], axis=1)
        spirals.append(realcoeff(cross(diag2, l, r, k * J, -m * J)))
    results("Two-frequency bounded modulations", cols)
    results("Haagerup inverse in the first coordinate", spirals)


def upper_search():
    """Finite Taylor-column search about the certified radial-mixture witness."""
    from scipy.special import hyp2f1
    from scipy.optimize import minimize
    from fractions import Fraction
    import verify_r2 as proof

    n = 80
    size = 256
    s = 0.92 * np.exp(2j * np.pi * np.arange(size // 2 + 1) / size)

    def series(row):
        dirs, gate, rate, g = row
        sphere = lambda a, b: np.array(
            [np.cos(a) * np.cos(b), np.sin(a) * np.cos(b), np.sin(b)]
        )
        C = sphere(*gate)
        grades = np.array([s**j for j in g])
        J = np.array([1, -1, -1])
        F = C * J
        ndeg = len(dirs) - 1
        terms = [
            (
                sphere(*a),
                h * rate,
                (-1) ** (h - i) * math.comb(ndeg, i) * math.comb(ndeg - i, h - i),
            )
            for i, a in enumerate(dirs)
            for h in range(i, ndeg + 1)
        ]
        response = 0
        for i, (l, p, wl) in enumerate(terms):
            for k, (b, q, wr) in enumerate(terms[: i + 1]):
                r = b * J
                m = (l * r) @ grades
                nc = (C * F) @ grades
                u = (l * F) @ grades
                v = (C * r) @ grades
                j = l @ C
                h = r @ F
                D = (1 + p) * (1 + q) - p * q * s * nc * nc
                A = (
                    D
                    - p * (1 + q) * j * j
                    + 2 * p * q * j * s * nc * u
                    - q * (1 + p) * s * u * u
                )
                B = (
                    D
                    - q * (1 + p) * h * h
                    + 2 * p * q * h * s * nc * v
                    - p * (1 + q) * s * v * v
                )
                U = (
                    m * D
                    - p * (1 + q) * j * v
                    + p * q * j * nc * h
                    + p * q * s * u * nc * v
                    - q * (1 + p) * u * h
                )
                response += (
                    wl
                    * wr
                    * (1 if i == k else 2)
                    * np.pi
                    / 4
                    * U
                    / (D * np.sqrt(A) * np.sqrt(B))
                    * hyp2f1(0.5, 0.5, 2, s * U * U / (A * B))
                )
        return np.fft.irfft(response.conj(), n=size)[:n] / 0.92 ** np.arange(n)

    def unpack(row):
        a, g, d, grades = row
        vals = lambda v: [2 * np.arctan(float(Fraction(x))) for x in v]
        return [list(map(vals, a)), vals(g), float(Fraction(d)), grades]

    atoms = [unpack(r) for _, r in proof.UPPER_ROWS]
    cols = [series(r) for r in atoms]
    for _ in range(3):
        A = np.array(cols)
        opt = linprog(
            np.r_[np.zeros(n - 1), 1.0],
            A_ub=np.c_[A[:, 1:], -np.ones(len(A))],
            b_ub=-A[:, 0],
            bounds=[(-1, 1)] * (n - 1) + [(0, 1)],
            method="highs",
            options={
                "dual_feasibility_tolerance": 1e-10,
                "primal_feasibility_tolerance": 1e-10,
            },
        )
        assert opt.success
        print(
            "Numerical 80-coefficient mixture reciprocal",
            1 / opt.x[-1],
            len(cols),
            "rows",
            flush=True,
        )
        u = np.r_[1, opt.x[:-1]]
        for deg in (1, 2, 4):

            def row(x):
                return [[(a, 0) for a in x[:-2]], (x[-2], 0), x[-1], [0, 1, 0]]

            st = [*np.linspace(0.302, 0.312, deg + 1), -0.06, 1.05]
            op = minimize(
                lambda x: -series(row(x)) @ u,
                st,
                method="L-BFGS-B",
                bounds=[(0.24, 0.38)] * (deg + 1) + [(-0.5, 0.5), (0.1, 2.2)],
                options={"maxiter": 45, "ftol": 3e-13},
            )
            cols.append(series(row(op.x)))


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "mode",
        choices=["games", "two-term", "tilts", "upper"],
        nargs="?",
        default="games",
    )
    mode = ap.parse_args().mode
    if mode == "games":
        go()
    elif mode == "two-term":
        two_term()
    elif mode == "upper":
        upper_search()
    else:
        tilt_pool()
