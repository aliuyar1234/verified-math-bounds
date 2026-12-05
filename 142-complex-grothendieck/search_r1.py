"""Reproducible, restricted Gaussian best responses; outputs are numerical."""

import numpy as np
from scipy.special import eval_genlaguerre, roots_legendre, gammaln
from scipy.optimize import linprog
from math import sqrt, pi
from fractions import Fraction
from scipy.signal import lfilter
from scipy.optimize import minimize
import verify_r1 as cert

N = 58
D = 9
h = [pi / 4]
for j in range(1, N):
    h.append(h[-1] * (j - 0.5) ** 2 / (j * (j + 1)))
h = np.array(h)


def pad(p):
    return np.pad(p, (0, N - len(p)))[:N]


def cov(x, y):
    return np.convolve(x, y)[:N]


def yshift(x):
    return np.r_[0, x[:-1]]


def kernel(z):
    a, k = z[:2]
    q = pad(z[2:])
    c, s = np.cos(a), np.sin(a)
    k2 = k * k
    one = pad([1])
    xx = np.r_[0, 1, np.zeros(N - 2)]
    q2 = cov(q, q)
    yy = yshift(q2)
    xy = yshift(q)
    A = one + k2 * (one - c * c * xx - s * s * yy)
    det = (1 + 2 * k2) * one + 2 * k2 * xy + k2 * k2 * cov(one - xx, one - yy)
    sym = (
        (c * c + k2 * s * s) * one
        - (s * s + k2 * c * c) * q
        + k2 * yshift(c * c * q - s * s * q2)
    )
    skew = -2 * k * c * s * (one + q)
    iv = lfilter([1], A, one)
    u = cov(iv, sym + skew)
    v = cov(iv, sym - skew)
    arg = yshift(cov(u, v))
    val = h[-1:]
    for j in reversed(range(N - 1)):
        val = cov(val, arg)
        val[0] += h[j]
    return lfilter([1], det, cov(val, u))


twist_kernel = kernel


def basis_for(n, K, res):
    # z_1 contributes the charge; rotations of the remaining n-1 coordinates
    # leave their squared length, which has Gamma(n-1,1) law.
    x, w = roots_legendre(res)
    r = (x + 1) * 4.8
    wr = w * 9.6 * r * np.exp(-r * r)
    if n == 1:
        s = np.array([0])
        ws = np.array([1.0])
    else:
        z, ww = roots_legendre(res // 2)
        sr = (z + 1) * 5.5
        s = sr**2
        ws = ww * 11 * sr * np.exp(-s + (n - 2) * np.log(s) - gammaln(n - 1))
    fs = []
    degs = []
    for d in range(K):
        for j in range((d + 1) if n > 1 else 1):
            i = d - j
            A = r * eval_genlaguerre(i, 1, r * r) / sqrt(i + 1)
            B = (
                eval_genlaguerre(j, n - 2, s)
                * np.exp(0.5 * (gammaln(j + 1) + gammaln(n - 1) - gammaln(n - 1 + j)))
                if n > 1
                else np.ones(1)
            )
            fs.append((A[:, None] * B).ravel())
            degs.append(d)
    f = np.array(fs)
    return f, f * (wr[:, None] * ws).ravel(), np.array(degs)


def response(gr, q, rng, starts=5, steps=40):
    F, C, d = gr
    mask = d < len(q)
    F = F[mask]
    C = C[mask]
    d = d[mask]
    val = -np.inf
    best = None
    for i in range(starts):
        g = (
            np.ones(F.shape[1], complex)
            if i == 0
            else (rng.normal(size=len(d)) + 1j * rng.normal(size=len(d))) @ F
        )
        for j in range(steps):
            A = q[d] * (C @ g)
            f = A @ F
            f /= np.maximum(abs(f), 1e-250)
            H = q[d] * (C @ f)
            g = H @ F
            g /= np.maximum(abs(g), 1e-250)
        cc = np.bincount(d, weights=((C @ f) * np.conj(C @ g)).real, minlength=len(q))
        if cc @ q > val:
            val = cc @ q
            best = cc
    return val, best


def tensor_pool(k, rng, rows):
    cols = []
    # Include the actual rounding kernels and a grid of graded linear and
    # quadratic-twist responses. Gram features arise by tensor lifts.
    cert.COUNT = k
    h0 = cert.h_coeffs()
    for row in rows:
        eps = Fraction(row.get("eps", "0"))
        fr = Fraction(row.get("frequency", "0"))
        pol = [eps**2 / 8, -eps / 2, 1 - eps**2 / 4, eps / 2, eps**2 / 8]
        out = np.zeros(k)
        for i, u in enumerate(pol):
            for j, v in enumerate(pol):
                if not u * v:
                    continue
                cr = dict(
                    row,
                    k=str(Fraction(row["k"]) + (i - 2) * fr),
                    l=str(Fraction(row["l"]) + (j - 2) * fr),
                )
                val = cert.coefficients(cr, h0)
                c = np.array([v / cert.SCALE for v in val.a])
                out[: len(c)] += float(u * v / (1 + eps**4 / 4)) * c
        cols.append(out)
    for grade in range(1, min(D, k + 1)):
        for a in np.linspace(0, pi / 2, 36):
            for b in [-0.05, 0, 0.05]:
                z = np.zeros(D + 2)
                z[:2] = [a, b]
                z[2 + grade] = 1
                cols.append(twist_kernel(z)[:k])
    return cols


def best_graded(q):
    k = len(q)
    res = []
    for gr in range(1, min(k + 1, D)):
        for a in [0.31, 0.85, 1.35]:

            def at(x):
                z = np.zeros(D + 2)
                z[:2] = x
                z[2 + gr] = 1
                return twist_kernel(z)[:k]

            opt = minimize(
                lambda x: -at(x) @ q,
                [a, -0.012],
                method="Nelder-Mead",
                options={"maxiter": 80, "xatol": 1e-6, "fatol": 5e-10},
            )
            res.append(at(opt.x))
    return max(res, key=lambda v: v @ q)


def dual(cols):
    A = np.array(cols)
    k = A.shape[1]
    result = linprog(
        np.r_[np.zeros(k - 1), 1.0],
        A_ub=np.c_[A[:, 1:], -np.ones(len(A))],
        b_ub=-A[:, 0],
        bounds=[(-1, 1)] * (k - 1) + [(0, 1)],
        method="highs",
    )
    assert result.success
    return np.r_[1, result.x[:-1]], result.x[-1]


def angular_pool(k, n, rng):
    if n == 1:
        return []
    cert.COUNT = k
    hs = cert.h_coeffs()
    result = []
    for j in range(90):
        a, b = rng.uniform(-1.0, 1.0, size=2)
        t, u = rng.uniform(-0.45, 0.45, size=2)
        row = dict(a=str(a), b=str(b), k=str(t), l=str(u), q=["1"])
        z = cert.coefficients(row, hs)
        vec = np.zeros(k)
        vec[: len(z.a)] = [v / cert.SCALE for v in z.a]
        if n > 2:
            x, y = rng.uniform(-0.25, 0.25, size=2)
            A = (1 - 1j * x) * (1 - 1j * y)
            spec = np.array([A ** (-(n - 2))], complex)
            for i in range(1, k):
                spec = np.append(spec, spec[-1] * (-(n - 3 + i) / i) * x * y / A)
            vec = np.convolve(vec, spec)[:k]
        result.append(vec)
    return result


def main():
    global N, h
    N = 12
    h = h[:N]
    rng = np.random.default_rng(42)
    ns = [1, 2, 3, 5, 10]
    kmax = 8
    gs = {n: basis_for(n, kmax, 70) for n in ns}
    rows = cert.WITNESS
    angels = {n: angular_pool(kmax, n, rng) for n in ns}
    for k in [2, 3, 4, 5]:
        q = np.r_[1, -0.74, [-0.3] * (k - 2)]
        print(
            "fixed",
            k,
            *(
                round(
                    max(
                        [response(gs[n], q, rng, 5, 40)[0]]
                        + [abs(v[:k] @ q) for v in angels[n]]
                    ),
                    8,
                )
                for n in ns
            ),
            flush=True,
        )
    for k in [2, 3, 4, 5, 8]:
        pool = tensor_pool(k, rng, rows)
        pool += [-v for v in pool]
        # Include the one-variable ordinary phase and a targeted sequence
        # of best responses. Same finite pool LP has exact numerical duality.
        for it in range(45):
            q, val = dual(pool)
            upp = val
            for n in ns:
                if angels[n]:
                    cc = max((v[:k] for v in angels[n]), key=lambda v: abs(v @ q))
                    aligned = (cc * np.exp(-1j * np.angle(cc @ q))).real
                    if aligned @ q > val:
                        pool.extend([aligned, -aligned])
                        upp = max(upp, aligned @ q)
            for n in [1, 2, 5] if it % 6 == 0 else [1]:
                v, cc = response(gs[n], q, rng, 4, 60)
                upp = max(upp, v)
                pool.extend([cc, -cc])
            if it % 4 == 0 or upp < val + 2e-6:
                cc = best_graded(q)
                pool.extend([cc, -cc])
                upp = max(upp, cc @ q)
            if it > 5 and upp < val + 2e-6:
                break
        q, val = dual(pool)
        held = max(response(gs[n], q, rng, 8, 90)[0] for n in ns)
        print(
            "restricted",
            k,
            "v",
            val,
            "reciprocal",
            1 / val,
            "held_response",
            held,
            "q",
            q,
            flush=True,
        )


if __name__ == "__main__":
    main()
