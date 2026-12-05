"""Reproduce the upper-bound column search from eight quadratic-phase seed rows."""

import argparse
import json
from pathlib import Path
from fractions import Fraction
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog
from scipy.signal import lfilter
from search_r1 import N, D, h, cov, yshift, kernel

ORDER = 2
SEED = [
    {
        "w": 9906742597748,
        "a": "15717803971/100000000000",
        "b": "-15717803971/100000000000",
        "k": "-66570029/20000000000",
        "l": "-66570029/20000000000",
        "q": ["0", "1"],
    },
    {
        "w": 68595560124,
        "a": "15311084551/100000000000",
        "b": "-15311084551/100000000000",
        "k": "-753564687/25000000000",
        "l": "-753564687/25000000000",
        "q": ["0", "0", "0", "1"],
    },
    {
        "w": 11188691040,
        "a": "11074122083/25000000000",
        "b": "-11074122083/25000000000",
        "k": "-264268367/50000000000",
        "l": "-264268367/50000000000",
        "q": [
            "0",
            "482103446337/500000000000",
            "0",
            "0",
            "0",
            "1431724293/40000000000",
        ],
    },
    {
        "w": 4400845095,
        "a": "59879096221/100000000000",
        "b": "-59879096221/100000000000",
        "k": "-95235783/50000000000",
        "l": "-95235783/50000000000",
        "q": ["0", "1"],
    },
    {
        "w": 8226490321,
        "a": "38923851483/50000000000",
        "b": "-38923851483/50000000000",
        "k": "-686053/4000000000",
        "l": "-686053/4000000000",
        "q": ["0", "227192987461/250000000000", "0", "18245610031/200000000000"],
    },
    {
        "w": 100000,
        "a": "14629385731/100000000000",
        "b": "-14629385731/100000000000",
        "k": "-132586089/6250000000",
        "l": "-132586089/6250000000",
        "q": [
            "0",
            "299107123981/1000000000000",
            "0",
            "5137277883/500000000000",
            "223370321/100000000000",
            "342158368889/500000000000",
            "546409629/200000000000",
            "0",
            "1335831117/1000000000000",
        ],
    },
    {
        "w": 734502853,
        "a": "8275833/100000000000",
        "b": "-8275833/100000000000",
        "k": "-9486309/100000000000",
        "l": "-9486309/100000000000",
        "q": [
            "3415063311/200000000000",
            "80340310657/250000000000",
            "4098327463/1000000000000",
            "602140307831/1000000000000",
            "25057841769/1000000000000",
            "317089/7812500000",
            "70444863/125000000000",
            "0",
            "5932563491/200000000000",
        ],
    },
    {
        "w": 111212819,
        "a": "-45297/100000000000",
        "b": "45297/100000000000",
        "k": "21113/50000000000",
        "l": "21113/50000000000",
        "q": [
            "10202278129/1000000000000",
            "1049571797/20000000000",
            "7012323431/1000000000000",
            "616063287129/1000000000000",
            "2327382879/50000000000",
            "184011636183/1000000000000",
            "60279/1000000000000",
            "60279/1000000000000",
            "83684107137/1000000000000",
        ],
    },
]


def invsqrt_sparse(a):
    r = np.zeros(N)
    r[0] = 1 / np.sqrt(a[0])
    supp = np.where(a[1:] != 0)[0] + 1
    for j in range(1, N):
        ii = supp[supp <= j]
        r[j] = np.dot((0.5 * ii - j) * a[ii], r[j - ii]) / (j * a[0])
    return r


@lru_cache(maxsize=6000)
def root(a, g, k):
    c, s = np.cos(a), np.sin(a)
    A = np.zeros(N)
    A[0] = 1 + k * k
    A[1] = -k * k * c * c
    A[2 * g + 1] = -k * k * s * s
    return invsqrt_sparse(A)


def cross(a, g, k, l):
    c, s = np.cos(a), np.sin(a)
    # This evaluated pair is symmetric in k and l for b=-a.
    kl = k * l
    dd = np.zeros(N)
    dd[0] = (1 + k * k) * (1 + l * l)
    dd[g + 1] += 2 * kl
    dd[1] -= kl**2
    dd[2 * g + 1] -= kl**2
    dd[2 * g + 2] += kl**2
    sym = np.zeros(N)
    sym[0] = c * c + kl * s * s
    sym[g] = -(s * s + kl * c * c)
    sym[g + 1] += kl * c * c
    sym[2 * g + 1] -= kl * s * s
    skew = np.zeros(N)
    skew[0] = skew[g] = -c * s * (k + l)
    iv = cov(root(a, g, k), root(a, g, l))
    num = cov(iv, sym + skew)
    rev = cov(iv, sym - skew)
    arg = yshift(cov(num, rev))
    val = h[-1:]
    for j in reversed(range(N - 1)):
        val = cov(val, arg)
        val[0] += h[j]
    return lfilter([1], dd, cov(num, val))


def family(a, g, k, frequency):
    pol = (
        np.array(
            [[0, 0, 0.125], [0, -0.5, 0], [1, 0, -0.25], [0, 0.5, 0], [0, 0, 0.125]]
        )
        if ORDER == 2
        else np.array([[0, -0.5], [1, 0], [0, 0.5]])
    )
    arr = np.zeros((2 * ORDER + 1, N))
    for j in range(len(pol)):
        for i in range(j + 1):
            v = cross(a, g, k + (i - ORDER) * frequency, k + (j - ORDER) * frequency)
            weights = np.convolve(pol[i], pol[j]) * (1 if i == j else 2)
            arr += weights[:, None] * v
    return arr


def atom(z):
    p = np.zeros(D + 2)
    p[:2] = [2 * np.arctan(float(Fraction(z["a"]))), float(Fraction(z["k"]))]
    for j, v in enumerate(z["q"]):
        p[j + 2] = float(Fraction(v))
    return kernel(p)


def calc_lp(cols):
    A = np.array(cols)
    m = len(A)
    L = N - 1
    # Dual formulation. Every mixture column is a constraint; the last dual prices are its probabilities.
    res = linprog(
        np.r_[np.zeros(L), 1],
        A_ub=np.c_[A[:, 1:], -np.ones(m)],
        b_ub=-A[:, 0],
        bounds=[(-1, 1)] * L + [(0.70, 0.73)],
        method="highs",
        options={
            "dual_feasibility_tolerance": 1e-10,
            "primal_feasibility_tolerance": 1e-10,
        },
    )
    assert res.success, res.message
    w = np.maximum(0, -res.ineqlin.marginals)
    w /= sum(w)
    ks = w @ A
    return np.r_[1, res.x[:-1]], w, ks[0] - sum(abs(ks[1:]))


def go(output=None):
    initial = SEED
    cols = [atom(x) for x in initial]
    items = [("original", x) for x in initial]
    rng = np.random.default_rng(42)
    for it in range(7):
        if it == 0:
            centers = [
                (0.312, 1, -0.0028),
                (0.30, 3, -0.033),
                (0.86, 1, -0.0025),
                (1.2, 1, 0.001),
                (0.31, 5, -0.03),
                (1.49, 1, 0.04),
            ]
        else:
            centers = [
                (r[1], r[2], r[3])
                for w, r in zip(ws, items)
                if w > 3e-4 and r[0] == "sine"
            ]
            centers = list(dict.fromkeys(centers))[:8] + [
                (0.312, 1, -0.0028),
                (0.30, 3, -0.033),
            ]
        for a, g, k in centers:
            for j in range(3 if it == 0 else 2):
                aa = a if j == 0 else a + rng.normal() * max(0.0003, 0.012 / (it + 1))
                kk = k if j == 0 else k + rng.normal() * max(0.0003, 0.013 / (it + 1))
                for fr in [0.4, 0.8, 1.3, 1.8, 2.4]:
                    H = family(aa, g, kk, fr)
                    for ep in [
                        -0.12,
                        -0.06,
                        -0.035,
                        -0.02,
                        -0.01,
                        -0.005,
                        0,
                        0.005,
                        0.01,
                        0.02,
                        0.035,
                        0.06,
                        0.12,
                    ]:
                        kappa = np.polynomial.polynomial.polyval(ep, H) / (
                            1 + (ep**4 / 4 if ORDER == 2 else ep**2)
                        )
                        cols.append(kappa)
                        items.append(("sine", aa, g, kk, fr, ep, ORDER))
        dual, ws, value = calc_lp(cols)
        print(
            it,
            1 / value,
            "w-sine",
            sum(w for w, x in zip(ws, items) if x[0] == "sine" and x[5] != 0),
            "support",
            sum(ws > 1e-9),
            flush=True,
        )
        chosen = [(w, it) for w, it in zip(ws, items) if w > 1e-10]
        if output is not None:
            output.write_text(json.dumps(chosen, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--output", type=Path, help="Optional file for the numerical candidate"
    )
    go(parser.parse_args().output)
