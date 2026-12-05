"""Recover the positive quadratic remainder of a pinned source matrix."""

from fractions import Fraction as F
from r1_record import source as source
from r2_algebra import require


def capture(src, v4, index):
    leaf = src["leaves"][index]
    capture = []

    def remember(M, S, label):
        capture.append((M, S))
        # Assembly only. A complete independent replay validates every inherited matrix.
        return "assembled", "0.0000000"

    old = v4.v3.exact_int_prove_pd
    try:
        v4.v3.exact_int_prove_pd = remember
        rec = v4.v3.verify_leaf_pure_h(
            v4._strip_v4_keys(leaf),
            leaf_idx=index,
            pi_bounds=v4.v3.compute_certified_pi_bounds(),
        )
    finally:
        v4.v3.exact_int_prove_pd = old
    mat, scale = capture[0]
    return leaf, rec, mat, scale


def schur(mat, scale):
    # Integer numerator of one fourth of the Schur complement of the first two rows.
    a, b, c = mat[0][0], mat[0][1], mat[1][1]
    det = a * c - b * b
    require(a > 0 and det > 0, "source leading block")
    x = mat[0][2:]
    y = mat[1][2:]
    u = [c * v - b * w for v, w in zip(x, y)]
    v = [a * w - b * z for z, w in zip(x, y)]
    A = [
        [det * q - u[i] * x[j] - v[i] * y[j] for j, q in enumerate(row[2:])]
        for i, row in enumerate(mat[2:])
    ]
    return A, 4 * det * scale


def baseline(leaf, rec, lo, hi):
    n = leaf["n"]
    mu = list(map(F, leaf["mu"]))
    N = sum(max(0, t) * (F(1, 2) if i in (0, 2 * n) else 1) for i, t in enumerate(mu))
    al, be = F(leaf["alpha"]), F(leaf["beta"])
    f = lambda h: -al * h * h + be * h
    base = (
        N * rec["cert_exact_fr"]
        + (min(f(lo), f(hi)) - min(f(F(leaf["h_lo"])), f(F(leaf["h_hi"])))) / 4
    )
    return base
