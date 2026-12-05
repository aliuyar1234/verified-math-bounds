# /// script
# requires-python = ">=3.11"
# dependencies = ["cvxopt==1.3.3","numpy==2.5.5","scipy==1.18.1","threadpoolctl==3.8.0"]
# ///
"""Numerical joint SDP diagnostics (the exact verifier does not import this module)."""

import argparse, json, os
from time import monotonic

for key in ("VECLIB_MAXIMUM_THREADS", "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"
import numpy as np
from cvxopt import matrix, spmatrix, dsdp
from threadpoolctl import threadpool_limits


def model(n, mode, cbox=(0, 1), hmax=0.000375, cutrows=(), zbox=(0, 1)):
    # Orthogonal basis of the balanced spin subspace. Diagnostic only.
    from scipy.linalg import helmert

    full = n + 1
    B = helmert(full, full=False).T
    if "X" in mode:
        from scipy.linalg import null_space

        count = int(os.getenv("R2_MODES", 8))
        freqs = np.sin(
            2 * np.pi * np.outer(np.arange(1, count + 1), np.arange(full)) / n
        )
        B = B @ null_space(freqs @ B)
    if "E" in mode:
        from scipy.linalg import orth

        B = orth((B + B[::-1]) / 2)
    c = np.ones(full)
    c[[0, -1]] = 0.5
    e = np.zeros(full)
    e[0] = -1
    e[-1] = 1
    caps = c * c + e * e / 12
    dim = B.shape[1] + 1
    one = np.zeros((dim, dim))
    one[0, 0] = 1

    def lift(A=None, b=None, k=0):
        out = k * one
        if A is not None:
            out[1:, 1:] = B.T @ A @ B
        if b is not None:
            out[0, 1:] = out[1:, 0] = B.T @ b / 2
        return out

    def scalar(a):
        u = np.r_[0, B.T @ a]
        return np.outer(u, u)

    S = []
    for j in range(full):
        ix = np.arange(full - j)
        A = np.zeros((full, full))
        A[ix, ix + j] += 0.5
        A[ix + j, ix] += 0.5
        K = sum(c[ix] * c[ix + j] + e[ix] * e[ix + j] / 12)
        S.append(lift(-A, k=K) / (2 * n))
    anchor = n // 4
    rows = []
    names = []

    def add(name, row):
        names.append(name)
        rows.append(row)

    for j in range(full):
        if j != anchor:
            add(
                ("cap", j),
                (one / 2 if j == n else one) * 0
                + S[anchor] * (0.5 if j == n else 1)
                - S[j],
            )
    # End lag cap has half the hat area. Nonnegative weights use weighted normalization.
    for j in range(full):
        add(("pos", j), S[j])
    for i in range(full):
        add(("diag", i), caps[i] * one - scalar(np.eye(full)[i]))
    a = -2 * (2 * np.arange(full) + 1 - n) / n**2
    wrap = np.eye(full)
    wrap[0, -1] = wrap[-1, 0] = 1
    Z = one - lift(wrap) / n
    lo, hi = zbox
    if "v" in mode:
        add(
            ("v",),
            n
            * (
                (hmax * hmax - lo * hi / (3 * n * n)) * one
                + (lo + hi) * Z / (3 * n * n)
                - scalar(a)
            ),
        )
        if lo > 0:
            add(("zlo",), Z - lo * one)
        if hi < 1:
            add(("zhi",), hi * one - Z)
    else:
        add(("v0",), n * (hmax * hmax * one + 4 / (np.pi * n) ** 2 * Z - scalar(a)))
    if "s" in mode:
        for j in range(1, min(n, 32) + 1):
            add(("s", j), 3 * S[0] - S[j] / j)
    if "t" in mode:
        for j in range(1, 7):
            for k in range(j, min(n - j, 18) + 1):
                add(("t", j, k), S[j] + S[k] - S[j + k])
    if "I" in mode:
        from r2_odd import ramp

        for j in range((n - 1) // 2 + 1):
            q = np.array(ramp(n, j, 1), dtype=float)
            add(("ideal", j), one / 3 - scalar(q))
    if "O" in mode:
        from r2_odd import envelope, bound, ramp
        from r2_rebase import capture, source, F

        src, v4 = source()
        leaf, rec, _, _ = capture(src, v4, 0)
        U = F(os.getenv("R2_CAP", ".380675"))
        budget, ww = envelope(leaf, rec, U, F(str(hmax)))
        for k in (1, 2, 4, 8):
            for j in range(1, n // 2 - k + 1, max(1, k // 2)):
                limit = bound(n, j, k, budget, ww)
                if limit is not None and limit < 12:
                    q = np.array(ramp(n, j, k), dtype=float)
                    add(("odd", j, k), float(limit) * one - scalar(q))
    if "e" in mode:
        from math import comb

        W = np.zeros((n, full))
        W[:, 0:n] = np.eye(n)
        W[0, n] = 1
        energy = np.zeros((full, full))
        for order in range(13):
            energy += (
                2 / ((order + 1) ** 2 * comb(2 * order + 2, order + 1)) * (W.T @ W)
            )
            W = np.roll(W, -1, axis=0) - W
        add(("energy", 12), one - lift(energy) / n)
    if "p" in mode:
        for a in [0.03125, 0.0625, 0.125, 0.25, 0.5, 1, 2, 4, 8, 16]:
            H = (1 + a) / (1 + 2 * a)
            add(("hatcap", a, H), S[anchor] * H - S[1] + a * S[0])
    if "a" in mode:
        U = 0.38086
        eps = 5 / (6 * n)
        for j in range(1, (n + 1) // 2 + 1):
            v = np.zeros(full)
            v[:j] += 1
            v[j] += 0.5
            v[n - j + 1 :] -= 1
            v[n - j] -= 0.5
            v /= 2 * n
            add(
                ("anti", j),
                (U / 2 + 2 * eps) * (U * one - S[j]) + eps**2 * one - scalar(v),
            )
            if n - j != j:
                add(
                    ("anti", n - j),
                    (U / 2 + 2 * eps) * (U * one - S[n - j]) + eps**2 * one - scalar(v),
                )
    if "c" in mode:
        a = -np.cos(2 * np.pi * np.arange(full) / n) / n
        a = np.rint(a * 10**10) / 10**10
        C = lift(b=a)
        lo, hi = cbox
        radius = np.abs(np.diff(a)).sum() / 2
        add(("clo",), C - lo * one)
        add(("chi",), hi * one - C)
        add(("cvar",), (lo + hi) * C + (radius**2 / 3 - lo * hi) * one - scalar(a))
        if "r" in mode:
            for i in range(full):
                v = np.eye(full)[i]
                P = lift((np.outer(a, v) + np.outer(v, a)) / 2)
                for sg in (-1, 1):
                    add(
                        ("rc", i, sg, 0),
                        C + (radius - lo) * one + sg * (P + (radius - lo) * lift(b=v)),
                    )
                    add(
                        ("rc", i, sg, 1),
                        (hi + radius) * one - C + sg * ((hi + radius) * lift(b=v) - P),
                    )
    for cut in cutrows:
        if cut[0] == "cell":
            from itertools import combinations_with_replacement

            _, ids, m, b, c = cut
            A = np.zeros((full, full))
            for (i, j), w in zip(combinations_with_replacement(ids, 2), b):
                if i == j:
                    A[i, i] = w
                else:
                    A[i, j] = A[j, i] = w / 2
            factor = max(abs(w) for w in b)
            add(cut, lift(-A, k=c / m**3) / factor)
            continue
        if cut[0] == "local":
            _, i, j, k, sg = cut
            A = np.zeros((full, full))
            ix = np.arange(i, j + 1)
            if k == -1:
                A[ix, ix] -= 6
                v = np.eye(full)[i] - np.eye(full)[j]
                A -= np.outer(v, v)
                add(cut, lift(A, k=6 * len(ix)))
            else:
                A[ix, ix] -= 3
                A[i, i] -= 0.5
                A[j, j] -= 0.5
                v = np.eye(full)[i] - np.eye(full)[j]
                w = np.eye(full)[k]
                A -= sg * (np.outer(v, w) + np.outer(w, v)) / 2
                add(cut, lift(A, k=3 * len(ix) + 1))
            continue
        if cut[0] == "rlt":
            _, i, j, sg, sh = cut
            ei, ej = np.eye(full)[[i, j]]
            add(
                cut,
                lift(
                    sg * sh * (np.outer(ei, ej) + np.outer(ej, ei)) / 2,
                    sg * ei + sh * ej,
                    1,
                ),
            )
            continue
        ids, b = cut
        A = np.zeros((full, full))
        for p, i in enumerate(ids):
            for q in range(p):
                j = ids[q]
                A[i, j] = A[j, i] = b[p] * b[q] / 2
        add(("cut", ids, b), lift(A, k=(sum(v * v for v in b) - (sum(b) % 2)) / 2))
    return one, S[anchor], rows, names, B


def run(n, mode, cbox, hmax, cutrows=(), zbox=(0, 1)):
    one, S, rows, names, B = model(n, mode, cbox, hmax, cutrows, zbox)
    # hs-Gs*x is the PSD matrix S-t*one-sum(x_i*row_i).
    rows = [one] + rows
    d = len(one)
    if not os.getenv("R2_SPLIT"):
        # The balanced projection is dense. CVXOPT can consume it directly.
        g = matrix(np.stack([z.T.ravel() for z in rows], axis=1))
    m = len(rows)
    capids = [i + 1 for i, name in enumerate(names) if name[0] in ("cap", "hatcap")]
    coef = [
        names[i - 1][2]
        if names[i - 1][0] == "hatcap"
        else 0.5
        if names[i - 1][1] == n
        else 1.0
        for i in capids
    ]
    gl = spmatrix(
        [-1.0] * (m - 1) + coef,
        list(range(m - 1)) + [m - 1] * len(capids),
        list(range(1, m)) + capids,
        (m, m),
    )
    rhs = matrix([0.0] * (m - 1) + [1.0])
    dsdp.options["DSDP_GapTolerance"] = 1e-10
    dsdp.options["DSDP_MaxIts"] = 1500
    start = monotonic()
    if os.getenv("R2_SPLIT"):
        from cvxopt import solvers

        rev = B.T @ B[::-1]
        ev, u = np.linalg.eigh(rev)
        even = np.zeros((d, 1 + sum(ev > 0)))
        even[0, 0] = 1
        even[1:, 1:] = u[:, ev > 0]
        odd = np.zeros((d, sum(ev < 0)))
        odd[1:, :] = u[:, ev < 0]
        blocks = [even, odd]
        gs = [
            matrix(np.stack([(e.T @ q @ e).T.ravel() for q in rows], axis=1))
            for e in blocks
        ]
        hs = [matrix(e.T @ S @ e) for e in blocks]
        solvers.options.update(
            show_progress=False,
            abstol=1e-10,
            reltol=1e-10,
            feastol=1e-9,
            maxiters=80,
            refinement=1,
        )
        res = solvers.sdp(
            matrix([-1.0] + [0.0] * (m - 1)), gl, rhs, gs, hs, kktsolver="chol"
        )
        status, x, r = res["status"], res["x"], res["gap"]
        zs = [sum(e @ np.array(z) @ e.T for e, z in zip(blocks, res["zs"]))]
    elif os.getenv("R2_CVXOPT"):
        from cvxopt import solvers

        solvers.options.update(
            show_progress=False,
            abstol=1e-10,
            reltol=1e-10,
            feastol=1e-10,
            maxiters=120,
            refinement=2,
        )
        res = solvers.sdp(
            matrix([-1.0] + [0.0] * (m - 1)),
            gl,
            rhs,
            [g],
            [matrix(S)],
            kktsolver="chol",
        )
        status, x, r, zs = res["status"], res["x"], res["gap"], res["zs"]
    else:
        status, x, r, _, zs = dsdp.sdp(
            matrix([-1.0] + [0.0] * (m - 1)),
            gl,
            rhs,
            [g],
            [matrix(S)],
            gamma=1e5,
            beta=1e5,
        )
    X = np.asarray(zs[0])
    X = (np.tril(X) + np.tril(X, -1).T) / X[0, 0]
    x = np.array(x).ravel()
    Q = B @ X[1:, 1:] @ B.T
    vals = {
        "n": n,
        "mode": mode,
        "cbox": list(cbox),
        "zbox": list(zbox),
        "cuts": len(cutrows),
        "dual": x[0],
        "solver": status,
        "r": r,
        "seconds": round(monotonic() - start, 3),
        "rank_spectrum": np.linalg.eigvalsh(Q)[-5:].tolist(),
    }
    print(json.dumps(vals), flush=True)
    out = os.getenv("R2_WITNESS")
    if out:
        from pathlib import Path

        Path(out).write_text(
            json.dumps(
                dict(
                    n=n,
                    hmax=hmax,
                    zbox=zbox,
                    cbox=cbox,
                    mode=mode,
                    names=names,
                    weights=x[1:].tolist(),
                    t=x[0],
                ),
                default=int,
            )
        )
    return vals, Q, B @ X[1:, 0]


def triangle_candidates(Q, count=120):
    n = len(Q) - 1
    found = []
    for i in range(1, n - 2):
        j, k = np.triu_indices(n - i - 1, 1)
        j += i + 1
        k += i + 1
        for b, c in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
            v = 1 + b * Q[i, j] + c * Q[i, k] + b * c * Q[j, k]
            use = np.flatnonzero(v < -5e-5)
            if len(use) > count:
                use = use[np.argpartition(v[use], count)[:count]]
            found.extend((v[q], (i, int(j[q]), int(k[q])), (1, b, c)) for q in use)
    return [(ids, b) for _, ids, b in sorted(found)[:count]]


def weighted_candidates(Q, count=100):
    rng = np.random.default_rng(20261204)
    n = len(Q) - 1
    out = []
    for _ in range(10):
        ids = rng.integers(1, n, size=(12000, 6))
        ids.sort(axis=1)
        ids = ids[np.all(np.diff(ids, axis=1) > 0, axis=1)]
        b = rng.choice((-1, 1), ids.shape)
        b[:, 0] *= 2
        score = np.full(len(ids), 4.0)
        for i in range(6):
            for j in range(i):
                score += b[:, i] * b[:, j] * Q[ids[:, i], ids[:, j]]
        for k in np.flatnonzero(score < -1e-6):
            out.append((score[k], (tuple(map(int, ids[k])), tuple(map(int, b[k])))))
    return [cut for _, cut in sorted(out)[:count]]


def local_candidates(Q, count=120):
    n = len(Q) - 1
    d = 1 - np.diag(Q)
    found = []
    for i in range(1, n - 1):
        tot = d[i]
        for j in range(i + 1, min(n, i + 12)):
            tot += d[j]
            slack = 6 * tot - Q[i, i] - Q[j, j] + 2 * Q[i, j]
            if slack < -1e-6:
                found.append((slack, ("local", i, j, -1, 1)))
            cross = Q[i, :] - Q[j, :]
            slacks = 3 * tot + (d[i] + d[j]) / 2 - abs(cross)
            for k in np.flatnonzero(slacks < -1e-6):
                found.append(
                    (slacks[k], ("local", i, j, int(k), int(np.sign(cross[k]))))
                )
    return [c for _, c in sorted(found)[:count]]


def rlt_candidates(Q, m, count=160):
    n = len(Q) - 1
    i, j = np.triu_indices(n - 1, 1)
    i += 1
    j += 1
    out = []
    for a in (-1, 1):
        for b in (-1, 1):
            score = 1 + a * m[i] + b * m[j] + a * b * Q[i, j]
            ids = np.flatnonzero(score < -1e-6)
            out.extend((score[v], ("rlt", int(i[v]), int(j[v]), a, b)) for v in ids)
    return [cut for _, cut in sorted(out)[:count]]


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--n", type=int, default=40)
    p.add_argument("--mode", default="vst")
    p.add_argument("--hmax", type=float, default=0.000375)
    p.add_argument("--cbox", default="0,1")
    p.add_argument("--zbox", default="0,1")
    p.add_argument("--cuts", type=int, default=0)
    args = p.parse_args()
    with threadpool_limits(1):
        for mode in args.mode.split(","):
            cuts = []
            for it in range(args.cuts + 1):
                _, Q, means = run(
                    args.n,
                    mode,
                    tuple(map(float, args.cbox.split(","))),
                    args.hmax,
                    cuts,
                    tuple(map(float, args.zbox.split(","))),
                )
                if it < args.cuts:
                    if "F" in mode:
                        from r2_subcell import study

                        candidates = [
                            z
                            for _, z in sorted(study(Q, False), reverse=True)
                            if z not in cuts
                        ][:120]
                    else:
                        candidates = (
                            weighted_candidates(Q)
                            if "W" in mode
                            else rlt_candidates(Q, means)
                            if "R" in mode
                            else local_candidates(Q)
                            if "l" in mode
                            else triangle_candidates(Q)
                        )
                    print("separated", len(candidates), flush=True)
                    if os.getenv("R2_PRIMAL"):
                        np.save(os.getenv("R2_PRIMAL"), Q)
                    if not candidates:
                        break
                    cuts += [x for x in candidates if x not in cuts]
