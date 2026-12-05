# /// script
# requires-python = ">=3.13"
# dependencies = ["numpy==2.5.5","scipy==1.18.1","cvxopt==1.3.3","threadpoolctl==3.8.0"]
# ///
"""Joint numerical perturbation of a source matrix; output is a proposal only."""

import os

for k in ("VECLIB_MAXIMUM_THREADS", "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[k] = "1"
from r2_rebase import *
import numpy as np
from scipy.linalg import toeplitz, null_space
from cvxopt import solvers, matrix
from threadpoolctl import threadpool_limits
import sys, json
from pathlib import Path

idx, J, blocks, hh, filename = (
    int(sys.argv[1]),
    int(sys.argv[2]),
    int(sys.argv[3]),
    sys.argv[4],
    sys.argv[5],
)
src, v4 = source()
leaf, rec, M, sc = capture(src, v4, idx)
A, sc = schur(M, sc)
A = np.array([[float(F(t, sc)) for t in row] for row in A])
A = (A + A[::-1, ::-1]) / 2
n = leaf["n"]
m = n + 1
D = np.array(leaf["lam"]) / 4
D = (D + D[::-1]) / 2
mu = np.array(leaf["mu"])
caps = np.ones(m)
caps[[0, -1]] = 1 / 3
base = float(baseline(leaf, rec, F(0), F(hh)))
T = 0.38065
K = np.arange(n, -1, -1, dtype=float)
K[0] -= 1 / 3
K[-1] = 1 / 6
K = K / (2 * n)
ix = np.minimum(np.arange(m), np.arange(m)[::-1])
graw = [
    (int(i * blocks / (n / 2 + 1)), int(min(8, np.floor(np.log2(max(1, di / 9e-8))))))
    for i, di in zip(ix, D)
]
groups = sorted(set(graw))
gid = np.array([groups.index(z) for z in graw])
nd = len(groups)
# variables are in units 1e-6 for diagonal, n*1e-6 for lags
nw = min(J, 12)
iy = nd
iw = iy + J + 1
ip = iw + nw
oldnv = ip + 2 * J + 1
spacing = int(os.environ.get("R2_SPACING", 12))
knots = (
    np.arange(J + 1, n + spacing, spacing)
    if os.getenv("R2_LONG", "1") == "1"
    else np.array([])
)
W = np.zeros((m, len(knots)))
signs = np.zeros(m)
for j in range(J + 1, n + 1):
    a, b = mu[n - j], mu[n + j]
    if a * b <= 0:
        continue
    env = 2 * min(abs(a), abs(b)) * np.sign(a)
    signs[j] = (1 if a > 0 else 0) * (0.5 if j == n else 1)
    W[j] = env * np.maximum(0, 1 - abs(knots - j) / spacing)
from r2_odd import ramp, minimum
from r1_record import variance_certificate

U = F(os.environ.get("R2_CAP", ".38065"))
donor, dr, _, _ = capture(src, v4, 0)
dn = donor["n"]
dm = list(map(F, donor["mu"]))
DN = sum(max(0, x) * (F(1, 2) if i in (0, 2 * dn) else 1) for i, x in enumerate(dm))
budget = -variance_certificate(
    donor, baseline(donor, dr, F(0), F(hh)) / DN, U, v4.v3.compute_certified_pi_bounds()
)[0]
ow = (
    [F(0)]
    + [
        dn * max(0, min(dm[dn + j], dm[dn - j])) if j > 32 else F(0)
        for j in range(1, dn)
    ]
    + [F(0)]
)
odd = []
for k in (3, 9, 25) if os.getenv("R2_ODD", "1") == "1" else ():
    for j in range(max(1, 33 * n // dn + 1), n // 2 - k, max(4, k // 2)):
        mi = minimum(ow, F(2 * j, n), F(2 * (j + k), n))
        if mi > 0:
            limit = F(1, 3) + (budget * n * n / (k * mi)) ** 2
            if limit < 8:
                odd.append((j, k, float(limit), np.array(ramp(n, j, k), dtype=float)))
io = oldnv + len(knots)
nv = io + len(odd)
G = np.zeros((J + 1, nv))
G[:, iy:iw] = np.eye(J + 1)
G[0, iw:ip] = -3
for j in range(1, nw + 1):
    G[j, iw + j - 1] = 1 / j
scale = np.ones(nv) * 1e-6
scale[iy:] = n * 1e-6
c = np.zeros(nv)
c[:nd] = np.bincount(gid, caps)
c += K[: J + 1] @ G
c[ip:oldnv] = -T
c *= scale * 1e6
c[oldnv:io] = ((K - T * signs) @ W) * 1e6
for a, (_, _, v, _) in enumerate(odd):
    c[io + a] = -v
lin = []
rhs = []


def add(vec, b):
    lin.append(vec)
    rhs.append(b)


for i in range(nd):
    v = np.eye(1, nv, i)[0]
    add(v, min(D[gid == i]) / scale[i])
    add(-v, 1000.0)
for i in range(iw, oldnv):
    add(-np.eye(1, nv, i)[0], 0.0)
for i in range(oldnv, io):
    add(-np.eye(1, nv, i)[0], 1.0)
    add(np.eye(1, nv, i)[0], 3.0)
for i in range(io, nv):
    add(-np.eye(1, nv, i)[0], 0.0)
for k, j in enumerate(range(-J, J + 1)):
    v = np.zeros(nv)
    v[iy + abs(j)] = 1 if j == 0 else 0.5
    v[ip + k] = -1
    add(v, -mu[n + j] / scale[ip])
pairs = m // 2
B = np.zeros((m, pairs + (m % 2)))
C = np.zeros((m, pairs))
i = np.arange(pairs)
B[i, i] = 1 / np.sqrt(2)
B[n - i, i] = 1 / np.sqrt(2)
C[i, i] = 1 / np.sqrt(2)
C[n - i, i] = -1 / np.sqrt(2)
if m % 2:
    B[pairs, -1] = 1
B = B @ null_space(np.ones((1, m)) @ B)
# Orthonormal even and odd balanced subspaces. Matrix scale to O(1).
with threadpool_limits(1):
    hs = [matrix((b.T @ A @ b) * 1e6) for b in (B, C)]
    gs = [np.zeros((b.shape[1] ** 2, nv)) for b in (B, C)]

    def put(k, Dmat):
        for ix, b in enumerate((B, C)):
            gs[ix][:, k] = (b.T @ Dmat @ b).T.ravel()

    for k in range(nd):
        put(k, np.diag((gid == k).astype(float)))
    for k in range(iy, ip):
        col = np.zeros(m)
        col[: J + 1] = G[:, k] / 4
        col[0] *= 2
        put(k, toeplitz(col))
    for k in range(W.shape[1]):
        col = W[:, k] * 1e6 / (4 * n)
        col[0] *= 2
        put(oldnv + k, toeplitz(col))
    for a, (_, _, v, q) in enumerate(odd):
        put(io + a, -np.outer(q, q))
    print("start", n, nd, nv, "blocks", B.shape[1], C.shape[1], flush=True)
    solvers.options.update(
        show_progress=False,
        abstol=1e-8,
        reltol=1e-10,
        feastol=1e-9,
        maxiters=80,
        refinement=1,
    )
    res = solvers.sdp(
        matrix(-c),
        matrix(np.array(lin)),
        matrix(rhs, tc="d"),
        [matrix(z) for z in gs],
        hs,
        kktsolver="chol",
    )
    print(res["status"], res["gap"], flush=True)
    x = np.array(res["x"]).ravel() * scale
    th = np.minimum(x[:nd][gid], D)
    eta = x[iy:iw]
    w = np.maximum(0, x[iw:ip])
    sig = eta.copy()
    sig[0] -= 3 * w.sum()
    sig[1 : nw + 1] += w / np.arange(1, nw + 1)
    col = np.zeros(m)
    col[: J + 1] = -sig / (4 * n)
    col[0] *= 2
    raw = np.asarray(res["x"]).ravel()
    dx = W @ raw[oldnv:io]
    eta2 = dx.copy()
    eta2[: J + 1] += eta
    sig2 = dx.copy()
    sig2[: J + 1] += sig
    col = -sig2 / (4 * n)
    col[0] *= 2
    new = A + toeplitz(col) - np.diag(th)
    om = np.maximum(0, raw[io:]) * 1e-6
    for t, (_, _, v, q) in zip(om, odd):
        new += t * np.outer(q, q)
    eg = min(np.linalg.eigvalsh(z.T @ new @ z)[0] for z in (B, C))
    newmu = mu.copy()
    newmu[n] += eta2[0]
    newmu[n + 1 :] += eta2[1:] / 2
    newmu[:n] += eta2[1:][::-1] / 2
    N = np.maximum(newmu, 0).sum() - np.maximum(newmu[[0, -1]], 0).sum() / 2
    ep = max(2e-13, -eg + 2e-13)
    floor = (
        base
        + caps @ th
        + K @ sig2
        - sum(t * v for t, (_, _, v, _) in zip(om, odd))
        - ep * (n - 1 / 3)
    ) / N
    Path(filename).write_text(
        json.dumps(
            dict(
                source=idx,
                hlo="0",
                hhi=hh,
                theta=th[: n // 2 + 1].tolist(),
                eta=eta2.tolist(),
                w=w.tolist(),
                eps=ep,
                floor=floor,
                cap=str(U),
                odd=[[j, k, t] for (j, k, _, _), t in zip(odd, om)],
            )
        )
    )
    print("proposed", floor, eg, flush=True)
