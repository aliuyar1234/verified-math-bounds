"""Generate finite Fourier majorants for seeds whose support has diameter one."""

import numpy as np
from scipy.optimize import linprog
import json
from pathlib import Path

TH = 4.493409457909064


def generate():
    # Frequencies are half-integers or integer multiples of theta.
    labels = list(range(1, 65)) + [-k for k in range(1, 9)]
    w = np.array([j / 2 if j > 0 else -j * TH for j in labels])
    phase = np.arange(12) * np.pi / 6
    cs = np.cos(phase)
    sn = np.sin(phase)
    m = 1 / 2.43475
    u = np.sqrt(1 - 2 * m + 2 * m * np.sinc(w / np.pi))
    u[labels.index(-1)] = 0.002
    out = []
    for i in range(25):
        left, right = -(i + 1) / 50, 1 - i / 50
        x = np.linspace(left, right, 1201)
        vals = (
            np.cos(w[:, None] * x)[..., None] * cs
            + np.sin(w[:, None] * x)[..., None] * sn
        )
        M = vals.transpose(1, 0, 2).reshape(len(x), -1)
        A = np.c_[-np.ones(len(x)), -M]
        Aeq = np.r_[1, np.tile(cs, len(w))][None, :]
        res = linprog(
            np.r_[1, u.repeat(len(phase))],
            A_ub=A,
            b_ub=np.zeros(len(x)),
            A_eq=Aeq,
            b_eq=[1],
            bounds=[(None, None)] + [(0, None)] * (len(w) * len(phase)),
        )
        ww = res.x[1:].reshape(len(w), -1)
        rows = [
            [lab, round(1e8 * (v @ cs)), round(1e8 * (v @ sn))]
            for lab, v in zip(labels, ww)
            if v.sum() > 1e-8
        ]
        print(i, round(res.fun, 6), len(rows), flush=True)
        out.append([round(1e8 * res.x[0]), rows])
    Path("support_kernels_r3.json").write_text(
        json.dumps(out, separators=(",", ":")) + "\n"
    )


if __name__ == "__main__":
    generate()
