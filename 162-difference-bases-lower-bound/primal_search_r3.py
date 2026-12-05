"""Exploratory one-atom stepped search on the doubled circle (no proof decisions)."""

import numpy as np
from scipy.optimize import minimize

TH = 4.493409457909064


def optimize_pole(target, n=512):
    period = 2 * np.pi / TH
    dx = period / n
    nodes = np.arange(n + 1) * dx
    centers = (nodes[1:] + nodes[:-1]) / 2
    floor = (nodes[:-1] < 1).astype(float)
    knots = np.linspace(0, 1, 7)
    pole_widths = np.clip(nodes[1:] - np.maximum(nodes[:-1], period - 0.15), 0, dx)

    def score(params):
        atom = params[0]
        orient = np.interp(centers, knots, params[1:])
        y = floor / atom
        for _ in range(155):
            h = np.r_[y * orient, (y * (1 - orient))[::-1]]
            corr = np.fft.irfft(abs(np.fft.rfft(h)) ** 2)[: n + 1] * dx
            update = np.maximum(0, (floor - np.minimum(corr[:-1], corr[1:])) / atom)
            if np.max(abs(y - update)) < 1e-10:
                break
            y = 0.7 * y + 0.3 * update
        mass = atom + dx * y.sum()
        # A lower sum for the diffuse probability on the exceptional arc.
        pole = 2 * np.dot(pole_widths, np.minimum(corr[:-1], corr[1:])) / mass**2
        achieved = np.min((np.minimum(corr[:-1], corr[1:]) + atom * y)[floor > 0])
        return mass**2 / achieved, pole

    from functools import lru_cache

    cached = lru_cache(1024)(lambda x: score(np.array(x)))
    best = None
    for start in [
        np.r_[0.6266, np.ones(7) * 0.9],
        np.r_[0.6266, np.linspace(0.1, 1, 7)],
    ]:
        opt = minimize(
            lambda v: cached(tuple(v))[0],
            start,
            method="SLSQP",
            constraints=[dict(type="ineq", fun=lambda v: cached(tuple(v))[1] - target)],
            bounds=[(0.52, 0.75)] + [(0, 1)] * 7,
            options=dict(ftol=5e-10, maxiter=70),
        )
        cost, pole = score(opt.x)
        if pole + 1e-8 >= target and (best is None or cost < best[0]):
            best = (cost, pole, np.round(opt.x, 5).tolist())
    print("required pole", target, "local result", best, flush=True)


if __name__ == "__main__":
    for s in [0.001, 0.005, 0.01, 0.05]:
        optimize_pole(s)
