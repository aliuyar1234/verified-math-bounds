"""Full-lag scoring of four frozen doubled-circle stepped measures."""

from fractions import Fraction as F
from pathlib import Path
import gzip
import json
from primal_explore import periodic_correlations
from verify_r1 import certify_period, require

PATH = Path(__file__).with_name("forced_witnesses_r3.json.gz")
PARAMS = (
    (".001", (0.62646, 0.90344, 1, 1, 0.99045, 0.99504, 1, 1)),
    (".005", (0.62194, 1, 1, 1, 0.93338, 0.9875, 1, 1)),
    (".01", (0.61549, 1, 1, 1, 0.86091, 0.97797, 1, 1)),
    (".05", (0.53358, 1, 1, 1, 0.17737, 0.9084, 1, 1)),
)


def build():
    import numpy as np

    L = 1.398311319285
    n = 8192
    dx = L / n
    nodes = np.arange(n + 1) * dx
    floor = (nodes[:-1] < 1).astype(float)
    x = (nodes[:-1] + nodes[1:]) / 2
    widths = np.clip(nodes[1:] - np.maximum(nodes[:-1], L - 0.15), 0, dx)
    data = []
    for target, params in PARAMS:

        def make(mix):
            a = params[0]
            o = mix / 2 + (1 - mix) * np.interp(x, np.linspace(0, 1, 7), params[1:])
            y = floor / a
            for _ in range(220):
                h = np.r_[y * o, (y * (1 - o))[::-1]]
                corr = np.fft.irfft(abs(np.fft.rfft(h)) ** 2)[: n + 1] * dx
                nxt = np.maximum(0, (floor - np.minimum(corr[:-1], corr[1:])) / a)
                if np.max(abs(nxt - y)) < 1e-12:
                    break
                y = 0.7 * y + 0.3 * nxt
            mass = a + dx * y.sum()
            s = 2 * np.dot(widths, np.minimum(corr[:-1], corr[1:])) / mass**2
            return s, [round(a * 10**8), np.rint(h * 10**8).astype("int64").tolist()]

        if make(0)[0] > float(target) + 0.00003:
            data.append(make(0)[1])
            continue
        low, high = 0.0, 0.35
        for _ in range(15):
            mid = (low + high) / 2
            if make(mid)[0] > float(target) + 0.00003:
                high = mid
            else:
                low = mid
        data.append(make(high)[1])
    PATH.write_bytes(
        gzip.compress(json.dumps(data, separators=(",", ":")).encode(), mtime=0)
    )


def check():
    ls, us = (2 * t for t in certify_period())
    data = json.loads(gzip.decompress(PATH.read_bytes()))
    require(len(data) == len(PARAMS), "four forced-pole fixtures")
    out = []
    for (a, w), (target, _) in zip(data, PARAMS):
        n = len(w) // 2
        require(
            n == 8192 and len(w) == 2 * n and min(w) >= 0 and a > 0,
            "forced array shape",
        )
        mass = a + us * sum(w) / n
        cor = periodic_correlations(w)
        count = -((-n) // ls)
        # Each interval meeting [0,1] contributes its lower affine endpoint.
        floor = min(
            a * (w[j] + w[-1 - j]) + ls * min(cor[j : j + 2]) / n for j in range(count)
        )
        # Count only whole cells wholly inside the pole on each side.
        start = -((-(us - F(".15")) * n) // ls)
        pole = (
            2
            * (ls / n) ** 2
            * sum(min(cor[j : j + 2]) for j in range(start, n))
            / mass**2
        )
        cost = mass**2 / floor
        require(pole >= F(target) and floor > 0, "certified antipodal mass and floor")
        out.append((F(target), cost, pole))
    return out


if __name__ == "__main__":
    import sys

    if "--build" in sys.argv:
        build()
    for s, c, p in check():
        print(s, float(c), float(p))
