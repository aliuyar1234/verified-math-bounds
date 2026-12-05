# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy", "python-flint==0.9.0"]
# ///
"""Independent step-function stress tests and exact random-offset negative controls."""

from fractions import Fraction as F
from pathlib import Path
import json
import numpy as np
from r1_record import variance_certificate, source
from r1_verify import require

HERE = Path(__file__).resolve().parent


def haugland():
    # The published list is rounded. Replace its middle height to give exact mass.
    left = [
        F(s)
        for s in (
            ["0"] * 5
            + [
                ".0002938681556273",
                ".5952882223921177",
                ".7844530825484313",
                ".8950034338013842",
                ".0597964076006748",
                ".0189602838469592",
                ".7420501628172980",
                ".6444559588500921",
                ".3549040817844764",
                ".8762442385073478",
                ".5437907313675501",
                ".2679640048997296",
                ".8518954615823791",
                ".5211171156914872",
                "1",
                ".5506146790047043",
                ".9007715390796991",
                ".8229000691941086",
                ".8879541710440111",
                ".9315424878319221",
            ]
        )
    ]
    return left + [F(51, 2) - 2 * sum(left)] + left[::-1]


def profiles():
    yield [F(1, 2)] * 4
    yield [F(1), F(0)]
    yield [F(0), F(1), F(1), F(0)]
    yield [F(0), F(1)] * 16
    historical = haugland()
    yield historical
    for level in [1, 2, 4, 8, 16, 32, 64]:
        for shift in (-19, -7, 4, 13):
            permuted = historical[shift:] + historical[:shift]
            yield [
                (1 - F(level, 256)) * a + F(level, 256) * b
                for a, b in zip(historical, permuted)
            ]

    rng = np.random.default_rng(535301)
    for k in range(72):
        n = 6 + k % 14
        a = [F(int(z), 1000) for z in rng.integers(0, 1001, n)]
        if k % 4 == 0:
            a = [F(int(z > F(1, 2))) for z in a]
        a += [1 - v for v in a]
        rng.shuffle(a)
        if k % 3 == 0:
            a = a + a[::-1]
        yield a


def lag_knots(values):
    f = np.array(values, dtype=float)
    dx = 2 / len(f)
    return np.r_[0, dx * np.correlate(1 - f, f, "full"), 0]


def fourier_profile(values, v):
    f = np.array(values, dtype=float)
    n = len(f)
    dx = 2 / n
    w = np.pi * v
    center = -1 + (np.arange(n) + 0.5) * dx
    x = np.arange(-n, n + 1) * dx
    M = lag_knots(values)
    Fhat = dx * np.sinc(v * dx / 2) * (np.exp(1j * np.outer(w, center)) @ f)
    Mhat = dx * np.sinc(v * dx / 2) ** 2 * (np.exp(1j * np.outer(w, x)) @ M)
    s = 2 * np.sinc(v)
    predicted = s * Fhat.conjugate() - abs(Fhat) ** 2
    require(np.max(abs(predicted - Mhat)) < 3e-13, "Fourier identity on real f")
    h = -2 * dx * (center @ f)
    # M is exactly linear between neighboring lags. Three-point Gauss is exact through degree five.
    nodes, weights = np.polynomial.legendre.leggauss(3)
    r = (nodes + 1) / 2
    xx = x[:-1, None] + dx * r
    mm = (1 - r) * M[:-1, None] + r * M[1:, None]
    integ = lambda y: dx / 2 * np.sum(y * weights)
    fthird = dx * np.sum(f * (center**3 + center * dx**2 / 4))
    require(
        abs(integ(mm) - 1) < 1e-12 and abs(integ(mm * xx) - h) < 1e-12, "mass / mean"
    )
    require(abs(integ(mm * xx**2) - 2 / 3 - h * h / 2) < 1e-12, "second moment")
    require(abs(integ(mm * xx**3) - h + 2 * fthird) < 1e-12, "third moment")
    require(np.all(M <= 2 - abs(x) + 1e-12), "support cap")
    return h, Fhat, Mhat, M.max()


def all_duals(data):
    rows = data["rows"]
    vs = (
        np.array(
            sorted({v for r in rows for v in r["v"]} | {3710000000, 13370000000}),
            dtype=float,
        )
        / data["scale"]
    )
    ix = {round(v, 10): i for i, v in enumerate(vs)}
    x = np.linspace(-2, 2, 8193)
    t = x / 2
    polys = []
    for row in rows:
        d = {
            k: np.array(row[k]) / data["scale"]
            for k in ("v", "a", "e", "b", "g", "mu", "nu", "cc", "ss", "lam", "tau")
        }
        ids = [ix[round(v, 10)] for v in d["v"]]
        mc = -d["mu"].copy()
        fc = d["mu"] * (2 * np.sinc(d["v"]) - 2 * d["cc"])
        fs = d["nu"] * 2 * np.sinc(d["v"]) - 2 * d["mu"] * d["ss"]
        i = list(d["v"]).index(1)
        mc[i] += d["tau"][0]
        fc[i] += d["lam"][1]
        fs[i] += d["lam"][2]
        w = np.pi * d["v"]
        phi = (
            d["a"]
            + (d["b"] + d["lam"][0]) * x
            - d["g"] * x * x
            + mc @ np.cos(np.outer(w, x))
            + d["nu"] @ np.sin(np.outer(w, x))
        )
        psi = (
            d["e"]
            + 2 * d["b"] * t
            + fc @ np.cos(np.outer(w, t))
            + fs @ np.sin(np.outer(w, t))
        )
        polys.append((d, ids, mc, fc, fs, phi, psi))
    cases = 0
    known = 0
    for vals in profiles():
        require(
            min(vals) >= 0 and max(vals) <= 1 and sum(vals) == F(len(vals), 2),
            "feasible profile",
        )
        h, ff, mm, omega = fourier_profile(vals, vs)
        cc, ss = ff[ix[1]].real, ff[ix[1]].imag
        for alt, sign in [
            (vals[::-1], (-1, 1, -1)),
            ([1 - v for v in vals], (-1, -1, -1)),
        ]:
            ah, af, am, ao = fourier_profile(alt, vs)
            np.testing.assert_allclose(
                [ah, af[ix[1]].real, af[ix[1]].imag, ao],
                [h * sign[0], cc * sign[1], ss * sign[2], omega],
                atol=2e-13,
            )
        canon = vals
        if h < 0:
            canon = canon[::-1]
        if cc < 0:
            canon = [1 - v for v in canon[::-1]]
        h, ff, mm, omega = fourier_profile(canon, vs)
        c, d1 = ff[ix[1]].real, ff[ix[1]].imag
        point = np.array([max(h, 0), max(c, 0), d1])
        tree = data["tree"]
        box = np.array([[0, 1.0], [0, 1.0], [-1, 1.0]])
        while isinstance(tree, list):
            axis = tree[0]
            mid = box[axis].mean()
            side = int(point[axis] > mid)
            box[axis, 1 - side] = mid
            tree = tree[1 + side]
        require(
            np.all(point >= box[:, 0] - 1e-12) and np.all(point <= box[:, 1] + 1e-12),
            "tree assignment",
        )
        for d, ids, mc, fc, fs, phi, psi in polys:
            C, S = ff[ids].real, ff[ids].imag
            A, B = mm[ids].real, mm[ids].imag
            g, mu, cc0, ss0, lam = d["g"], d["mu"], d["cc"], d["ss"], d["lam"]
            lhsM = (
                d["a"]
                + (d["b"] + lam[0]) * h
                - g * (2 / 3 + h * h / 2)
                + mc @ A
                + d["nu"] @ B
            )
            lhsF = d["e"] - d["b"] * h + fc @ C + fs @ S
            q = (
                d["a"]
                + d["e"]
                - 2 * g / 3
                - mu @ (cc0**2 + ss0**2)
                + lam @ np.array([h, c, d1])
                - g * h * h / 2
                - d["tau"][0] * (c * c + d1 * d1)
            )
            require(
                abs(lhsM + lhsF - q - mu @ ((C - cc0) ** 2 + (S - ss0) ** 2)) < 8e-12,
                "square identity",
            )
            require(
                lhsM
                <= np.trapezoid(np.maximum(0, phi) * np.minimum(omega, 2 - abs(x)), x)
                + 2e-6,
                "M positive-part cap",
            )
            require(
                lhsF <= np.trapezoid(np.maximum(0, psi), t) + 2e-6,
                "f positive-part cap",
            )
        if vals == haugland():
            known = omega
        require(
            omega >= float(F(data["record_target"])),
            "actual overlap below certified target",
        )
        cases += 1
    require(0.38092685 < known < 0.38092686, "near-optimal historical profile")
    require(F(data["record_target"]) < F("0.380868"), "upper comparator")
    print(
        "PASS",
        cases,
        "profiles x",
        len(rows),
        "Fourier certificates; Haugland peak",
        format(known, ".13f"),
    )


def variance_examples():
    rng = np.random.default_rng(121)
    cases = 0
    for n in (2, 4, 8):
        for k in (2, 4, 8):
            for variant in range(8):
                if variant == 0:
                    f = [F(1), F(-1)] * (n * k // 2)
                else:
                    f = [F(int(x), 10) for x in rng.integers(-10, 11, n * k // 2)]
                    f += [-x for x in f]
                    rng.shuffle(f)
                P = [sum(f[i * k + j] for i in range(n)) / n for j in range(k)]
                H = [F(0)]
                for v in P:
                    H.append(H[-1] + 4 * v / (n * k))
                require(H[-1] == 0, "periodic primitive")
                E = sum((a + b) / 2 for a, b in zip(H, H[1:])) / k
                EH2 = sum((a * a + a * b + b * b) / 3 for a, b in zip(H, H[1:])) / k
                var = EH2 - E * E
                Q = F(0)
                S0 = F(0)
                for j in range(k):

                    def sums(j, wrapped):
                        cell = lambda i: (
                            sum(
                                (f[a % (n * k)] if wrapped or 0 <= a < n * k else F(0))
                                for a in range(i * k - j, (i + 1) * k - j)
                            )
                            / k
                        )
                        return [cell(i) for i in range(n if wrapped else n + 1)]

                    for wrap in (True, False):
                        start, end = sums(j, wrap), sums(j + 1, wrap)
                        val = (
                            sum((a * a + a * b + b * b) / 3 for a, b in zip(start, end))
                            / k
                        )
                        if wrap:
                            Q += val
                        else:
                            S0 -= val / (2 * n)
                S0 += (n - F(1, 3)) / (2 * n)
                z = 1 - Q / n
                require(2 * S0 <= z <= 2 * S0 + F(2, 3 * n), "boundary correction")
                require(var <= z * z / (3 * n * n), "sharp variance")
                if k == 2 and variant == 0:
                    require(var == z * z / (3 * n * n) > 0, "sharpness control")
                cases += 1
    print(
        "PASS",
        cases,
        "exact offset examples, including equality in the sharp variance bound",
    )


def controls(data):
    from r1_verify import prepare

    f = F(data["target"], data["scale"])
    for h, c, d in ((0, 0, -1), (0, 1, 1), (1, 0, 1), (1, 1, -1)):
        lo = [F(0), F(0), F(-1)]
        hi = [F(1)] * 3
        tree = data["tree"]
        point = [h, c, d]
        while isinstance(tree, list):
            axis = tree[0]
            mid = (lo[axis] + hi[axis]) / 2
            if point[axis] <= mid:
                hi[axis] = mid
                tree = tree[1]
            else:
                lo[axis] = mid
                tree = tree[2]
        require(type(tree) is int, "boundary coverage")
    bad = dict(data["rows"][0])
    bad["g"] = -1
    try:
        prepare(bad, [1], data["scale"], f)
    except ValueError:
        pass
    else:
        raise ValueError("negative multiplier accepted")
    src, v4 = source()
    pi = v4.v3.compute_certified_pi_bounds()
    leaf = src["leaves"][0]
    base = v4.v3.verify_leaf_pure_h(v4._strip_v4_keys(leaf), pi_bounds=pi)[
        "cert_exact_fr"
    ]
    proposed = F(data["record_target"])
    require(
        variance_certificate(leaf, base, proposed, pi)[0] > 0, "new bound must pass"
    )
    require(
        variance_certificate(leaf, base, proposed + F(1, 10**8), pi)[0] < 0,
        "inflated bound must fail",
    )
    print(
        "PASS tree boundary points and negative controls; h=2 is impossible since |h|<=1"
    )


if __name__ == "__main__":
    data = json.loads((HERE / "r1_certificate.json").read_text())
    all_duals(data)
    variance_examples()
    controls(data)
