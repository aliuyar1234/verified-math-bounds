# /// script
# requires-python = ">=3.11"
# dependencies = ["python-flint==0.9.0"]
# ///
"""Verify continuous certificates with FLINT/Arb. No search code is imported."""

import argparse
import json
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from time import monotonic
from flint import arb, fmpq, ctx

ctx.prec = 144
HERE = Path(__file__).resolve().parent


def require(test, message):
    if not test:
        raise ValueError(message)


def ball(x):
    x = F(x)
    return arb(fmpq(x.numerator, x.denominator))


def integer(x):
    require(type(x) is int, "non-integer certificate field")
    return x


@lru_cache(maxsize=400000)
def trig(v, x):
    return ball(v * x).sin_cos_pi()


def integrals(poly, waves, breaks, cap=None):
    """Return rigorous upper bounds for the weighted and ordinary positive parts."""
    L = sorted(breaks)
    curvature = 2 * abs(poly[2]) + sum(
        (abs(A) + abs(B)) * w * w for v, w, A, B in waves
    )
    unit = arb(1)
    total = arb(0)
    unweighted = arb(0)
    for l, u in zip(L, L[1:]):
        p0, p1, p2 = poly
        if cap is None or abs((l + u) / 2) <= 2 - cap:
            wa, wb = (unit if cap is None else ball(cap)), arb(0)
        else:
            wa, wb = arb(2), arb(1 if l < 0 else -1)

        def val(q):
            x = ball(q)
            y = p0 + x * (p1 + x * p2)
            for v, w, A, B in waves:
                sn, cs = trig(v, q)
                y += A * cs + B * sn
            return y

        @lru_cache(maxsize=None)
        def primitives(q):
            x = ball(q)
            P = x * (p0 + x * (p1 / 2 + x * p2 / 3))
            X = x * x * (p0 / 2 + x * (p1 / 3 + x * p2 / 4))
            for v, w, A, B in waves:
                sn, cs = trig(v, q)
                y = (A * sn - B * cs) / w
                P += y
                if wb != 0:
                    X += x * y + (A * cs + B * sn) / (w * w)
            return P, wa * P + wb * X

        def piece(a, b, fa, fb):
            length = ball(b - a)
            err = curvature * length * length / 8
            if fa.max(fb) + err <= 0:
                return arb(0), arb(0)
            if fa.min(fb) - err >= 0:
                pa, ia = primitives(a)
                pb, ib = primitives(b)
                return ib - ia, pb - pa
            if b - a < F(1, 2**27):
                # Linear interpolation differs from the function by at most err.
                upper = (fa.max(fb) + err).max(arb(0)) * length
                wmax = (wa + wb * ball(a)).max(wa + wb * ball(b))
                return upper * wmax, upper
            mid = (a + b) / 2
            fm = val(mid)
            p, i = piece(a, mid, fa, fm)
            q, j = piece(mid, b, fm, fb)
            return p + q, i + j

        a, i = piece(l, u, val(l), val(u))
        total += a
        unweighted += i
    return total, unweighted


def prepare(row, branch, scale, target):
    frac = lambda x: F(integer(x), scale)
    a, e, b, g = map(frac, (row[k] for k in ("a", "e", "b", "g")))
    lam, tau, v, mu, nu, cc, ss = (
        [frac(x) for x in row[k]] for k in ("lam", "tau", "v", "mu", "nu", "cc", "ss")
    )
    require(
        len(lam) == 1 + 2 * len(branch) and len(tau) == len(branch),
        "parameter vector width",
    )
    require(
        all(len(z) == len(v) for z in (mu, nu, cc, ss)) and len(set(v)) == len(v),
        "wave lengths",
    )
    require(
        g >= 0 and all(z >= 0 for z in tau + mu) and all(z > 0 for z in v),
        "multiplier sign",
    )
    require(all(k in v for k in branch), "missing branch mode")
    Q = a + e - 2 * g / 3 - sum(m * (c * c + s * s) for m, c, s in zip(mu, cc, ss))
    M = []
    H = []
    for i, k in enumerate(v):
        w = arb.pi() * ball(k)
        sinc = 2 * trig(k, F(1))[0] / w
        A = -mu[i]
        U = ball(mu[i]) * (sinc - 2 * ball(cc[i]))
        V = ball(nu[i]) * sinc - ball(2 * mu[i] * ss[i])
        if k in branch:
            j = branch.index(k)
            A += tau[j]
            U += ball(lam[1 + 2 * j])
            V += ball(lam[2 + 2 * j])
        if A or nu[i]:
            M.append((k, w, ball(A), ball(nu[i])))
        if U != 0 or V != 0:
            H.append((k, w, U, V))
    bm = {F(-2), F(-2) + target, F(0), F(2) - target, F(2)}
    bf = {F(-1), F(1)}
    require(
        set(row) == {"a", "e", "b", "g", "lam", "tau", "v", "mu", "nu", "cc", "ss"},
        "unknown data field",
    )
    phi, ordinary = integrals(list(map(ball, (a, b + lam[0], -g))), M, bm, target)
    psi, _ = integrals(list(map(ball, (e, 2 * b, 0))), H, bf)
    return (
        ball(Q) - phi - psi,
        lam,
        [g / 2] + [z for t in tau for z in (t, t)],
        ordinary,
        psi,
    )


def verify(data, verbose=True):
    scale = integer(data["scale"])
    require(data["format"] == 1 and scale > 0, "format")
    target = F(integer(data["target"]), scale)
    branch = list(map(integer, data["branch"]))
    require(
        0 < target < 1
        and branch
        and branch[0] == 1
        and min(branch) >= 1
        and len(set(branch)) == len(branch),
        "domain",
    )
    cache = {}
    start = monotonic()
    stats = []

    def walk(node, box):
        if type(node) is int:
            require(0 <= node < len(data["rows"]), "leaf reference")
            if node not in cache:
                cache[node] = prepare(data["rows"][node], branch, scale, target)
            base, lam, curvature, _, _ = cache[node]
            s = base + ball(
                sum(
                    min(y * (p - c * y) for y in limits)
                    for p, c, limits in zip(lam, curvature, box)
                )
            )
            require(s > 0, f"failed leaf {node}, box {box}, margin {s}")
            stats.append((s, node, box))
            return
        require(isinstance(node, list) and len(node) == 3, "malformed split")
        axis = integer(node[0])
        require(0 <= axis < len(box), "split axis")
        lo, hi = box[axis]
        cut = (lo + hi) / 2
        for child, pair in zip(node[1:], [(lo, cut), (cut, hi)]):
            sub = box.copy()
            sub[axis] = pair
            walk(child, sub)

    root = [(F(0), F(1)), (F(0), F(1))] + [(F(-1), F(1))] * (2 * len(branch) - 1)
    walk(data["tree"], root)
    require(len(cache) == len(data["rows"]), "unused certificates")
    if verbose:
        worst = min(stats, key=lambda k: float(k[0]))
        print(
            "PASS target",
            target,
            "leaves",
            len(stats),
            "distinct certificates",
            len(cache),
        )
        print("smallest strict margin", worst[0], "leaf", worst[1], "box", worst[2])
        print("verification seconds", round(monotonic() - start, 3))
    return stats


def verify_relaxation(data):
    """Check a symmetric, explicitly integrated primal of the finite-mode relaxation."""
    from flint import arb_mat

    modes = [F(integer(v), 10000) for v in data["v"]]
    exact_modes = list(map(integer, data["reverse"]))
    require(set(F(i, 2) for i in range(1, 39)) <= set(modes), "half-integer test modes")
    require(
        1 in exact_modes
        and len(set(exact_modes)) == len(exact_modes)
        and set(exact_modes) <= set(modes),
        "reverse modes",
    )
    indices = [modes.index(v) for v in exact_modes]
    f = [F(integer(x), 10**8) for x in data["f"]]
    N = len(f)
    require(
        all(v > 0 for v in modes) and all(0 <= x <= 1 for x in f) and sum(f) == F(N, 2),
        "relaxed f/mass",
    )
    m = [ball(F(integer(x), 10**10)) for x in data["m"]]
    ids = list(map(integer, data["adjust"]))
    require(
        len(m) == 2 * N
        and len(set(ids)) == len(ids) == 2 + len(exact_modes)
        and all(0 <= i < 2 * N for i in ids),
        "relaxation reconstruction",
    )
    cap = F(integer(data["cap"]), 10**10)
    x = [F(i, N) for i in range(len(m) + 1)]
    mass = [ball(F(2, N))] * len(m)
    second = [ball(F(2, 3) * (b**3 - a**3)) for a, b in zip(x, x[1:])]
    A = []
    rhs = []
    for v in modes:
        w = arb.pi() * ball(v)
        sin = [trig(v, t)[0] for t in x]
        coeff = [2 * (b - a) / w for a, b in zip(sin, sin[1:])]
        C = sum(t * ball(z) for t, z in zip(coeff, f))
        rhs.append(2 * trig(v, F(1))[0] / w * C - C * C)
        A.append(coeff)
    equalities = [mass, second] + [A[i] for i in indices]
    exact = [arb(1), ball(F(2, 3))] + [rhs[i] for i in indices]
    rest = [
        value - sum(co * mj for j, (co, mj) in enumerate(zip(vec, m)) if j not in ids)
        for value, vec in zip(exact, equalities)
    ]
    system = arb_mat([[vec[j] for j in ids] for vec in equalities])
    require(not system.det().contains(0), "singular reconstruction")
    ans = system.solve(arb_mat([[v] for v in rest]))
    for i, j in enumerate(ids):
        m[j] = ans[i, 0]
    for j, height in enumerate(m):
        require(
            height >= 0 and height <= ball(min(cap, 2 - x[j + 1])),
            "relaxed M cap fails",
        )
    for i, (coeff, maxval) in enumerate(zip(A, rhs)):
        if i not in indices:
            require(
                sum(a * v for a, v in zip(coeff, m)) < maxval,
                "violated Fourier inequality",
            )
    print(
        "PASS relaxed upper bound",
        str(cap),
        "on",
        len(modes),
        "modes, with equalities at",
        exact_modes,
    )
    return cap


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "file", nargs="?", type=Path, default=HERE / "r1_certificate.json"
    )
    args = parser.parse_args()
    data = json.loads(args.file.read_text())
    verify(data)
    from r1_record import verify_record

    verify_record(F(data["record_target"]))
    for primal in json.loads((HERE / "r1_relaxed.json").read_text()):
        verify_relaxation(primal)
