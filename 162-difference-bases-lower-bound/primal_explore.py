"""Construct an atom plus a linear spline and certify its full autocorrelation.

NumPy optionally accelerates candidate generation. All proofs use exact rational
arithmetic. The --search option tries other atom masses. Every trial uses an
exact lower bound at all lags.
"""

from argparse import ArgumentParser
from fractions import Fraction as F

from verify_r1 import audit_modes

UNIT = 10**9


def correlations(x, y):
    """All nonnegative lags, using a carry-free integer polynomial product."""
    length = len(x)
    width = max(
        1, (length * max(x, default=0) * max(y, default=0)).bit_length() // 8 + 1
    )

    def pack(v):
        return int.from_bytes(
            b"".join(t.to_bytes(width, "little") for t in v), "little"
        )

    product = pack(reversed(x)) * pack(y)
    digits = product.to_bytes(width * (2 * length - 1), "little")
    return [
        int.from_bytes(digits[i * width : (i + 1) * width], "little")
        for i in range(length - 1, 2 * length - 1)
    ]


def node_correlations(h):
    left, right = h[:-1], h[1:]
    ll, rr, lr, rl = (
        correlations(x, y)
        for x, y in [(left, left), (right, right), (left, right), (right, left)]
    )
    return [2 * a + 2 * b + c + d for a, b, c, d in zip(ll, rr, lr, rl)] + [0]


def make_spline(k, atom):
    """Damped fixed-point search in integer arithmetic; convergence is optional."""
    if k >= 4096:
        try:
            import numpy as np
        except ImportError:
            pass
        else:
            h = np.full(k + 1, UNIT / atom)
            length = 1 << (2 * k - 1).bit_length()
            for _ in range(250):
                f = np.fft.rfft(h[:-1], length)
                g = np.fft.rfft(h[1:], length)
                b = np.fft.irfft(
                    2 * abs(f) ** 2 + 2 * abs(g) ** 2 + 2 * (np.conj(f) * g).real,
                    length,
                )[:k] / (6 * k)
                fresh = np.maximum(0, (1 - np.r_[b, 0]) / (atom / UNIT))
                if np.max(abs(fresh - h)) < 1e-13:
                    break
                h = 0.8 * h + 0.2 * fresh
            return np.rint(UNIT * h).astype("int64").tolist()
    h = [UNIT**2 // atom] * (k + 1)
    for _ in range(240):
        sums = node_correlations(h)
        nxt = [
            (4 * old + max(0, (6 * k * UNIT**2 - s) // (6 * k * atom))) // 5
            for old, s in zip(h, sums)
        ]
        if nxt == h:
            break
        h = nxt
    return h


def certify(h, atom):
    """Score all intervals by the Bernstein coefficients of the true cubics."""
    k = len(h) - 1
    fine = [
        value for a, b in zip(h, h[1:]) for value in (3 * a, 2 * a + b, a + 2 * b)
    ] + [3 * h[-1]]
    # Heights on the finer grid have denominator 3*UNIT.  Node correlations
    # divide by 6*(3k)*(3*UNIT)^2. Atom times height uses the same denominator.
    denominator = 162 * k * UNIT**2
    values = [b + 54 * k * atom * v for b, v in zip(node_correlations(fine), fine)]

    def bounds(p):
        v0, v1, v2, v3 = p
        a = 27 * v1 - 8 * v0 - v3
        b = 27 * v2 - v0 - 8 * v3
        return (18 * v0, 2 * a - b, 2 * b - a, 18 * v3)

    # All four Bernstein coefficients are now in common units 18*denominator.
    low = min(min(bounds(values[i : i + 4])) for i in range(0, 3 * k, 3))
    if low <= 0:
        raise ValueError("the spline does not certify positive coverage")
    mass = F(atom, UNIT) + F(2 * sum(h) - h[0] - h[-1], 2 * k * UNIT)
    density = F(low, 18 * denominator)
    return mass**2 / density


# Orientation on the two opposite arcs. The control values divide the radial
# density between x and -x after the periodized target jumps from one to two.
CIRCLE_CONTROLS = (
    994261,
    577535,
    994689,
    57878,
    0,
    34311,
    965211,
    625130,
    336690,
    12160,
    111271,
    769482,
    934821,
    967942,
    989397,
    972791,
    974311,
)


def periodic_correlations(w):
    straight = correlations(w, w)
    n = len(w)
    return [straight[0]] + [straight[j] + straight[n - j] for j in range(1, n // 2 + 1)]


def circle_witness(n, weights=None, dump=None):
    from verify_r1 import certify_period

    half_lo, half_hi = certify_period()
    split = int((2 - 1 / half_lo) * n)
    atom = 623141788
    try:
        import numpy as np
    except ImportError:
        np = None
    hi_control = len(CIRCLE_CONTROLS) - 1

    def orientation(j):
        if j < split:
            return 555487
        num = (j - split) * hi_control
        den = n - 1 - split
        i, rem = divmod(num, den)
        if i == hi_control:
            return CIRCLE_CONTROLS[-1]
        return (CIRCLE_CONTROLS[i] * (den - rem) + CIRCLE_CONTROLS[i + 1] * rem) // den

    choices = [orientation(j) for j in range(n)]
    targets = [1 if j < split else 2 for j in range(n)]
    frozen_input = weights is not None
    if frozen_input:
        if len(weights) != 2 * n:
            raise ValueError("wrong circle witness size")
    elif np is not None:
        desired = np.asarray(targets)
        orient = np.asarray(choices) / 10**6
        y = desired / (atom / UNIT)
        for _ in range(330):
            b = np.r_[y * orient, (y * (1 - orient))[::-1]]
            ft = np.fft.rfft(b)
            lags = np.fft.irfft(ft.real**2 + ft.imag**2)[: n + 1] * float(half_lo) / n
            update = np.maximum(
                0, (desired - np.minimum(lags[:-1], lags[1:])) / (atom / UNIT)
            )
            if np.max(abs(y - update)) < 1e-12:
                break
            y = 0.7 * y + 0.3 * update
        weights = (
            np.rint(UNIT * np.r_[y * orient, (y * (1 - orient))[::-1]])
            .astype("int64")
            .tolist()
        )
    else:
        # Same search with integer products, for systems without NumPy.
        y = [v * UNIT**2 // atom for v in targets]
        for _ in range(220):
            plus = [v * e // 10**6 for v, e in zip(y, choices)]
            weights = plus + [v - p for v, p in zip(y, plus)][::-1]
            lags = periodic_correlations(weights)
            den = n * half_lo.denominator
            fresh = [
                max(
                    0,
                    (v * UNIT**2 * den - half_lo.numerator * min(a, b)) // (atom * den),
                )
                for v, a, b in zip(targets, lags, lags[1:])
            ]
            nxt = [(7 * a + 3 * b) // 10 for a, b in zip(y, fresh)]
            if nxt == y:
                break
            y = nxt
    if dump is not None:
        dump["circle"] = weights
    # No FFT values enter this verification. Between adjacent nodes the cyclic
    # autocorrelation of a step function is affine. The atom adds a constant.
    if min(weights) < 0:
        raise ValueError("negative circle weight")
    lags = periodic_correlations(weights)
    den = n * half_lo.denominator
    min_density = min(
        F(
            atom * (weights[j] + weights[-1 - j]) * den
            + half_lo.numerator * min(lags[j : j + 2]),
            den * UNIT**2 * targets[j],
        )
        for j in range(n)
    )
    mass = F(atom, UNIT) + half_hi * sum(weights) / (n * UNIT)
    cost = mass**2 / min_density
    # With half_lo as the nominal cell size, multiply every mass by n*denom.
    modes = {}
    audit = audit_modes(
        [v * half_lo.numerator for v in weights],
        atom * n * half_lo.denominator,
        2 * half_lo,
        2 * half_hi,
        cost,
        2 * (half_hi - half_lo) / half_lo,
        modes,
    )
    if cost < F("2.435") and 5 in modes:
        failure = failed_fifth_mode(modes)
        if frozen_input and (failure is None or failure <= F("0.1619")):
            raise ValueError("the coefficient obstruction did not reproduce")
        if failure is not None and failure > 0:
            print(
                f"Yang–Liao candidate has Re(eta_5) < -1; certified numerator gap > {float(failure):.8f}",
                flush=True,
            )
    return cost, audit


def failed_fifth_mode(modes):
    """Check the coefficient required by (4.4) after fixing the first phase."""
    from verify_r1 import sqrt_up, TH, TH_HI, sinc_upper, DEN

    c = F("2.435")
    x, y, e = modes[1]
    a, b, f = modes[5]
    r = sqrt_up(x * x + y * y)
    s = sqrt_up(a * a + b * b)
    if r - F(2, DEN) <= e:
        return None
    # Real part of (a+ib)(x-iy)^5 and its outward error.
    X, Y = F(1), F(0)
    for _ in range(5):
        X, Y = X * x + Y * y, Y * x - X * y
    radius = r + e
    upper_num = a * X - b * Y + f * radius**5 + 5 * s * radius**4 * e
    if upper_num >= 0:
        return None
    real_upper = upper_num / radius**5
    sf = sinc_upper(5 * TH) + 5 * (TH_HI - TH) / 2
    root2 = max(0, s - F(2, DEN) - f) ** 2 - 2 * sf / c
    if root2 <= 0:
        return None
    shift = sqrt_up(root2) - F(2, DEN)
    beta = sqrt_up(1 - 2 / c) - F(2, DEN)
    return shift - (1 - beta) - real_upper


def main():
    import gzip
    import json
    from pathlib import Path

    p = ArgumentParser(description=__doc__)
    p.add_argument("--rebuild", action="store_true")
    p.add_argument("--save-witness", type=Path)
    p.add_argument("--bins", type=int, default=16384)
    p.add_argument("--circle-bins", type=int, default=131072)
    p.add_argument("--atom", type=int, default=626600000)
    p.add_argument("--search", action="store_true")
    args = p.parse_args()
    if args.bins < 2 or args.atom <= 0:
        p.error("use at least two bins and a positive atom numerator")
    if args.circle_bins < 8:
        p.error("use at least eight circle bins per half")
    atoms = (
        [args.atom]
        if not args.search
        else range(args.atom - 3000000, args.atom + 3000001, 300000)
    )
    archive = Path(__file__).with_name("r1_primal_witnesses.json.gz")
    frozen = {}
    if (
        archive.is_file()
        and not (args.rebuild or args.search)
        and (args.bins, args.circle_bins, args.atom) == (16384, 131072, 626600000)
    ):
        with gzip.open(archive, "rt") as f:
            frozen = json.load(f)
    best = None
    for a in atoms:
        h = frozen.get("real") or make_spline(args.bins, a)
        if len(h) != args.bins + 1 or min(h) < 0:
            raise ValueError("invalid real-line witness")
        c = certify(h, a)
        if best is None or c < best[0]:
            best = (c, a)
    c, a = best
    print(f"{args.bins} intervals, atom {a}/{UNIT} (before normalization)")
    print(f"Certified real-line ceiling = {c} = {float(c):.12f}", flush=True)
    h = make_spline(args.bins, a) if args.search else h
    real_audit = audit_modes(
        [x + y for x, y in zip(h, h[1:])], 2 * args.bins * a, F(1), F(1), c
    )
    data = {"real": h} if args.save_witness else None
    circle, torus_audit = circle_witness(args.circle_bins, frozen.get("circle"), data)
    if args.save_witness:
        with args.save_witness.open("xb") as f:
            f.write(
                gzip.compress(json.dumps(data, separators=(",", ":")).encode(), mtime=0)
            )
    if frozen and not (c < F("2.436776645") and circle < F("2.434654377")):
        raise ValueError("frozen witness misses the stated threshold")
    print(f"Certified fixed-circle ceiling = {circle} = {float(circle):.12f}")
    for name, gap in [("real-line", real_audit), ("circle", torus_audit)]:
        if gap is not None and gap > 0:
            print(
                f"Five {name} mode inequalities passed; minimum certified slack > {float(gap):.9g}"
            )
        else:
            print(f"{name} mode quadrature inconclusive at this resolution")


if __name__ == "__main__":
    main()
