"""Exact rational enhancement of the pinned random-offset certificate."""

from fractions import Fraction as F
import gzip, hashlib, json, sys
from pathlib import Path
from time import monotonic

HERE = Path(__file__).resolve().parent
SRC = HERE / "r1_source"
HASHES = {
    "cert_global_pure_h_v4.json": "b76420db6fd15f0bc1438e33031f2783c8d3205499fb5f9971841c44caa0c30c",
    "verify_lower_pure_h_v3.py": "9b2a6bd6463002530dfa675628f3bfe996a83dc9bdc6e1a7b09abe919ed1660c",
    "verify_lower_pure_h_v4.py": "3bd0839153022b12e1fdb754b5f17c1edf9351814868770a01f272b27a0e1666",
}


def require(b, msg):
    if not b:
        raise ValueError(msg)


def source():
    blob = gzip.decompress((SRC / "cert_global_pure_h_v4.json.gz").read_bytes())
    for name, digest in HASHES.items():
        data = blob if name.endswith(".json") else (SRC / name).read_bytes()
        require(
            hashlib.sha256(data).hexdigest() == digest,
            f"pinned source mismatch: {name}",
        )
    sys.path.insert(0, str(SRC))
    import verify_lower_pure_h_v4 as v4

    return json.loads(blob), v4


def variance_certificate(leaf, base, target, pi):
    """Minimize the certified margin over the possible central smoothed overlap."""
    n = leaf["n"]
    mu = list(map(F, leaf["mu"]))
    alpha = F(leaf["alpha"])
    theta = F(leaf["v4_subadd"]["theta"])
    N = sum(
        max(F(0), z) * (F(1, 2) if i in (0, 2 * n) else 1) for i, z in enumerate(mu)
    )
    penalty = sum(
        max(0, theta - F(l)) * (F(1, 3) if i in (0, n) else 1)
        for i, l in enumerate(leaf["lam"])
    )
    b0 = n * theta / 2 + max(0, -mu[n])
    V = 4 / (pi[0] ** 2 * n * n)
    b = F((4 / (pi[1] ** 2 * n**3) * (1 << 60)) // 1, 1 << 60)
    # Each retained pair contributes a nonnegative amount to the deficit.
    pairs = [(j, max(0, min(mu[n + j], mu[n - j]))) for j in range(1, min(33, n))]

    def terms(s):
        return (
            N * (base - target)
            - penalty / 4
            + b0 * s
            + sum(w * max(0, 2 * target - 6 * j * s) for j, w in pairs)
        )

    def gain(s, side):
        z = 2 * s + side * F(2, 3 * n)
        return V - b * n + b * n * z - z * z / (3 * n * n)

    knots = sorted({F(0), target} | {target / (3 * j) for j, w in pairs if w})
    margins = []
    for lo, hi in zip(knots, knots[1:]):
        # On this interval terms is affine and each of the two gains is concave.
        vals = [
            terms(s) + alpha * gain(s, side) / 4 for s in (lo, hi) for side in (0, 1)
        ]
        # The original Bessel inequality separately gives G >= 0.
        margins.append(max(min(vals), min(terms(lo), terms(hi))))
    return min(margins), len(margins)


def verify_record(target, verbose=True):
    data, v4 = source()
    start = monotonic()
    report = v4.verify_global_v4(data)
    if verbose:
        print(
            "Pinned 19-interval certificate reproduced:",
            report["global_floor25"],
            flush=True,
        )
    pi = v4.v3.compute_certified_pi_bounds()
    for i, (leaf, previous) in enumerate(
        zip(data["leaves"], report["leaves"], strict=True)
    ):
        if previous["cert_v4_exact_fr"] >= target:
            continue
        require(i == 0, "target exceeds a second source interval")
        margin, pieces = variance_certificate(
            leaf, previous["cert_exact_fr"], target, pi
        )
        require(margin > 0, f"new variance inequality fails: margin {float(margin)}")
        if verbose:
            print(
                "Binding interval",
                previous["h_lo"],
                previous["h_hi"],
                "subintervals",
                pieces,
                flush=True,
            )
            print("Exact margin floor", v4.v3.frac_floor_decimal_str(margin, 17))
    if verbose:
        print(
            "PASS strengthened bound", target, "seconds", round(monotonic() - start, 3)
        )
    return report


if __name__ == "__main__":
    if sys.argv[1:] == ["--search"]:
        data, v4 = source()
        r = v4.verify_global_v4(data)
        pi = v4.v3.compute_certified_pi_bounds()
        lo, hi = 38063594 * 10**7, 3806360 * 10**8
        while hi - lo > 1:
            mid = (lo + hi) // 2
            target = F(mid, 10**15)
            margin, _ = variance_certificate(
                data["leaves"][0], r["leaves"][0]["cert_exact_fr"], target, pi
            )
            if margin > 0 and all(
                z["cert_v4_exact_fr"] >= target for z in r["leaves"][1:]
            ):
                lo = mid
            else:
                hi = mid
        print(
            "feasible 15-place floor", v4.v3.frac_floor_decimal_str(F(lo, 10**15), 15)
        )
    else:
        verify_record(F(sys.argv[1]) if len(sys.argv) > 1 else F("0.380635951008454"))
