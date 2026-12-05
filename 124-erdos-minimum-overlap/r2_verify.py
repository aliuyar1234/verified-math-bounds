"""Verify the complete R2 theorem using exact rational and integer inequalities."""

import argparse
import gzip
import hashlib
import json
import sys
from fractions import Fraction as F
from pathlib import Path
from time import monotonic_ns
from contextlib import ExitStack
from unittest.mock import patch
from r2_algebra import prove_int_pd, require
from r2_scalar import prepare

HERE = Path(__file__).resolve().parent
SRC = HERE / "r1_source"
HASHES = {
    "cert_global_pure_h_v4.json": "b76420db6fd15f0bc1438e33031f2783c8d3205499fb5f9971841c44caa0c30c",
    "verify_lower_pure_h_v3.py": "9b2a6bd6463002530dfa675628f3bfe996a83dc9bdc6e1a7b09abe919ed1660c",
    "verify_lower_pure_h_v4.py": "3bd0839153022b12e1fdb754b5f17c1edf9351814868770a01f272b27a0e1666",
}


def decode_binary64(text):
    """Round an exact JSON decimal to the pinned source's binary64 value using integers."""
    x = F(text)
    if not x:
        return F(0)
    y = abs(x)
    e = y.numerator.bit_length() - y.denominator.bit_length()
    if y < F(2) ** e:
        e -= 1
    step = F(2) ** max(-1074, e - 52)
    v = y / step
    k, r = divmod(v.numerator, v.denominator)
    if 2 * r > v.denominator or (2 * r == v.denominator and k % 2):
        k += 1
    result = k * step
    require(result < F(2) ** 1024, "source coefficient overflow")
    return result if x > 0 else -result


def pinned():
    blob = gzip.decompress((SRC / "cert_global_pure_h_v4.json.gz").read_bytes())
    for name, digest in HASHES.items():
        raw = blob if name.endswith(".json") else (SRC / name).read_bytes()
        require(
            hashlib.sha256(raw).hexdigest() == digest, "source hash mismatch " + name
        )
    sys.path.insert(0, str(SRC))
    import verify_lower_pure_h_v4 as v4

    return json.loads(blob, parse_float=decode_binary64), v4


SPIN_FLOOR = F(7, 10**13)


def replay(src, v4):
    # Source metadata uses binary64 encodings; the matrix proof, cap arithmetic
    # and final comparisons use integers and fractions. No optimizer is imported.
    seen = []

    def integer_check(M, S, label):
        seen.append(label)
        if label.startswith("leaf[0] "):
            # Prove M >= 4g I on the spin coordinates while also checking the
            # original matrix. The two constant/phase coordinates receive zero.
            a = 4 * SPIN_FLOOR
            new = [[z * a.denominator for z in row] for row in M]
            for i in range(2, len(M)):
                new[i][i] -= S * a.numerator
            prove_int_pd(new, S * a.denominator)
        else:
            prove_int_pd(M, S)
        return "integer Cholesky / exact Gershgorin", "0.0000000"

    def number(x, label):
        require(type(x) in (int, F), "invalid numeric value " + label)
        return F(x)

    def rational(x, label):
        return F(x) if type(x) is str else number(x, label)

    def weight(x, label):
        value = rational(x, label)
        require(value >= 0, "negative weight " + label)
        return value

    with ExitStack() as stack:
        for obj, name, fn in [
            (v4.v3, "exact_int_prove_pd", integer_check),
            (v4.v3, "require_finite_float", number),
            (v4.v3, "parse_nonneg_weight", weight),
            (v4.v3, "frac_strict_lower_float", lambda x: x),
            (v4, "_to_exact_frac", rational),
        ]:
            stack.enter_context(patch.object(obj, name, fn))
        # The source formats one optional diagnostic using float(). Keep that
        # exact too. All original claimed floors are still checked.
        stack.enter_context(patch.object(v4, "float", F, create=True))
        report = v4.verify_global_v4(src)
        require(
            len(seen) == 19 and sum(s.startswith("leaf[0] ") for s in seen) == 1,
            "strengthened matrix coverage",
        )
        return report


def check(src, v4, rep, cert, target):
    require(cert["format"] == 1 and 0 < target < F(1, 2), "format or target")
    require(len(rep["leaves"]) == len(src["leaves"]) == 19, "source leaf count")
    prev = F(0)
    count = 0
    worst = None
    for i, (leaf, r) in enumerate(zip(src["leaves"], rep["leaves"], strict=True)):
        lo, hi = r["h_lo_fr"], r["h_hi_fr"]
        require(lo == prev < hi <= 1, "full h cover")
        prev = hi
        if i == 0:
            require(
                lo == 0 and hi == F(3, 8000) and leaf["n"] == 500, "binding interval"
            )
            ms = prepare(
                leaf,
                r["cert_exact_fr"],
                v4.v3.compute_certified_pi_bounds(),
                cert["inner"],
                SPIN_FLOOR,
            )(target)
            worst = min(ms)
            require(worst > 0, "nonpositive R2 margin")
            count = len(ms)
        else:
            require(
                r["cert_v4_exact_fr"] >= target, "uncovered source interval " + str(i)
            )
    require(prev == 1, "right endpoint")
    return count, worst


def load(path):
    return json.loads(gzip.decompress(path.read_bytes()))


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--certificate", type=Path, default=HERE / "r2_certificate.json.gz")
    p.add_argument("--target", type=F)
    args = p.parse_args()
    start = monotonic_ns()
    cert = load(args.certificate)
    target = F(cert["target"]) if args.target is None else args.target
    src, v4 = pinned()
    rep = replay(src, v4)
    print(
        "PASS 3 SHA-256 pins, 19 exact integer matrix proofs; Samar floor",
        rep["global_floor25"],
        flush=True,
    )
    count, w = check(src, v4, rep, cert, target)
    print(
        "PASS entire h interval [0,1]; binding source leaf has",
        count,
        "central-lag pieces",
    )
    print("Minimum contradiction margin >=", v4.v3.frac_floor_decimal_str(w, 22))
    print("Certified", target, "=", v4.v3.frac_floor_decimal_str(target, 15))
    print("Elapsed", f"{(monotonic_ns() - start) // 1_000_000} ms")


if __name__ == "__main__":
    main()
