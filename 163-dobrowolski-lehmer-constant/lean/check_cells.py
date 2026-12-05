"""Replay the exported prime-only low-degree cells, using R2's rational bounds.

For x >= 5 the profile is convex. With the branch and
discriminant floor fixed, the lower bound for log M is affine in x.
The two endpoint comparisons therefore hold throughout the cell.
"""
import json
from pathlib import Path
from math import isqrt
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import verify_r2 as r2


def prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))


def replay():
    data = json.loads((HERE / "finite_cells.json").read_text())
    scale = r2.U
    assert scale == data["scale"]
    witnesses = {}
    for idx, pairs in data["profile_weights"].items():
        weights = dict(pairs)
        assert len(weights) == len(pairs) and 1 in weights
        assert all(type(v) is int and v > 0 for v in weights.values())
        primes = [p for p in weights if p != 1]
        assert all(prime(p) for p in primes)
        witnesses[int(idx)] = r2.witness(weights, [(1, p, p, 1) for p in primes])

    previous = scale // 2
    lows, measures = [], []
    for a, b, idx, branch in data["cells"]:
        assert a == previous and a < b and not a < 5*scale < b
        previous = b
        w = witnesses[idx]
        den = 2*w.mass*w.height*scale
        if branch == "ordinary":
            delta = r2.r1.disc_floor(a)
        else:
            assert branch == "merged"
            delta, slope = r2.fields(a, False)
            den += r2.merge_cost(w, slope)
        assert den > 0
        intercept = w.intercept + w.q*delta
        left = (intercept-w.q*a)*scale//den
        right = (intercept-w.q*b)*scale//den
        assert left >= right > 0
        profile_a = r2.r1.profile_upper(a)
        if a >= 5*scale:
            coeff = min(left*scale//profile_a, right*scale//r2.r1.profile_upper(b))
        else:
            coeff = right*scale//profile_a
        factor = scale + right//2 + right**2//(6*scale) + right**3//(24*scale**2)
        companion = coeff*factor//scale
        assert coeff > 66012*scale//100000 and companion > 66190*scale//100000
        lows.append(coeff)
        measures.append(companion)
    assert previous == 80*scale
    print(f"{len(lows)} contiguous cells; {len(witnesses)} prime-only profiles")
    print("Lowest log coefficient:", r2.r1.decimal_string(min(lows)))
    print("Lowest measure coefficient:", r2.r1.decimal_string(min(measures)))


if __name__ == "__main__":
    replay()
