"""Recompute the coarser phase witness using the unmodified Round 3 integer evaluator."""
import base64
from fractions import Fraction
import json
import zlib

import verify_r3


def main():
    rows = json.loads(zlib.decompress(base64.b85decode(verify_r3.UPPER_DATA)))
    for _, kind, data in rows:
        if kind != "phase":
            continue
        _, shifts, terms, _ = data
        data[1] = [(a + b) // 2 for a, b in zip(shifts[::2], shifts[1::2])]
        data[2] = min(terms, 540)
        if terms == 432:
            data[3] = "2037/2000"
    upper, _ = verify_r3.upper_proof(rows, den=64, na=2048, bq=1024)
    if upper >= Fraction("1.404559033"):
        raise ArithmeticError("The rational upper endpoint misses the target.")
    print("Exact upper enclosure < 1.404559033")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    main()
