"""Replay a six-row complex Grothendieck witness with the original integer evaluator."""
import base64
from fractions import Fraction
import json
import zlib

import verify_r3


def witness():
    original = json.loads(zlib.decompress(base64.b85decode(verify_r3.UPPER_DATA)))
    def phase_row(index, weight):
        _, kind, data = original[index]
        parameters, shifts, terms, radius = data
        coarse = [(a + b) // 2 for a, b in zip(shifts[::2], shifts[1::2])]
        return weight, kind, (parameters, coarse, min(terms, 610), radius)

    return [
        (220340747, "pure", original[19][2]),
        phase_row(21, 359653641740),
        phase_row(22, 475797875439),
        phase_row(23, 163940936912),
        (183232286, "pure", ["15/16", "0", "0", "0", "0", "0", "0", "0", "-1/16"]),
        (203972876, "pure", ["0", "-3/4", "0", "-1/4"]),
    ]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    upper, _ = verify_r3.upper_proof(witness(), den=64, na=2048, bq=1024)
    if upper >= Fraction("1.404570"):
        raise ArithmeticError(f"The exact enclosure misses the target at {float(upper)}.")
    print("Exact upper enclosure < 1.404570")
