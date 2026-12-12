#!/usr/bin/env python3
"""Check the supplementary theorems without repeating the Gram searches."""

import sys
import subprocess
from pathlib import Path

sys.dont_write_bytecode = True
if not __debug__:
    raise RuntimeError("Run without -O")

from anchor_r2 import check_anchors
from arithmetic_r2 import check_arithmetic
from bounds_r2 import check_bounds
from classify_r2 import binary_orbits, catalogue, classify, geometry
from exceptional_r2 import check_exceptions
from mass_r2 import mass_check
from nonblock_r2 import check_nonblock
from rank_span_r2 import check_span
from uniform_r2 import check_gap


def check_more(witness, record, det):
    check_bounds()
    check_exceptions()
    check_anchors()
    check_span()
    check_nonblock()
    check_gap()
    check_arithmetic()
    X = [[1 if t == "+" else -1 for t in r] for r in witness.splitlines()]
    X = [[v * (-1) ** r.count(-1) for v in r] for r in X]
    assert abs(det(X)) == record * 2**22
    classes = classify(X, record)
    binary_orbits(classes)
    geometry(classes, record)
    mass_check([X for X, o, t in classes])
    assert all(abs(det(Y)) == record * 2**22 for Y, o, t in classes)
    assert (Path(__file__).parent / "designs_r2.txt").read_text() == catalogue(classes)
    # These are also usable as individual checks. Run their ordinary
    # entry points so that they get the same inputs in either invocation.
    for script in (
        "limit_r2.py",
        "bridge_r2.py",
        "parity_r2.py",
        "decompositions_r2.py",
        "sharp_r2.py",
    ):
        subprocess.run(
            [sys.executable, "-B", script], cwd=Path(__file__).resolve().parent, check=True
        )
    print("SUPPLEMENTARY THEOREMS PASS", flush=True)


if __name__ == "__main__":
    from verify_r2 import RECORD, WITNESSES, det
    from stability_r2 import check_stability

    check_stability()
    check_more(WITNESSES[23], RECORD, det)
