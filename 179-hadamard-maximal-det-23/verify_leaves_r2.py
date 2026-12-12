#!/usr/bin/env python3
"""Independent audit of the full order-23 square list.

This reads an output of the search. It tests exclusion of the listed Grams
and the 14 positive controls. It does not certify completeness of generation.
No primary verifier module or shared C++ header is used.
"""

import argparse
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import partial
import gzip
import hashlib
from itertools import islice
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from time import monotonic_ns

sys.dont_write_bytecode = True
if not __debug__:
    raise RuntimeError("Run without -O")

from mass_r2 import mass_check, type_check

ROOT = Path(__file__).resolve().parent
RECORD = 662671875
EXPECTED = "98bbe6216d3b4f02f7c5f92b9c71704420e1ebefe2ee6fd247aadfdbbefc3723"


def build(directory):
    cc = os.environ.get("CXX") or shutil.which("clang++") or shutil.which("g++")
    if not cc:
        raise RuntimeError("C++20 compiler required")
    env = dict(
        os.environ, TMPDIR=str(directory), CLANG_MODULE_CACHE_PATH=str(directory / "modules")
    )
    app = directory / "columns"
    subprocess.run(
        [cc, "-O3", "-std=c++20", "columns_r2.cpp", "-o", app], cwd=ROOT, env=env, check=True
    )
    return app


def gram(X):
    return tuple(tuple(sum(u * v for u, v in zip(x, y)) for x in X) for y in X)


def masks(X):
    ans = {sum((u != col[0]) << i for i, u in enumerate(col)) for col in zip(*X)}
    assert len(ans) == 23
    return ans


def examples():
    # The 14 representatives have the same row Gram before any further changes.
    rows = (ROOT / "designs_r2.txt").read_text().splitlines()
    data = [
        tuple(1 if a == "+" else -1 for a in v)
        for v in rows
        if len(v) == 23 and set(v) <= set("+-")
    ]
    assert len(data) == 14 * 23
    designs = [data[i : i + 23] for i in range(0, len(data), 23)]
    A = gram(designs[0])
    assert all(gram(X) == A for X in designs)
    assert all(x in (-1, 3, 23) for r in A for x in r)
    return A, designs


def geometry_check(witnesses):
    """Use actual 0-1 coordinates for every distinguished column."""
    A, designs = witnesses
    data = Counter()
    for X in designs:
        words = [sum((x < 0) << j for j, x in enumerate(r)) for r in X]
        for j, v in enumerate(zip(*X)):
            # Relative signs to the distinguished column. Bit j is zero
            # throughout, so retaining it has no effect on a distance.
            rows = [r ^ ((1 << 23) - 1 if v[i] < 0 else 0) for i, r in enumerate(words)]
            assert all(not ((r >> j) & 1) for r in rows)
            D = [[(r ^ s).bit_count() for s in rows] for r in rows]
            assert all(
                2 * D[i][h] == 23 - v[i] * A[i][h] * v[h] for i in range(23) for h in range(23)
            )
            # Gram of the differences from vertex zero via polarization.
            assert all((D[0][i] + D[0][h] - D[i][h]) % 2 == 0 for i in range(23) for h in range(23))
            B = [[(D[0][i] + D[0][h] - D[i][h]) // 2 for h in range(1, 23)] for i in range(1, 23)]
            last = 1
            for i in range(22):
                pivot = B[i][i]
                assert pivot > 0
                for a in range(i + 1, 22):
                    for b in range(i + 1, 22):
                        v0 = pivot * B[a][b] - B[a][i] * B[i][b]
                        B[a][b], rem = divmod(v0, last)
                        assert not rem
                last = pivot
            assert last == RECORD**2
            data[tuple(sorted(tuple(sorted(d)) for d in D))] += 1
    patterns = []
    for key, count in data.items():
        edges = Counter(x for d in key for x in d)
        assert set(edges) == {0, 10, 11, 12, 13} and edges[0] == 23
        assert all(edges[x] % 2 == 0 for x in range(10, 14))
        patterns.append((count, len(set(key)), tuple(edges[x] // 2 for x in range(10, 14))))
    assert sorted(patterns) == [
        (42, 10, (27, 108, 100, 18)),
        (84, 10, (24, 111, 97, 21)),
        (84, 11, (28, 103, 105, 17)),
        (112, 8, (24, 111, 97, 21)),
    ]
    print("CUBE: 322 rooted designs, four distance profiles", sorted(patterns), flush=True)


def reference_row(G):
    bits = [sum((v > 0) << j for j, v in enumerate(row)) for row in G]
    return ("S %d 0 %s\n" % (RECORD, " ".join(map(str, bits)))).encode("ascii")


def exhibit(row, raw, witnesses):
    A, designs = witnesses
    _, root, depth, *words = row.split()
    assert int(root) == RECORD and int(depth) == 0 and len(words) == 23
    G = tuple(
        tuple(23 if j == i else 3 if (int(u) >> j) & 1 else -1 for j in range(23))
        for i, u in enumerate(words)
    )
    # Find an actual full permutation. Only affirmative matches can pass.
    candidates = [{i for i, r in enumerate(A) if sorted(r) == sorted(s)} for s in G]

    def match(left, perm):
        if not left:
            return [perm[i] for i in range(23)]

        def choices(i):
            return [
                v
                for v in candidates[i]
                if v not in perm.values() and all(A[v][b] == G[i][j] for j, b in perm.items())
            ]

        V, i = min(((choices(i), i) for i in left), key=lambda p: len(p[0]))
        for v in V:
            out = match(left - {i}, {**perm, i: v})
            if out is not None:
                return out
        return None

    order = match(set(range(23)), {})
    assert order is not None and sorted(order) == list(range(23))
    for X in designs:
        reordered = [X[i] for i in order]
        assert gram(reordered) == G and masks(reordered) <= raw


def audit_batch(app, witnesses, block, *, reference=False):
    res = subprocess.run(
        [app, "23"], cwd=ROOT, input=b"".join(block), stdout=subprocess.PIPE, check=True
    )
    hist = Counter()
    for pos, (row, line) in enumerate(zip(block, res.stdout.splitlines(), strict=True), 1):
        index, k, reason, size, r, *raw = line.split()
        assert int(index) == pos and row.startswith(b"S " + k + b" ") and int(k) >= RECORD
        assert reason in (b"none", b"few", b"span", b"neighborhood", b"live")
        if reason == b"live":
            cols = set(map(int, raw))
            assert len(cols) == len(raw) == int(size) == 1382 and int(r) == 20, (row, len(cols))
            exhibit(row, cols, witnesses)
            if reference:
                type_check(witnesses[0], cols)
        else:
            assert not raw
        hist[reason.decode("ascii")] += 1
    return hist


def cutoff_counts(hist):
    """Count all graphs in the primary archive by root and exceptional depth."""
    roots = sorted({k for k, depth in hist})
    assert roots[0] == RECORD and len(roots) > 1
    print("SMALLEST STRICT ROOT", roots[1], "LARGEST ROOT", roots[-1])
    for cut, expected in (
        (690000000, 30),
        (685000000, 114),
        (680000000, 770),
        (675000000, 4414),
        (670000000, None),
        (665000000, None),
        (663000000, None),
        (RECORD, None),
    ):
        depths = [
            sum(count for (k, e), count in hist.items() if k > cut and e == d) for d in range(3)
        ]
        if expected is not None:
            assert sum(depths) == expected
        print(
            "ABOVE",
            cut,
            "graphs",
            sum(depths),
            "roots",
            sum(k > cut for k in roots),
            "depths",
            *depths,
        )
    eq = [hist[RECORD, d] for d in range(3)]
    print("EQUAL", RECORD, "graphs", sum(eq), "depths", *eq)


def audit(app, rows, workers, check_digest, *, equality):
    witnesses = examples()
    test = partial(audit_batch, app, witnesses)
    geometry_check(witnesses)
    mass_check(witnesses[1])
    assert test([reference_row(witnesses[0])], reference=True) == {"live": 1}
    print("POSITIVE: all 14 designs are covered by 1,382 individual columns", flush=True)
    count = 0
    sha = hashlib.sha256()
    histogram = Counter()
    distribution = Counter()
    start = monotonic_ns()
    rows = iter(rows)
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while True:
            batch = list(islice(rows, workers * 8192))
            if not batch:
                break
            sha.update(b"".join(batch))
            if equality:
                for line in batch:
                    tag, root, depth, _ = line.split(None, 3)
                    assert tag == b"S" and int(root) >= RECORD and 0 <= int(depth) <= 2
                    distribution[int(root), int(depth)] += 1
            count += len(batch)
            for values in pool.map(test, (batch[i : i + 8192] for i in range(0, len(batch), 8192))):
                histogram.update(values)
            print(
                "RAW COLUMNS checked", count, "ms", (monotonic_ns() - start) // 1000000, flush=True
            )
    print("SHA256", sha.hexdigest())
    print("RAW COLUMNS", count, dict(sorted(histogram.items())))
    assert count > 0 and count == sum(histogram.values()) and histogram["live"] == int(equality)
    assert sha.hexdigest() == check_digest
    if equality:
        assert sum(distribution.values()) == count
        cutoff_counts(distribution)
    print("INDEPENDENT SIGN AUDIT PASS", flush=True)
    return histogram


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, choices=range(1, 9), default=4)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(dir=ROOT, prefix=".audit-leaves-") as work:
        app = build(Path(work))
        with gzip.open(ROOT / "squares_r2.txt.gz", "rb") as rows:
            audit(app, rows, args.workers, EXPECTED, equality=True)


if __name__ == "__main__":
    main()
