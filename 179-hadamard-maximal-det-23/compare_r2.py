#!/usr/bin/env python3
"""Compare the two order-23 archives as actual sets of weighted graphs.

This is an output comparison. The exhaustive generators do not read either
archive. The default comparison also explains every difference by exhibiting
a finite-field obstruction on a principal submatrix of the extra graph.
"""

import argparse
from collections import Counter
import gzip
from hashlib import sha256
from itertools import combinations, islice
from concurrent.futures import ProcessPoolExecutor
from contextlib import nullcontext
from functools import partial
from pathlib import Path
import sys
from time import monotonic_ns

sys.dont_write_bytecode = True
if not __debug__:
    raise RuntimeError("Run without -O")

from rank_r2 import rank_obstruction, greedy_chain, fails
from signs_r2 import decode, gram_key

HERE = Path(__file__).resolve().parent
RECORD = 662671875


def extended_obstruction(A, k):
    """Try the four extra partial Grams, on an arbitrary maximal chain.

    A rejection is certified on the actual submatrix using full mod-five
    elimination and the largest applicable bound of Lemma 4.
    """
    for ids, extra, d in greedy_chain(A, k):
        if len(ids) in (20, 21):
            for v in extra:
                if fails(A, ids + (v,), ()):
                    return len(ids) + 1
        if fails(A, ids, extra):
            return len(ids)
    # A sampled path or a tied choice may have used other deleted rows.
    # A failed dimension inequality on any induced submatrix suffices.
    for j in (22, 21):
        for ids in combinations(range(23), j):
            if fails(A, ids, ()):
                return j
    return 0


def digest(keys):
    h = sha256()
    for k, g in sorted(keys):
        h.update(k.to_bytes(4, "big") + len(g).to_bytes(2, "big") + g)
    return h.hexdigest()


def batch_map(function, items, pool, workers):
    """Bound the amount of input in flight, retaining its exact order."""
    src = iter(items)
    while True:
        batch = [list(islice(src, 1024)) for _ in range(2 * workers)]
        batch = [b for b in batch if b]
        if not batch:
            break
        values = pool.map(function, batch) if pool else map(function, batch)
        for block, result in zip(batch, values, strict=True):
            yield block, result


def keys_of(block):
    rows = []
    for line in block:
        k, A = decode(23, line)
        assert k >= RECORD and 0 <= int(line.split(maxsplit=3)[2]) <= 2
        rows.append((k, gram_key(A)))
    return rows


def squares(path, pool, workers):
    compressed = path.suffix == ".gz"
    with (gzip.open if compressed else open)(path, "rb") as f:

        def records():
            for line in f:
                if line.startswith(b"S "):
                    yield line
                else:
                    assert not compressed

        for lines, keys in batch_map(keys_of, records(), pool, workers):
            yield from zip(lines, keys, strict=True)


def exclusions(block, primary_only):
    reasons = Counter()
    for line in block:
        k, A = decode(23, line)
        if primary_only:
            bad = extended_obstruction(A, k)
            assert bad in (19, 20, 21, 22), (k, line)
        else:
            bad = rank_obstruction(A, k)
            assert bad in (19, 20, 21), (k, line)
        reasons[bad] += 1
    return reasons


def explain(rows, primary_only, pool, workers, start):
    fun = partial(exclusions, primary_only=primary_only)
    counts = Counter()
    n = 0
    for block, partial_counts in batch_map(fun, rows, pool, workers):
        assert len(block) == sum(partial_counts.values())
        counts.update(partial_counts)
        n += len(block)
        if n // 25000 != (n - len(block)) // 25000:
            print(
                "RECHECKED",
                n,
                "first only" if primary_only else "second only",
                "ms",
                (monotonic_ns() - start) // 10**6,
                flush=True,
            )
    return counts


def summary(name, keys, count, h):
    assert len(keys) > 0
    print(name, "descriptions", count, "keys", len(keys), "roots", len({k for k, g in keys}))
    print("RAW sha256", h.hexdigest())
    print("CANONICAL sha256", digest(keys), flush=True)


def compare(first, second, identical, pool=None, workers=1):
    start = monotonic_ns()
    archive = {}
    h = sha256()
    count = 0
    for line, key in squares(first, pool, workers):
        h.update(line)
        count += 1
        archive[key] = line
    left = set(archive)
    summary(first.name, left, count, h)
    if not identical:
        assert len(left) == count and min(k for k, g in left) == RECORD

    right = set()
    more = []
    h = sha256()
    count = 0
    for line, key in squares(second, pool, workers):
        h.update(line)
        count += 1
        if key in right:
            continue
        right.add(key)
        if key not in left:
            assert not identical, (key[0], line)
            more.append(line)
        if len(right) % 50000 == 0:
            print(
                "COMPARED", len(right), "unique, ms", (monotonic_ns() - start) // 10**6, flush=True
            )
    summary(second.name, right, count, h)
    lost = explain(more, False, pool, workers, start)
    assert sum(lost.values()) == len(right - left)
    if identical:
        assert left == right
    else:
        assert min(k for k, g in right) == RECORD
    extra = explain((archive[k] for k in sorted(left - right)), True, pool, workers, start)
    assert sum(extra.values()) == len(left - right)
    print(
        "INTERSECTION",
        len(left & right),
        "FIRST ONLY",
        len(left - right),
        "SECOND ONLY",
        len(right - left),
    )
    print("FIRST ONLY dimension exclusions by order", dict(sorted(extra.items())))
    print("SECOND ONLY dimension exclusions by order", dict(sorted(lost.items())))
    for cut in (690000000, 685000000, 680000000, 675000000, 670000000, 665000000, RECORD):
        a = sum(k > cut for k, g in left)
        b = sum(k > cut for k, g in right)
        print("DISTINCT above", cut, a, b)
    print("EQUAL to record", sum(k == RECORD for k, g in left), sum(k == RECORD for k, g in right))
    print("GRAPH COMPARISON PASS ms", (monotonic_ns() - start) // 10**6)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("first", nargs="?", type=Path, default=HERE / "squares_r2.txt.gz")
    p.add_argument("second", nargs="?", type=Path, default=HERE / "squares_alt_r2.txt.gz")
    p.add_argument("--identical", action="store_true", help="require equality at a common cutoff")
    p.add_argument("--workers", type=int, choices=range(1, 9), default=6)
    args = p.parse_args()
    with (
        ProcessPoolExecutor(max_workers=args.workers) if args.workers > 1 else nullcontext() as pool
    ):
        compare(args.first, args.second, args.identical, pool, args.workers)
