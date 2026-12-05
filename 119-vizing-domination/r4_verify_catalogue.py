"""Replay rational proof chains, then certify their union covers the full parameter band."""

from concurrent.futures import ProcessPoolExecutor
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
import importlib
from r4_pack import unpack
from r4_proof import replay_node
from r4_coverage import verify as verify_coverage


@lru_cache(maxsize=1)
def forest(module):
    d = importlib.import_module(module)
    target = F(d.TARGET)
    nodes = []
    kids = defaultdict(list)
    if not F(2, 3) <= target <= F(71, 100):
        raise ValueError("unsupported universal coefficient")
    for i, (raw, parent, coords, blob) in enumerate(d.NODES):
        t = F(raw)
        b = tuple(map(F, coords))
        a, h, c, u = b
        if not target <= t <= F(71, 100) or not (0 <= a <= h <= t and 0 <= c <= u <= t):
            raise ValueError("invalid rectangle or slice")
        if (
            type(parent) is not int
            or not -1 <= parent < i
            or type(blob) is not int
            or not 0 <= blob < len(d.BLOBS)
        ):
            raise ValueError("invalid proof reference")
        if parent >= 0:
            s, v, _ = nodes[parent]
            if s != t or not (v[0] <= a <= h <= v[1] and v[2] <= c <= u <= v[3]):
                raise ValueError("invalid inherited bounds")
        nodes.append((t, b, blob))
        kids[parent].append(i)
    return d, nodes, kids


def root_job(job):
    module, root = job
    data, nodes, kids = forest(module)
    rejections = []
    visited = 0
    stack = [(root, {})]
    while stack:
        i, ref = stack.pop()
        t, b, blob = nodes[i]
        visited += 1
        closed, updated = replay_node(b, t, ref, unpack(data.BLOBS[blob]))
        if closed:
            if kids[i]:
                raise ValueError("contradiction with descendants")
            rejections.append((b, t))
        else:
            if not kids[i]:
                raise ValueError("unused partial proof")
            stack.extend((j, updated) for j in kids[i])
    return rejections, visited


def run(module, workers):
    data, nodes, kids = forest(module)
    target = F(data.TARGET)
    leaves = []
    seen = 0
    with ProcessPoolExecutor(workers) as pool:
        for accepted, n in pool.map(root_job, [(module, r) for r in kids[-1]]):
            leaves.extend(accepted)
            seen += n
    if seen != len(nodes):
        raise ValueError("disconnected proof")
    slabs = verify_coverage([box for box, rate in leaves], target)
    print(
        "global rational bound",
        target,
        "exact Farkas nodes",
        seen,
        "rejected rectangles",
        len(leaves),
        "verified vertical slabs",
        slabs,
        flush=True,
    )
    if hasattr(data, "MIN_PACKING"):
        floor = F(data.MIN_PACKING)
        milestone = F(7, 10)
        high = [box for box, rate in leaves if rate >= milestone]
        restricted = verify_coverage(high, milestone, floor)
        print(
            "conditional rational bound",
            milestone,
            "for both packing ratios at least",
            floor,
            "rejected milestone rectangles",
            len(high),
            "verified vertical slabs",
            restricted,
            flush=True,
        )
    if hasattr(data, "LARGER_PACKING"):
        floor = F(data.LARGER_PACKING)
        milestone = F(7, 10)
        high = [box for box, rate in leaves if rate >= milestone]
        verify_coverage(high, milestone, larger_floor=floor)
        print(
            "conditional rational bound",
            milestone,
            "when either packing ratio is at least",
            floor,
            flush=True,
        )
    return target


if __name__ == "__main__":
    import sys

    if not __debug__:
        raise RuntimeError("enable assertions")
    run(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 6)
