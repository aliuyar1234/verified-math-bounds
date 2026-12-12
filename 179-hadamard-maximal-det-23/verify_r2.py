#!/usr/bin/env python3
"""Track 179. Exact replay from C++ sources and standard-library Python.

C++20 and GMP required. Lean checks run if a local Lean executable exists.
The inputs are the included sources. No log or Stage 1 file is read.
"""

import sys

sys.dont_write_bytecode = True
if not __debug__:
    raise RuntimeError("Run without -O")

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache, partial
from concurrent.futures import ProcessPoolExecutor
from contextlib import nullcontext
import hashlib
import gzip
from itertools import permutations
from math import isqrt, prod
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from time import monotonic_ns

from rank_r2 import check_rank_constants, rank_obstruction
from verify_more_r2 import check_more
from compare_r2 import extended_obstruction, digest as key_digest
from signs_r2 import (
    packed_types,
    divided,
    compress,
    compressed_inverse,
    decode,
    filter_types,
    gram,
    gram_key,
    multiplicities,
    solve,
    types_for,
    simple_types,
)
from stability_r2 import block, check_stability, hilbert

ROOT = Path(__file__).resolve().parent
RECORD = 662671875
STAGE1 = 690000000
TARGET = RECORD
OPT = {15: 25515, 19: 3411968, 23: RECORD}
PEAK = 479110748291015625
PRIMES = tuple(p for p in range(2, 132) if all(p % q for q in range(2, isqrt(p) + 1)))
assert len(PRIMES) == 32

# 15 from our reconstruction. 19 is Brent et al. R1. 23 is Orrick et al.
WITNESSES = {
    15: """+--+++++-+--++-
+--++++-+-+-+-+
+--+++-++--+-++
-+-+++------+++
+--------++++++
--+++-+--+++-++
--++-+-+-++++-+
--+-++--++++++-
-+-+--+++-++++-
-+--+-++++-++-+
-+---++++++--++
--+---+++---+++
---+----++-----
----+--+--+----
-----++----+---""",
    19: """+------++++++++++++
-+---------++-++-++
--+-------+-++-++-+
---+------++-++-++-
----+--++++---+---+
-----+-+++-+---++--
------++++--++---+-
++++----+++----+-+-
++++---+-+-+-+----+
++++---++---+-+-+--
++---+++--+--+++---
+-+-+-+-+--+-+++---
+--+++---+--++++---
++--++--+----+--+++
+-+--++--+----+-+++
+--++-++-------++++
++--+-+--++++---+--
+-+-++-+--+++----+-
+--+-++-+-+++-----+""",
    23: """+-+----++----++++++++++
-++--++----++--++++++++
++-++----++----++++++++
--++---++++++--++--++--
--+-+--++++++----++--++
-+-----+++------++--++-
-+-----++-+----+--++--+
+--++++++--+---+--+-++-
+--++++++---+---++-+--+
--++++----------+-++-+-
--+++-+--------+-+--+-+
-+-++--+---+++++-+-+-+-
-+-++---+--++++-+-+-+-+
+----------+++---++++--
+----------++-+++----++
++++--++--++--+-+++----
++++-+--++--+-++-++----
+++-++--+-++-+-+++-----
+++-+-++-+--++-++-+----
++++--+-++-+-+-----+-++
++++-+-+--+-++------+++
+++-++-+-+-+--+----++-+
+++-+-+-+-+-+-+----+++-""",
}


def det(A, trace=None):
    """Integer Bareiss with row pivoting. Trace used only for positive definite A."""
    b = [list(r) for r in A]
    n = len(b)
    d = sign = 1
    for i in range(n):
        if not b[i][i]:
            assert trace is None
            j = next((j for j in range(i + 1, n) if b[j][i]), None)
            if j is None:
                return 0
            b[i], b[j] = b[j], b[i]
            sign = -sign
        e = b[i][i]
        if trace is not None:
            assert e > 0 and e % 4**i == 0
            trace.append(e // 4**i)
        for j in range(i + 1, n):
            v = b[j][i]
            for k in range(i + 1, n):
                b[j][k], rem = divmod(b[j][k] * e - v * b[i][k], d)
                assert not rem
        d = e
    return sign * d


def parts(n, largest=23):
    if n == 0:
        yield ()
    for i in range(min(n, largest), 0, -1):
        for p in parts(n - i, i):
            yield (i,) + p


@lru_cache(None)
def maxima(n):
    return [max(block(n, p) for p in parts(k)) for k in range(n + 1)]


def local_obstruction(A, k):
    """Whole-form test independent of the C++ test before the last two rows."""
    n = len(A)
    v = []
    assert det(A, v) == k * k * 4 ** (n - 1)
    for p in PRIMES:
        # An integral unimodular form at an odd prime has an orthogonal
        # unit basis (and Hasse invariant +1).
        if p > 2 and k % p:
            continue
        if prod(hilbert(a, -b, p) for a, b in zip(v, v[1:])) < 0:
            return p
    return 0


def check_witness(n):
    input_rows = WITNESSES[n].splitlines()
    assert len(input_rows) == n and all(len(r) == n and set(r) <= set("+-") for r in input_rows)
    X = [[1 if t == "+" else -1 for t in r] for r in input_rows]
    k = OPT[n]
    assert abs(det(X)) == k * 2 ** (n - 1)
    norm = [[v * row[0] * X[0][j] * X[0][0] for j, v in enumerate(row)] for row in X]
    assert abs(det([[(1 - v) // 2 for v in r[1:]] for r in norm[1:]])) == k
    X = [[v * (-1) ** r.count(-1) for v in r] for r in X]
    G = gram(X)
    assert not local_obstruction(G, k)
    assert all(v % 4 == 3 for r in G for v in r)
    if n == 23:
        assert not rank_obstruction(G, k) and not extended_obstruction(G, k)
    if n == 23:
        assert Counter(x for row in G for x in row) == {23: 23, 3: 90, -1: 416}
    sz, H, groups = compress(G)
    R = compressed_inverse(sz, H, k)
    reason, data = filter_types(sz, H, R, k)
    assert reason == "live"
    types, images, products, goal, compat, live = data
    assert {min(t, tuple(-u for u in t)) for t, v in simple_types(R, sz, k)} == {
        min(t, tuple(-u for u in t)) for t in types
    }
    ids = []
    for col in zip(*X):
        b = tuple(sum(col[i] for i in group) for group in groups)
        if b not in types:
            b = tuple(-x for x in b)
        i = types.index(b)
        assert i in live and all(j in compat[i] for j in ids)
        ids.append(i)
    assert tuple(sorted(Counter(ids).items())) in set(multiplicities(sz, data))
    reason, Y = solve(G, k)
    assert reason == "witness" and gram(Y) == G and abs(det(Y)) == k * 2 ** (n - 1)
    print("POSITIVE CONTROL", n, k, "types", len(types), "live", len(live), "Gram rebuilt")
    return gram_key(G)


def inward(n, T, delta=F(3, 5)):
    B = F(maxima(n)[-3], 4 ** (n - 1))
    return T + 4 * (T - ((n - 3 - delta) ** 2 - 4) * B) / (n - 5 - delta)


def analytic():
    # The eigenvalue, inward-move and cloning inequalities use all minors,
    # even when the determinant of a partial graph is not a square.
    for n, k in OPT.items():
        U = maxima(n)
        L = (k * k - 1) * 4 ** (n - 1)
        j = n - 2
        a = n - 3
        assert all(
            F(U[i], U[i - 1]) >= a + F(3 * a, a + 3 * (i - 1)) > a + F(1, 2)
            for i in range(1, n + 1)
        )
        assert F(L, U[j]) > a * a - 4 > (a - F(4, n)) ** 2
        assert F(L, U[j]) > (n - 5) ** 2
        l = F(10 * j, 3)
        assert l > n and l * ((n * j - l) / (j - 1)) ** (j - 1) * n * n < L
        assert 4 * j / l == F(6, 5)
        for delta in (F(0), F(3, 5)):
            for u in range(-4, 6):
                f = (n - delta + u) ** 2 - (5 + u) ** 2
                assert (n - 5 - delta) * 8 * (3 + u) == 4 * (f - ((a - delta) ** 2 - 4))
        if n < 23:
            assert inward(n, k * k - 1) * 4 ** (n - 1) > U[n]
        # All intermediate determinant and cofactor sizes for the pair
        # search, including potentially negative failed leaf determinants.
        v = [4] + [U[i] // 4 ** (i - 1) for i in range(1, n + 1)]
        assert all(v[i] * 4 ** (i - 1) == U[i] for i in range(1, n + 1))
        for i in range(1, n - 1):
            bound = F(n * v[i], 4) + F(49 * i * i * v[i - 1], 16)
            assert bound + (7 * i + 4) * v[i - 1] < 2**63 and 3 * i * v[i - 1] < 2**63
        assert (n - 2) * v[n - 2] * 3 < 2**63 and v[n] < 2**60
        assert n ** (n - 2) < 2**127
        assert isqrt(U[n]) // 2 ** (n - 1) == {15: 26284, 19: 3499393, 23: 711034613}[n]
    U = maxima(23)
    assert U[-3:] == [
        19351404648857600000000000000,
        414861628538880000000000000000,
        8894085385420800000000000000000,
    ]
    assert isqrt(20 * U[-2]) // 2**22 == 686762743
    assert 399 * U[-3] < (RECORD**2 - 1) * 4**22 < 400 * U[-3]
    assert F(RECORD**2 * 4**22, U[-3]) == F(1798692921, 4505600)
    assert 695000000**2 < inward(23, STAGE1**2)
    assert 695000000**2 > PEAK and isqrt(PEAK) == 692178263
    assert 23 * 22 // 2 * 52381 == 13252393
    assert 699323635 - STAGE1 == 9323635
    for d, threshold, depth in [(F(0), 686439876, 14), (F(3, 5), 682727865, 5)]:
        assert inward(23, (threshold - 1) ** 2, d) < PEAK <= inward(23, threshold**2, d)
        v = F(RECORD * RECORD - 1)
        for j in range(depth + 1):
            assert v * 4**22 <= U[-1]
            v = inward(23, v, d)
        assert v * 4**22 > U[-1]
    # One correction of magnitude >=9 would still be exceptional and
    # already exceed the maximal possible exceptional determinant.
    assert 23**2 - 9**2 == 448 and 448 - 28 * 7 == 252
    repeat = F(RECORD**2 - 1) + F(2, 7) * (RECORD**2 - 1 - 252 * F(U[-3], 4**22))
    assert isqrt(int(repeat)) == 696707165 and repeat > PEAK
    assert (
        max(
            isqrt(block(19, p)) // 2**18
            for p in parts(19)
            if isqrt(block(19, p)) ** 2 == block(19, p)
        )
        == 3360000
        < OPT[19]
    )
    print(
        "ANALYTIC: order bounds, clone, outward recurrence, depths 14 and 5, alphabet, integer ranges"
    )


def exact_controls():
    # Verify a full set of outward changes directly, without graph data
    # or the compiled division scheme. Also test a second step and a repeat.
    labels = [i for i, size in enumerate((4, 4, 4, 4, 4, 3)) for _ in range(size)]
    A = [
        [23 if i == j else 3 if u == v else -1 for j, v in enumerate(labels)]
        for i, u in enumerate(labels)
    ]
    assert det(A) == maxima(23)[23]

    def outward(G):
        n = len(G)
        den = 4 ** (n - 1)
        d = divided(det(G), den)
        # Exact Gaussian elimination over rationals.
        b = [[F(a) for a in row] + [F(i == j) for j in range(n)] for i, row in enumerate(G)]
        for i in range(n):
            x = b[i][i]
            b[i] = [a / x for a in b[i]]
            for j in range(n):
                if i != j:
                    b[j] = [a - b[j][i] * v for a, v in zip(b[j], b[i])]
        K = [[x * 4 * d for x in row[n:]] for row in b]
        assert all(x.denominator == 1 for row in K for x in row)
        vals = []
        for i in range(n):
            for j in range(i):
                eta = 1 if G[i][j] > 0 else -1
                H = [r[:] for r in G]
                H[i][j] = H[j][i] = G[i][j] + 4 * eta
                trial = d + 2 * eta * K[i][j] - (K[i][i] * K[j][j] - K[i][j] ** 2) / d
                assert trial == divided(det(H), den)
                vals.append((trial, i, j))
        return max(vals)

    peak, i, j = outward(A)
    assert peak == PEAK
    A[i][j] = A[j][i] = A[i][j] + (4 if A[i][j] > 0 else -4)
    second = outward(A)[0]
    assert second < PEAK
    for n in OPT:
        h = (n + 1) // 4
        # Exact bounds for the signed 64/128-bit calculations in the
        # component, inverse and prefix routines. See the report.
        assert 4 * h**n < 2**63 and 32 * h ** (2 * n) < 2**127
        assert 4 * (n - 1) * h ** (n - 2) < 2**63
        assert 4 * (n - 1) ** 2 * h ** (n - 3) < 2**63
        assert 2**n < 2**32
        assert 1009 > n and all(1009 % p for p in range(2, 32))
    print(
        "DIRECT: 506 rank-two trials including repetition; peak",
        peak,
        "second from that parent",
        second,
    )


def small_graphs(n, threshold, listed):
    """Labelled graphs through size six, using exact permutation orbits."""
    h = (n + 1) // 4
    pads = {}
    for f in range(1, 7):
        rem = n - f
        pads[f] = []
        for p in parts(rem):
            x = prod((h - 1) ** (t - 1) * (h - 1 + t) for t in p)
            w = sum(t * (x // (h - 1 + t)) for t in p)
            pads[f].append((x, 4 * x - w))
    totals = []
    for f in range(1, 7):
        pairs = [(i, j) for i in range(f) for j in range(i)]
        full = (1 << f) - 1
        edges = {p: 1 << l for l, p in enumerate(pairs)}
        maps = [
            [edges[max(p[i], p[j]), min(p[i], p[j])] for i, j in pairs]
            for p in permutations(range(f))
        ]

        def orbit(mask):
            on = [i for i in range(len(pairs)) if mask >> i & 1]
            return {sum(m[i] for i in on) for m in maps}

        def high(g):
            B = [[h if i == j else (v >> j) & 1 for j in range(f)] for i, v in enumerate(g)]
            m = det(B)
            d = det([[4 * x - 1 for x in row] for row in B]) // 4 ** (f - 1)
            w = 4 * m - d
            assert m > 0 and d > 0
            return max(m * b - w * x for x, b in pads[f]) > threshold, m, w

        got = set()
        for m, w, g in listed[f]:
            assert high(g) == (True, m, w)
            mask = sum(1 << l for l, (i, j) in enumerate(pairs) if g[i] >> j & 1)
            assert mask not in got
            got.update(orbit(mask))
        found = set()
        handled = set()
        for mask in range(1 << len(pairs)):
            if mask in handled:
                continue
            orb = orbit(mask)
            handled.update(orb)
            g = [1 << i for i in range(f)]
            for l, (i, j) in enumerate(pairs):
                if mask >> l & 1:
                    g[i] |= 1 << j
                    g[j] |= 1 << i
            seen = 1
            for _ in range(f):
                for i in range(f):
                    if seen >> i & 1:
                        seen |= g[i]
            if seen == full and high(g)[0]:
                found.update(orb)
        assert len(handled) == 1 << len(pairs) and got == found
        totals.append(len(found))
    print("BRUTE FORCE", n, "admitted labelled connected graphs", totals)


def run_lean():
    candidates = [
        Path.home() / ".elan/toolchains/leanprover--lean4---v4.34.0/bin/lean",
        Path.home() / ".elan/toolchains/leanprover--lean4---v4.33.1/bin/lean",
    ]
    if shutil.which("lean"):
        candidates.append(Path(shutil.which("lean")))
    lean = next((x for x in candidates if x.is_file()), None)
    if lean is None:
        print("Lean unavailable, four auxiliary algebra lemmas skipped")
        return
    src = (ROOT / "CoreR2.lean").read_text()
    assert not any(w in src for w in ("sorry", "admit", "axiom ", "unsafe "))
    subprocess.run([lean, "--version"], cwd=ROOT, check=True)
    subprocess.run([lean, "-j1", "CoreR2.lean"], cwd=ROOT, check=True)
    print("LEAN four cleared-denominator steps passed")


def build(directory, alternate=False):
    cc = os.environ.get("CXX") or shutil.which("clang++") or shutil.which("g++")
    if not cc:
        raise RuntimeError("A C++20 compiler and GMP are required")
    env = dict(
        os.environ, TMPDIR=str(directory), CLANG_MODULE_CACHE_PATH=str(directory / "modules")
    )
    print("COMPILER", subprocess.check_output([cc, "--version"], text=True).splitlines()[0])
    args = [cc, "-O3", "-std=c++20", "-pthread"]
    if "clang" in str(cc):
        args += ["-Wno-unqualified-std-cast-call"]
    for name in ["search_r2", "pairs_r2", "columns_r2"] + (["alternate_r2"] if alternate else []):
        cmd = args + [name + ".cpp", "-o", str(directory / name)]
        if name in ("pairs_r2", "alternate_r2"):
            if Path("/opt/homebrew/include/gmp.h").exists():
                cmd += ["-I/opt/homebrew/include", "-L/opt/homebrew/lib"]
            cmd += ["-lgmp"]
        subprocess.run(cmd, cwd=ROOT, env=env, check=True)


def exhaust(directory, n, cut, mode, threads, inclusive=False):
    reverse = mode == "reverse"
    cmd = [
        str(directory / ("search_r2" if reverse else "pairs_r2")),
        str(n),
        str(cut),
        str(threads),
        "ge" if inclusive else "gt",
    ]
    if not reverse:
        cmd.append(mode)
    print("RUN", Path(cmd[0]).name, *cmd[1:], flush=True)
    ans = defaultdict(list)
    sm = defaultdict(list)
    start = monotonic_ns()
    rows = []
    with subprocess.Popen(cmd, cwd=ROOT, stdout=subprocess.PIPE, text=True) as p:
        for line in p.stdout:
            label, *rest = line.split()
            if label == "S":
                rows.append(line)
                continue
            fields = tuple(map(int, rest))
            if label == "SM":
                f, m, w, *g = fields
                assert len(g) == f
                sm[f].append((m, w, g))
                continue
            assert label in (
                "MAX",
                "C",
                "ROOT",
                "PARENT",
                "COMPONENTS",
                "BINARY",
                "DISTINCT",
                "E",
                "ROW",
                "POOL",
                "CORES",
                "PROFILES",
                "PAIRS",
                "PROGRESS",
                "END",
            )
            if label != "PROGRESS":
                ans[label].append(fields)
            if label not in ("ROOT",):
                print(line.rstrip(), flush=True)
        assert p.wait() == 0
    elapsed_ms = (monotonic_ns() - start) // 1000000
    assert len(ans["END"]) == 1
    t = cut * cut - inclusive
    if reverse:
        U = maxima(n)
        assert ans["MAX"] == [tuple(U[i] // 4 ** (i - 1) for i in range(n - 2, n + 1))]
        assert [x[0] for x in ans["C"]] == list(range(1, n + 1))
        assert sum(x[1] for x in ans["C"]) == ans["COMPONENTS"][0][0]
        assert all(len(sm[j]) == ans["C"][j - 1][1] for j in range(1, 7))
        small_graphs(n, t, sm)
        bound = int(inward(n, t, F(0) if n == 23 and cut == 685000000 else F(3, 5)))
        if n == 23 and cut == STAGE1:
            bound = 695000000**2
        assert ans["PARENT"] == [(bound,)]
        assert len(rows) == ans["BINARY"][0][2]
        if n == 15:
            assert ans["BINARY"][0][:3] == ((191, 0, 4) if inclusive else (189, 0, 2))
        if n == 19:
            assert ans["BINARY"][0][:3] == ((2296, 0, 9) if inclusive else (2294, 0, 7))
        if n == 23:
            if cut == STAGE1:
                assert ans["COMPONENTS"][0][0] == 114101
                assert [v[1] for v in ans["C"]] == [
                    1,
                    1,
                    2,
                    6,
                    21,
                    109,
                    651,
                    2295,
                    4808,
                    9633,
                    20373,
                    19550,
                    16262,
                    17294,
                    16251,
                    5611,
                    1017,
                    171,
                    45,
                    0,
                    0,
                    0,
                    0,
                ]
                assert ans["BINARY"][0][:3] == (1106525, 52381, 226)
                assert ans["DISTINCT"] == [(957888, 45316, 16)]
                assert ans["E"] == [(1, 13252393, 1044, PEAK)]
                assert len({int(s.split()[1]) for s in rows}) == 74
            if cut == 685000000:
                assert ans["COMPONENTS"][0][0] == 3441741
                assert ans["BINARY"][0][0] == 23650145
                assert ans["E"][0][2:] == (51214, PEAK)
                assert ans["E"][1][0] == 2 and ans["E"][1][2] == 0
                assert len(rows) == 1096
            if cut == 680000000:
                assert ans["COMPONENTS"][0][0] == 114276609
                assert ans["BINARY"][0][:3] == (508676130, 2211873, 5682)
                assert ans["E"] == [
                    (1, 559603869, 1231018, PEAK),
                    (2, 493621, 0, 456242187500000000),
                ]
    else:
        assert [x[0] for x in ans["ROW"]] == list(range(2, n - 3))
        assert len(ans["CORES"]) == len(ans["PROFILES"]) == len(ans["PAIRS"]) == 1
        assert ans["PAIRS"][0][-1] == len(rows)
    digest = hashlib.sha256()
    for row in rows:
        digest.update(row.encode("ascii"))
    print(
        "SEARCH ms",
        elapsed_ms,
        "square descriptions",
        len(rows),
        "sha256",
        digest.hexdigest(),
        flush=True,
    )
    return rows


def audit_one(n, cut, inclusive, check_local, expect_local, compare_types, line):
    k, A = decode(n, line)
    assert k > cut or (inclusive and k == cut)
    depth = int(line.split()[2])
    key = (k, gram_key(A))
    local = False
    if check_local or expect_local:
        p = local_obstruction(A, k)
        if p and expect_local:
            raise AssertionError(("local test disagreement", k, p, line))
        local = not p
    if compare_types:
        sz, H, groups = compress(A)
        R = compressed_inverse(sz, H, k)

        def norm(types):
            return {min(t, tuple(-u for u in t)) for t, v in types}

        assert norm(types_for(R, sz, k)) == norm(packed_types(R, sz, k))
    reason, X = solve(A, k)
    if X is not None:
        assert reason == "witness" and gram(X) == A and abs(det(X)) == k * 2 ** (n - 1)
        if not inclusive or k > cut:
            print("EXPLICIT NEW WITNESS", n, k, flush=True)
            for r in X:
                print("".join("+" if x == 1 else "-" for x in r), flush=True)
            raise AssertionError("Strict improvement is realizable")
    else:
        assert reason in ("empty", "moment", "pair", "rank", "multiplicity", "signs")
    return key, depth, local, reason


def inspect(
    n,
    rows,
    cut,
    *,
    inclusive=False,
    expect_local=False,
    check_local=False,
    threads=1,
    compare_types=False,
):
    start = monotonic_ns()
    keys = set()
    passed = set()
    depths = Counter()
    counts = Counter()
    positives = set()
    task = partial(audit_one, n, cut, inclusive, check_local, expect_local, compare_types)
    parallel = threads > 1 and len(rows) >= 1000
    with ProcessPoolExecutor(max_workers=threads) if parallel else nullcontext() as pool:
        results = pool.map(task, rows, chunksize=48) if parallel else map(task, rows)
        for i, (key, depth, local, reason) in enumerate(results, 1):
            if i % 10000 == 0:
                print(
                    "PYTHON checked",
                    i,
                    "of",
                    len(rows),
                    "ms",
                    (monotonic_ns() - start) // 1000000,
                    flush=True,
                )
            keys.add(key)
            depths[depth] += 1
            if local:
                passed.add(key)
            if reason == "witness":
                positives.add(key)
            counts[reason] += 1
    assert sum(counts.values()) == len(rows)
    if n == 23 and cut == STAGE1 and len(rows) == 226:
        assert counts == {"empty": 54, "moment": 157, "pair": 14, "rank": 1}
    if n == 23 and cut == 685000000 and len(rows) == 1096:
        assert counts == {"empty": 345, "moment": 713, "pair": 31, "rank": 2, "multiplicity": 5}
    if n == 23 and cut == 675000000 and len(rows) == 29471:
        assert counts == {
            "empty": 14790,
            "moment": 14318,
            "pair": 306,
            "rank": 20,
            "multiplicity": 37,
        }
    print(
        "PYTHON",
        n,
        cut,
        "depths",
        dict(sorted(depths.items())),
        "distinct graphs",
        len(keys),
        "roots",
        len({k for k, g in keys}),
        "local passes",
        len(passed) if check_local or expect_local else "-",
        "results",
        dict(sorted(counts.items())),
        "ms",
        (monotonic_ns() - start) // 1000000,
        flush=True,
    )
    return keys, passed, positives


def audit_rank_omissions(rows, local, remaining, proof=rank_obstruction):
    """Independently exhibit a failed rank test for every removed Gram."""
    assert remaining <= local
    lost = local - remaining
    histogram = Counter()
    for line in rows:
        k, A = decode(23, line)
        key = k, gram_key(A)
        if key in lost:
            bad = proof(A, k)
            assert bad in (19, 20, 21, 22), (k, line)
            histogram[bad] += 1
            lost.remove(key)
    assert not lost
    print("MOD 5: independent exclusions by size", dict(sorted(histogram.items())), flush=True)


def raw_controls(directory, n, rows, yes):
    """The individual-column algorithm must also retain every actual witness."""
    summary = Counter()
    live = set()
    out = subprocess.run(
        [directory / "columns_r2", str(n)],
        cwd=ROOT,
        input="".join(rows),
        stdout=subprocess.PIPE,
        text=True,
        check=True,
    )
    for i, (line, check) in enumerate(zip(rows, out.stdout.splitlines(), strict=True), 1):
        index, k, reason, size, t, *masks = check.split()
        assert int(index) == i and line.startswith("S " + k + " ")
        summary[reason] += 1
        if reason == "live":
            root, A = decode(n, line)
            key = root, gram_key(A)
            assert key in yes
            live.add(key)
            status, X = solve(A, root)
            assert status == "witness" and gram(X) == A and abs(det(X)) == root * 2 ** (n - 1)
            raw = set(map(int, masks))
            assert int(size) == len(raw) == len(masks)
            assert all(sum((u != v[0]) << j for j, u in enumerate(v)) in raw for v in zip(*X))
        else:
            assert not masks and reason in ("none", "few", "span", "neighborhood")
    assert live == yes
    print("INDIVIDUAL COLUMNS", n, len(rows), dict(sorted(summary.items())), flush=True)


def raw_record(directory, key):
    X = [[1 if c == "+" else -1 for c in r] for r in WITNESSES[23].splitlines()]
    X = [[v * (-1) ** r.count(-1) for v in r] for r in X]
    G = gram(X)
    masks = [sum((u > 0) << j for j, u in enumerate(row)) for row in G]
    row = "S %d 0 %s\n" % (RECORD, " ".join(map(str, masks)))
    assert decode(23, row) == (RECORD, G)
    raw_controls(directory, 23, [row], {(RECORD, key)})


def exact_calibrations(directory, threads, witnesses):
    raw_record(directory, witnesses[23])
    for n in (15, 19):
        k = OPT[n]
        raw = exhaust(directory, n, k, "reverse", threads, True)
        strict = exhaust(directory, n, k, "reverse", threads)
        direct = exhaust(directory, n, k, "plain", threads, True)
        direct_strict = exhaust(directory, n, k, "plain", threads)
        screened = exhaust(directory, n, k, "sieve", threads, True)
        a, b, yes = inspect(n, raw, k, inclusive=True, check_local=True)
        assert (k, witnesses[n]) in yes and len(yes) == {15: 1, 19: 2}[n]
        assert len(a) == {15: 4, 19: 9}[n]
        raw_controls(directory, n, raw, yes)
        assert inspect(n, direct, k, inclusive=True)[0] == a
        assert inspect(n, screened, k, inclusive=True, expect_local=True)[0] == b
        for data in (strict, direct_strict):
            v = inspect(n, data, k)[0]
            assert v == {x for x in a if x[0] > k}
        print("CALIBRATED", n, k, "strictly larger excluded; all optimal Grams reconstructed")


def double_controls(directory):
    """Four actual depth-two graphs, each with nonsquare ancestors."""
    cut = 670000000
    floor = int(inward(23, cut**2))
    assert floor == 457935402298850574
    controls = [
        "S 670781250 2 1921 126 126 126 126 126 126 1921 1921 897 1409 30720 30720 30720 30720 491520 491520 491520 491520 7864320 7864320 7864320 7864320 23 46",
        "S 671484375 2 121 390 390 121 121 121 121 390 390 32256 32256 32256 32256 32256 32256 491520 491520 491520 491520 7864320 7864320 7864320 7864320 23 46",
        "S 671484375 2 633 390 390 121 121 121 121 390 390 3585 3584 3584 61440 61440 61440 61440 983040 983040 983040 983040 7340032 7340032 7340032 23 46",
        "S 672890625 2 121 390 1542 121 121 121 121 386 386 1540 1540 30720 30720 30720 30720 491520 491520 491520 491520 7864320 7864320 7864320 7864320 23 46",
    ]
    supplied = []
    targets = set()
    for line in controls:
        k, A = decode(23, line)
        assert k > cut and A[1][0] == A[2][0] == -5
        assert det(A) == k * k * 4**22 and not local_obstruction(A, k)
        assert solve(A, k)[0] == "moment"
        targets.add((k, gram_key(A)))
        ancestors = []
        for i, j in ((1, 2), (2, 1)):
            B = [row[:] for row in A]
            B[i][0] = B[0][i] = -1
            single = divided(det(B), 4**22)
            B[j][0] = B[0][j] = -1
            binary = divided(det(B), 4**22)
            assert binary > single > floor > cut * cut
            assert isqrt(binary) ** 2 != binary and isqrt(single) ** 2 != single
            assert binary >= inward(23, single) and single >= inward(23, k * k)
            ancestors.append((binary, single))
        assert ancestors[0] == ancestors[1]
        print("DOUBLE ANCESTORS", k, *ancestors[0])
        supplied.append(" ".join([str(binary), *line.split()[3:26]]) + "\n")
    assert len(targets) == 4
    cmd = [str(directory / "search_r2"), "23", str(cut), "1", "gt", "parents"]
    out = subprocess.run(
        cmd, cwd=ROOT, input="".join(supplied), stdout=subprocess.PIPE, text=True, check=True
    )
    records = []
    hits = set()
    counts = []
    for line in out.stdout.splitlines():
        if line.startswith("S "):
            assert counts
            k, A = decode(23, line)
            assert line.split()[3:26] == controls[len(counts) - 1].split()[3:26]
            records.append(line + "\n")
            if line.split()[26:] == ["23", "46"]:
                hits.add((k, gram_key(A)))
        else:
            tag, *data = line.split()
            nums = tuple(map(int, data))
            if tag == "CONTROL":
                assert nums[0] == len(counts) + 1 and nums[1] == 253 and nums[3] > 0 and nums[4] > 0
                counts.append(nums)
                print(line)
            elif tag == "PARENT":
                assert nums == (floor,)
            else:
                assert tag == "MAX"
    assert len(counts) == 4 and sum(x[-1] for x in counts) == len(records)
    assert [q[3:] for q in counts] == [
        (31932, 99, 45),
        (32131, 15897, 90),
        (31914, 84, 18),
        (31880, 2387, 5),
    ]
    assert hits == targets
    keys, _, _ = inspect(23, records, cut, check_local=True)
    assert targets == keys and len(records) == 158
    print("ORDERED OUTWARD CHECK: all four depth-two squares reconstructed", flush=True)


def worker_cap(args):
    # Optional scheduling input. Changing this between portions affects
    # only how many workers run the following subproblem or batch.
    if args.worker_limit is None:
        return args.threads
    limit = int(args.worker_limit.read_text())
    assert 1 <= limit <= 8
    return min(limit, args.threads)


def independent(directory, cut, mode, args, parts=1):
    """Separate binary-core implementation. Retain all square descriptions."""
    start = monotonic_ns()
    rows = []
    total = Counter()
    available = 0
    expected = {
        STAGE1: 8080,
        685000000: 27176,
        680000000: 91901,
        675000000: 334841,
        670000000: 1218806,
        RECORD: 7983464,
    }[cut]
    for part in range(parts):
        cmd = [str(directory / "alternate_r2"), str(cut), str(args.threads), mode]
        if parts > 1:
            cmd.extend(map(str, (parts, part, part + 1)))
        print(
            "RUN", Path(cmd[0]).name, *cmd[1:], "initial worker cap", worker_cap(args), flush=True
        )
        levels = []
        assigned = expected if parts == 1 else None
        before = len(rows)
        final = None
        previous = 0
        finished = False
        env = os.environ.copy()
        if args.worker_limit is not None:
            env["R2_BATCH_LIMIT"] = str(args.worker_limit.resolve())
        else:
            env.pop("R2_BATCH_LIMIT", None)
        with subprocess.Popen(cmd, cwd=ROOT, stdout=subprocess.PIPE, text=True, env=env) as proc:
            for line in proc.stdout:
                assert not finished
                if line.startswith("S "):
                    rows.append(line)
                    continue
                tag, *data = line.split()
                fields = tuple(map(int, data))
                if tag == "LEVEL":
                    levels.append(fields[:3])
                elif tag == "RANGE":
                    assert fields[:3] == (parts, part, part + 1) and assigned is None
                    assigned = fields[3]
                elif tag == "STATS":
                    assert (
                        len(fields) == 11
                        and fields[1] == assigned
                        and previous < fields[0] <= assigned
                    )
                    previous = fields[0]
                    final = fields[2:-1]
                else:
                    assert tag == "END" and fields[0] == len(rows) - before
                    finished = True
                if tag != "STATS" or previous == assigned or cut == RECORD:
                    print(line.rstrip(), flush=True)
            assert proc.wait() == 0
        assert finished and previous == assigned and final[-1] == len(rows) - before
        assert [x[0] for x in levels] == list(range(2, 20)) and levels[-1][-1] == expected
        if part == 0:
            baseline = levels
        assert levels == baseline
        available += assigned
        total.update(
            dict(
                zip(
                    (
                        "size20",
                        "size21",
                        "tests",
                        "probes",
                        "extensions",
                        "pairs",
                        "high",
                        "squares",
                    ),
                    final,
                    strict=True,
                )
            )
        )
    assert available == expected and total["squares"] == len(rows)
    print(
        "INDEPENDENT",
        cut,
        "portions",
        parts,
        "ms",
        (monotonic_ns() - start) // 1000000,
        "size19",
        available,
        dict(total),
        flush=True,
    )
    return rows


def alternate_keys(n, rows):
    """Every description gets decoded before any optional comparison."""
    keys = set()
    for row in rows:
        k, A = decode(n, row)
        keys.add((k, gram_key(A)))
    return keys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--threads", type=int, choices=range(1, 9), default=int(os.environ.get("R2_THREADS", 6))
    )
    parser.add_argument(
        "--audit-680", action="store_true", help="also run the large connected catalogue at 680M"
    )
    parser.add_argument(
        "--audit-675",
        action="store_true",
        help="also run the unsieved maximum-minor method at 675M",
    )
    parser.add_argument(
        "--audit-670",
        action="store_true",
        help="also run the independent non-pooled local test at 670M",
    )
    parser.add_argument(
        "--quick", action="store_true", help="stop after the intermediate 680M bound"
    )
    parser.add_argument(
        "--alternate",
        action="store_true",
        default=os.environ.get("R2_ALTERNATE") == "1",
        help="also cross-check the high cuts with the independent implementation and use it at the record",
    )
    parser.add_argument(
        "--portions",
        type=int,
        choices=range(1, 65),
        default=int(os.environ.get("R2_PORTIONS", 1)),
        help="split the alternate record search into this many exhaustively regenerated ranges",
    )
    parser.add_argument(
        "--worker-limit",
        type=Path,
        default=os.environ.get("R2_WORKER_LIMIT"),
        help="file with an integer worker cap, reread at alternate batch boundaries",
    )
    args = parser.parse_args()
    assert 1 <= args.portions <= 64 and 1 <= args.threads <= 8
    if args.portions != 1 and not args.alternate:
        parser.error("--portions applies to --alternate")
    start = monotonic_ns()
    print("REPLAY", sys.version.split()[0], "worker limit", args.threads, flush=True)
    run_lean()
    analytic()
    exact_controls()
    check_rank_constants()
    witnesses = {n: check_witness(n) for n in OPT}
    check_stability()
    check_more(WITNESSES[23], RECORD, det)
    threads = worker_cap(args)
    with tempfile.TemporaryDirectory(dir=ROOT, prefix=".verify-r2-") as tmp:
        directory = Path(tmp)
        os.environ["TMPDIR"] = str(directory)
        os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
        build(directory, args.alternate)
        exact_calibrations(directory, threads, witnesses)
        double_controls(directory)
        previous = None
        audited = {}
        for cut, count in [(STAGE1, 226), (685000000, 1015), (680000000, 5459)]:
            threads = worker_cap(args)
            if cut > 680000000 or args.audit_680:
                rows = exhaust(directory, 23, cut, "reverse", threads)
                keys, passed, _ = inspect(
                    23, rows, cut, check_local=True, threads=threads, compare_types=cut >= 685000000
                )
            else:
                keys = passed = None
            direct = exhaust(directory, 23, cut, "plain", threads)
            a, b, _ = inspect(23, direct, cut, check_local=True, threads=threads)
            assert len(a) == len(direct) == count
            raw_controls(directory, 23, direct, set())
            if keys is not None:
                assert (a, b) == (keys, passed)
            if previous is not None:
                assert {x for x in a if x[0] > previous[0]} == previous[1]
            previous = cut, a
            if args.alternate:
                mode = "raw" if cut >= 685000000 else "local"
                other = independent(directory, cut, mode, args)
                assert alternate_keys(23, other) == (a if mode == "raw" else b)
                print(
                    "ALTERNATE GRAPH KEYS",
                    cut,
                    "matched",
                    len(a if mode == "raw" else b),
                    flush=True,
                )
            assert len(b) == {STAGE1: 31, 685000000: 131, 680000000: 1051}[cut]
            assert (
                inspect(
                    23,
                    exhaust(directory, 23, cut, "sieve", threads),
                    cut,
                    expect_local=True,
                    threads=threads,
                )[0]
                == b
            )
            fast = exhaust(directory, 23, cut, "fast", threads)
            fast_keys = inspect(23, fast, cut, expect_local=True, threads=threads)[0]
            assert len(fast_keys) == len(fast)
            if cut == 680000000:
                assert len(fast) == 770
                rank = exhaust(directory, 23, cut, "rank", threads)
                assert rank == fast
            if cut == 685000000:
                assert len(fast) == 114
            audit_rank_omissions(direct, b, fast_keys)
            audited[cut] = fast_keys
            print("CROSS CHECK", cut, "all surviving weighted graph keys agree")
        target = 680000000 if args.quick else TARGET
        if not args.quick or args.audit_675:
            cut = 675000000
            threads = worker_cap(args)
            fast = exhaust(directory, 23, cut, "fast", threads)
            fast_keys = inspect(23, fast, cut, expect_local=True, threads=threads)[0]
            assert len(fast_keys) == len(fast)
            assert {x for x in fast_keys if x[0] > 680000000} == audited[680000000]
            if args.audit_675:
                rows = exhaust(directory, 23, cut, "plain", threads)
                a, b, _ = inspect(23, rows, cut, check_local=True, threads=threads)
                assert len(a) == len(rows) == 29471
                raw_controls(directory, 23, rows, set())
                assert {x for x in a if x[0] > 680000000} == previous[1]
                audit_rank_omissions(rows, b, fast_keys)
            audited[cut] = fast_keys
            checked_rows = fast
        if args.audit_670:
            cut = 670000000
            threads = worker_cap(args)
            normal = exhaust(directory, 23, cut, "sieve", threads)
            b = inspect(23, normal, cut, expect_local=True, threads=threads)[0]
            assert len(normal) == len(b) == 55967
            raw_controls(directory, 23, normal, set())
            if args.alternate:
                other = independent(directory, cut, "local", args)
                assert alternate_keys(23, other) == b
                print("ALTERNATE GRAPH KEYS", cut, "matched", len(b), flush=True)
            fast = exhaust(directory, 23, cut, "fast", threads)
            fast_keys = inspect(23, fast, cut, expect_local=True, threads=threads)[0]
            audit_rank_omissions(normal, b, fast_keys)
            audited[cut] = fast_keys
            checked_rows = fast
        if not args.quick:
            if args.alternate:
                rows = independent(directory, target, "short", args, args.portions)
            else:
                rows = exhaust(directory, 23, target, "fast", threads, inclusive=True)
            threads = worker_cap(args)
            # This optional archive is output only. Replay never reads it.
            if os.environ.get("R2_KEEP_SQUARES") == "1":
                archive = directory / (
                    "squares_alt_r2.txt.gz" if args.alternate else "squares_r2.txt.gz"
                )
                with gzip.GzipFile(archive, "wb", mtime=0) as out:
                    for row in rows:
                        out.write(row.encode("ascii"))
                archive.replace(ROOT / archive.name)
            results, _, yes = inspect(
                23, rows, target, inclusive=True, expect_local=True, threads=threads
            )
            assert args.alternate or len(results) == len(rows)
            assert yes == {(RECORD, witnesses[23])}
            print("CANONICAL KEYS sha256", key_digest(results), flush=True)
            for cut, B in audited.items():
                above = {x for x in results if x[0] > cut}
                if args.alternate:
                    if cut == min(audited):
                        higher = [row for row in rows if int(row.split(" ", 2)[1]) > cut]
                        common = B & above
                        assert len(checked_rows) == len(B)
                        audit_rank_omissions(higher, above, common)
                        audit_rank_omissions(checked_rows, B, common, extended_obstruction)
                        print(
                            "ALTERNATE RANK CROSS CHECK",
                            cut,
                            "common",
                            len(common),
                            "primary only",
                            len(B - common),
                            "alternate only",
                            len(above - common),
                            flush=True,
                        )
                else:
                    assert above == B
            for cut in (690000000, 685000000, 680000000, 675000000, 670000000, 665000000, target):
                print("SCREENED SQUARE GRAPHS above", cut, sum(k > cut for k, g in results))
            print(
                "EQUALITY",
                target,
                "square Grams",
                sum(k == target for k, g in results),
                "realized",
                len(yes),
            )
    print("TOTAL ms", (monotonic_ns() - start) // 1000000)
    print("PASS:", RECORD, "<= g(23)/2^22 <=", target)


if __name__ == "__main__":
    main()
