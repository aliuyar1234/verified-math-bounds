"""Count all column sets on the four realized Grams at 15, 19, 23.

All integer multiplicities from the ordinary solver are expanded by a
separate compatibility search on individual columns. Counts are checked
against the orbit sizes of explicit inequivalent realizations.
"""

# ruff: noqa: E402
import sys

sys.dont_write_bytecode = True
from collections import Counter
from math import prod, factorial
from itertools import combinations
from functools import lru_cache
from time import monotonic_ns
from fractions import Fraction
from mass_r2 import normalized, matches
from verify_leaves_r2 import examples
from signs_r2 import (
    gram,
    gram_key,
    compress,
    compressed_inverse,
    filter_types,
    multiplicities,
    dot,
    divided,
    decode,
)

SECOND = "S 3411968 0 777 202 60 15 52 52 194 194 769 769 7168 7168 7168 57344 57344 57344 458752 458752 458752"


def graph(X):
    Y = normalized(X)
    n = len(Y)
    result = []
    for rows, off in ((Y, n), (tuple(zip(*Y)), 0)):
        for row in rows:
            a = sum((x > 0) << (j + off) for j, x in enumerate(row))
            b = sum((dot(row, other) == 3) << (j + n - off) for j, other in enumerate(rows))
            result.append(a | b)
    return result


def counter(A, k, det, expected):
    n = len(A)
    sizes, H, groups = compress(A)
    R = compressed_inverse(sizes, H, k)
    msg, data = filter_types(sizes, H, R, k)
    assert msg == "live"
    types, images, _, _, _, _ = data

    @lru_cache(None)
    def columns(i):
        opts = [0]
        for x, g in zip(types[i], groups):
            choices = [sum(1 << j for j in c) for c in combinations(g, (len(g) + x) // 2)]
            opts = [a | b for a in opts for b in choices]
        return opts

    @lru_cache(None)
    def edges(i, j):
        q = divided(-dot(images[i], types[j]), k * k)
        h = divided(n - q, 2)
        return tuple(
            sum(1 << u for u, b in enumerate(columns(j)) if (a ^ b).bit_count() == h)
            for a in columns(i)
        )

    representatives = []
    count_hist = Counter()
    for solution in multiplicities(sizes, data):
        ids = [t for t, m in solution]
        first = max(ids, key=lambda i: Fraction(len(columns(i)), dict(solution)[i]))
        ways = len(columns(first))
        many = dict(solution)[first]
        path = []
        found = []

        # A state records every remaining type, the number still
        # needed, and the mask of individually possible columns.
        # States with different prefixes may share the same count.
        @lru_cache(maxsize=16384)
        def visit(state):
            if not state:
                if not found:
                    X = tuple(tuple((2 * (m >> j & 1) - 1) for m in path) for j in range(n))
                    assert gram(X) == A and abs(det(X)) == k * 2 ** (n - 1)
                    found.append(X)
                return 1
            if len(state) == 1 and state[0][1] == 1 and found:
                return state[0][2].bit_count()
            i, m, options = min(state, key=lambda item: (item[2].bit_count(), -item[1]))
            answer = 0
            while options.bit_count() >= m:
                bit = options & -options
                options -= bit
                a = bit.bit_length() - 1
                nxt = []
                for j, u, w in state:
                    if i == j:
                        # Current column was the least remaining member
                        # of its type. Restrict its successors accordingly.
                        if u == 1:
                            continue
                        u -= 1
                        w = options
                    mask = edges(i, j)[a] & w
                    if mask.bit_count() < u:
                        break
                    nxt.append((j, u, mask))
                else:
                    path.append(columns(i)[a])
                    answer += visit(tuple(nxt))
                    path.pop()
            return answer

        # Fix one column of the selected type by transitivity.
        # Double-count incidences to remove this restriction.
        path.append(columns(first)[0])
        entry = tuple(
            (j, m - (j == first), edges(first, j)[0]) for j, m in solution if j != first or m > 1
        )
        num = divided(ways * visit(entry), many)
        count_hist[num] += 1
        representatives.extend(found)
        visit.cache_clear()
    print("counts", n, sizes, dict(count_hist), len(representatives), flush=True)
    total = sum(u * c for u, c in count_hist.items())
    # Verify a complementary lower bound by row permutations.
    quotient = [sum((x == 3) << j for j, x in enumerate(r)) for r in H]
    assert all(x in (-1, 3) for r in H for x in r)
    colors = [sum((x == z) << j for j, x in enumerate(sizes)) for z in set(sizes)]
    L = matches(quotient, quotient, colors) * prod(factorial(s) for s in sizes)
    part = (1 << n) - 1
    sides = (part, part << n)
    if n == 23:
        B, rep = examples()
        assert tuple(map(tuple, A)) == B
        representatives = rep
    unique = []
    orders = []
    covered = 0
    for X in representatives:
        assert gram(X) == A and abs(det(X)) == k * 2 ** (n - 1)
        Y = graph(X)
        if all(not matches(Y, Z, sides) for Z in unique):
            unique.append(Y)
            g = matches(Y, Y, sides)
            covered += divided(L, g)
            orders.append(g)
            if covered == total:
                break
    assert total == covered and (count_hist, L, sorted(orders)) == expected
    print(
        "ROW AUTOMORPHISMS",
        L,
        "SETS",
        total,
        "EFFECTIVE STABILIZERS",
        sorted(orders),
        "CLASSES",
        len(unique),
        flush=True,
    )
    return sum(Fraction(1, x) for x in orders)


def check(witnesses, opt, det):
    start = monotonic_ns()
    targets = {
        15: ({13824: 2}, 497664, [18]),
        19: ({15552: 16}, 2239488, [9]),
        23: ({276480: 2}, 442368, [8] * 8 + [24] * 6),
    }
    for n in (15, 19, 23):
        X = normalized([[1 if x == "+" else -1 for x in r] for r in witnesses[n].splitlines()])
        A = gram(X)
        value = counter(A, opt[n], det, targets[n])
        if n == 19:
            k, G = decode(n, SECOND)
            assert k == opt[n] and gram_key(G) != gram_key(A)
            value += counter(G, k, det, ({1728: 12}, 62208, [6, 6]))
        assert value == {15: Fraction(1, 18), 19: Fraction(4, 9), 23: Fraction(5, 4)}[n]
        total = factorial(n) ** 2 * value
        assert total.denominator == 1 and total.numerator % 2 == 0
        print("LABELED BINARY", n - 1, "both signs", int(total), "positive", int(total) // 2)
    print("DECOMPOSITIONS PASS ms", (monotonic_ns() - start) // 1000000, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    from verify_r2 import WITNESSES, OPT, det

    check(WITNESSES, OPT, det)
