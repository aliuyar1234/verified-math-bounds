"""Independent finite-field certificate for the dimension bounds of Lemma 4.

This uses possible columns of row differences and linear algebra modulo 31.
No integer lifting or implementation of the original projective search is used.
"""

from itertools import product, combinations
from math import prod


def representable(columns, target):
    pivots = {}

    def reduce_column(y):
        for i, t in enumerate(y):
            if t % 31 == 0:
                continue
            if i not in pivots:
                inv = pow(t, -1, 31)
                pivots[i] = [x * inv % 31 for x in y[i:]]
                return False
            y[i:] = [(x - t * v) % 31 for x, v in zip(y[i:], pivots[i])]
        return True

    for v in columns:
        reduce_column(list(v))
    return reduce_column(list(target))


def directions(shape):
    labels = [i for i, t in enumerate(shape) for _ in range(t)]
    n = len(labels)
    upper = [(i, j) for i in range(n) for j in range(i, n)]
    goal = [5 * ((i == j) + (labels[i] == labels[j])) for i, j in upper]
    # Each difference is (one sign minus the common base sign)/2.
    # Within one class every nonzero coordinate has the same sign.
    options = [
        sorted(set(product((0, 1), repeat=t)) | set(product((0, -1), repeat=t))) for t in shape
    ]
    columns = []
    for blocks in product(*options):
        v = sum(blocks, ())
        if next((x for x in v if x), 0) == 1:
            columns.append((v, tuple(v[i] * v[j] for i, j in upper)))
    assert len(columns) * 2 + 1 == prod(2 ** (t + 1) - 1 for t in shape)
    good = []
    for first in range(n):
        for tail in product(range(5), repeat=n - 1 - first):
            coeff = (0,) * first + (1,) + tail
            poss = (p for v, p in columns if sum(x * y for x, y in zip(coeff, v)) % 5 == 0)
            if representable(poss, goal):
                good.append(coeff)
    return good


def check_span():
    # Up through three formal differences one can also use maximal
    # determinants of ternary matrices of orders 1,2,3 (at most four).
    shapes = [
        (1,),
        (2,),
        (1, 1),
        (3,),
        (2, 1),
        (1, 1, 1),
        (4,),
        (3, 1),
        (2, 2),
        (2, 1, 1),
        (5,),
        (4, 1),
        (3, 2),
        (6,),
    ]
    for p in shapes:
        assert not directions(p), p
    for p, size in [((2, 2, 2), 756), ((2, 2, 1, 1), 1296)]:
        choices = directions(p)
        assert len(choices) == size
        union = {tuple(a * u % 5 for u in v) for v in choices for a in range(1, 5)}
        # A basis of a plane forces all of its lines, including x + ay.
        for x, y in combinations(choices, 2):
            for a in range(1, 5):
                if tuple((i + a * j) % 5 for i, j in zip(x, y)) not in union:
                    break
            else:
                raise ArithmeticError(("plane not excluded", p, x, y))
    print("INDEPENDENT DIMENSIONS: all 14 line and both plane bounds via spans modulo 31")


if __name__ == "__main__":
    check_span()
