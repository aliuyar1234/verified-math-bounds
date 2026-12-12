"""Finite offset audit accompanying the arbitrary-shift hexagonal prism lemma."""

from collections import Counter
from itertools import product


def check_layers():
    N = 60
    histogram = Counter()
    for a, b in product(range(N), repeat=2):
        classes = [[] for _ in range(4)]
        for i, j in product(range(-3, 4), repeat=2):
            x = a + i * N
            y = b + j * N
            q = [abs(2 * x + y), abs(x + 2 * y), abs(x - y)]
            if max(q) <= 2 * N:
                classes[(i % 2) * 2 + j % 2].append((x, y, q.count(2 * N)))
        if not all(classes):
            raise ValueError("missing parity class")
        extreme = [s for s in classes if all(q == 2 for x, y, q in s)]
        if len(extreme) > 1 or any(len(s) != 3 for s in extreme):
            raise ValueError("vertex ambiguity")
        histogram[sum(map(len, classes))] += 1
    print(
        "Hexagonal layers, 3600 offsets. Counts by number of contacts:",
        dict(sorted(histogram.items())),
    )


if __name__ == "__main__":
    check_layers()
