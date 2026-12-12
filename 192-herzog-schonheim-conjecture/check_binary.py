"""Independent direct check for the GL(3,2) step in Lemma 96."""
from itertools import combinations
from math import gcd


def subsets(orders):
    for k in range(1, len(orders) + 1):
        yield from combinations(orders, k)


def encode(order):
    return order * 2 if order % 7 == 0 else order


def value(encoded):
    return encoded // 2 if encoded % 7 == 0 else encoded


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for this check.")
    count = 0
    for family in subsets([1, 2, 3, 4, 6, 7, 8, 12, 21, 24]):
        if any(encode(i) % encode(j) == 0 or encode(j) % encode(i) == 0
               for i, j in combinations(family, 2)):
            continue
        count += 1
        # Equation (16) gives the arithmetic target in points.
        goal = sum((-1) ** (len(part) + 1) * value(gcd(*map(encode, part)))
                   for part in subsets(family))
        # The union contains every subunion. Bound pair intersections by gcd.
        bound = max(sum(part) - sum(gcd(i, j) for i, j in combinations(part, 2))
                    for part in subsets(family))
        assert bound >= goal, (family, bound, goal)
    assert count == 32
    print("GL(3,2): all 32 nonempty antichains passed.")


if __name__ == "__main__":
    main()
