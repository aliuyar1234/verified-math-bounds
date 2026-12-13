"""Diagnostic only. No Lean module imports this code or its output."""
from fractions import Fraction
from itertools import permutations
from math import gcd


def even(x):
    return sum(a > b for i, a in enumerate(x) for b in x[i + 1:]) % 2 == 0


def mul(x, y):
    return tuple(x[i - 1] for i in y)


def closure(gens):
    elements = {identity}
    pending = [identity]
    while pending:
        x = pending.pop()
        for g in gens:
            y = mul(x, g)
            if y not in elements:
                pending.append(y)
                elements.add(y)
    return frozenset(elements)


identity = (1, 2, 3, 4, 5)
G = {x for x in permutations(identity) if even(x)}
assert len(G) == 60
# Extend one subgroup at a time by every possible new generator.
bottom = closure([])
generated = {bottom: ()}
todo = [bottom]
while todo:
    U = todo.pop()
    for x in G - U:
        gens = generated[U] + (x,)
        V = closure(gens)
        if V not in generated:
            generated[V] = gens
            todo.append(V)
assert len(generated) == 59
assert min(len(G) // len(U) for U in generated if U != G) == 5

t = (1, 5, 4, 3, 2)
H = closure([(2, 3, 4, 5, 1), t])
K = closure([(3, 2, 4, 1, 5), t])
coset = {mul((1, 2, 4, 5, 3), k) for k in K}
assert H in generated and K in generated and not H & coset
pieces = [H, coset] + [{x} for x in G - H - coset]
assert sum(map(len, pieces)) == len(G) and set.union(set(), *pieces) == G
D = {len(G) // len(piece) for piece in pieces}
assert D == {6, 10, 60}
n = 420
assert n % len(G) == 0
M = n * n
count = sum(any(d and x % d == 0 for d in D) for x in range(M))
phi = sum(gcd(x, n) == 1 for x in range(n))
assert count == 41160 > n * phi == 40320
print("A5 subgroups", len(generated), "minimum proper index", 5)
print("Local partition indices 6, 10 and 44 occurrences of 60")
print("Unweighted density", Fraction(count, M), "exceeds rate", Fraction(phi, n))
