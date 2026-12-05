"""Test the higher-rank covering slopes on graph demands."""

from functools import lru_cache
from fractions import Fraction as F
from r1_stress import covered
from r3_stress import local_phi
from r4_slopes import EXTRA


@lru_cache(maxsize=256)
def packing_numbers(graph):
    conflicts = [covered(graph, nb) for nb in graph]
    nums = [0] * (1 << len(graph))
    for mask in range(1, len(nums)):
        v = (mask & -mask).bit_length() - 1
        nums[mask] = max(nums[mask ^ (1 << v)], 1 + nums[mask & ~conflicts[v]])
    return nums


def check(k, n, phi, rho):
    for K, c in EXTRA:
        assert k <= n / K + c * phi + F(rho, 2)


def demand(graph, mask, cost):
    phi = local_phi(graph, mask)
    rho = packing_numbers(graph)[mask]
    assert rho <= 2 * phi <= mask.bit_count()
    check(cost, mask.bit_count(), phi, rho)
