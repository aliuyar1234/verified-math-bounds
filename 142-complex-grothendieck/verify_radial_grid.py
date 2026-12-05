"""Recompute the Gaussian radial columns used by the Lean finite-harmonic witness.

Each signed center represents a multiple of 2^-112. Files contain consecutive
15-byte little-endian signed integers, ordered first by radial order, then by bin.
The fixed-grid recurrence follows GaussianSeeds, RadialGrid and IntegerColumns.
"""

import argparse
import base64
from concurrent.futures import ProcessPoolExecutor
import json
from math import factorial
from pathlib import Path
import zlib

from verify_harmonic_witness import DATA

EDGES, _, _ = json.loads(zlib.decompress(base64.b85decode(DATA)))
UNIT = 1024
LONG_GRID = 1 << 2500
SHORT_GRID = 1 << 112
SEED_ORDER = 900


def add(left, right):
    return left[0] + right[0], left[1] + right[1]


def subtract(left, right):
    return left[0] - right[1], left[1] - right[0]


def scale(box, numerator, denominator=1):
    low, high = box if numerator >= 0 else reversed(box)
    return (numerator * low) // denominator, -((-numerator * high) // denominator)


def seeds(edge):
    term = LONG_GRID, LONG_GRID
    exponential = primitive = (0, 0)
    for k in range(SEED_ORDER):
        exponential = add(exponential, term)
        primitive = add(primitive, scale(term, 1, 2 * k + 1))
        term = scale(term, -edge**2, (k + 1) * UNIT**2)
    spread = 2 * max(abs(term[0]), abs(term[1]))
    return add(exponential, (-spread, spread)), scale(add(primitive, (-spread, spread)), edge, UNIT)


def initial(mode, density, primitives):
    def density_power(exponent):
        return [scale(box, edge**exponent, UNIT**exponent) for box, edge in zip(density, EDGES)]

    def differences(values):
        return [subtract(left, right) for left, right in zip(values, values[1:])]

    values = density_power(mode)
    if mode % 2:
        integrals = [add(box, subtract(right, left))
                     for box, left, right in zip(differences(density_power(1)), primitives, primitives[1:])]
    else:
        integrals = differences(density)
    for degree in range(mode % 2 + 2, mode + 1, 2):
        integrals = [add(edge_difference, scale(box, degree, 2))
                     for edge_difference, box in zip(differences(density_power(degree)), integrals)]
    return values, integrals


def write_mode(args):
    mode, endpoint_seeds, output_dir = args
    count = min(610, 611 - mode)
    density, primitives = zip(*endpoint_seeds)
    values, integrals = initial(mode, density, primitives)
    previous = [(0, 0)] * len(EDGES)
    ascending = factorial(mode)
    path = output_dir / f'radial{mode:02d}.bin'
    with path.open('wb') as output:
        for order in range(count):
            norm = 1 << ((ascending.bit_length() - 1) // 2)
            cell_unit = LONG_GRID * norm
            digits = bytearray()
            for index, (lower, upper) in enumerate(integrals):
                center = ((lower + upper) * SHORT_GRID) // (2 * cell_unit)
                if not ((center - 1) * cell_unit <= lower * SHORT_GRID <= upper * SHORT_GRID
                        <= (center + 2) * cell_unit and -(1 << 115) <= center < (1 << 115)):
                    raise ArithmeticError(f'No valid radial digit for mode {mode}, order {order}, bin {index}')
                digits.extend(center.to_bytes(15, 'little', signed=True))
            output.write(digits)
            if order + 1 == count:
                break
            divisor = (order + 1) * UNIT**2
            integrals = [
                scale(subtract(subtract(scale(left, 2 * a*a), scale(right, 2 * b*b)),
                               scale(box, (2 * order + mode) * UNIT**2)), 1, 2 * divisor)
                for a, b, left, right, box in zip(EDGES, EDGES[1:], values, values[1:], integrals)]
            next_values = [
                scale(subtract(scale(current, r*r - (2 * order + mode + 1) * UNIT**2),
                               scale(last, (order + mode) * UNIT**2)), 1, divisor)
                for r, current, last in zip(EDGES, values, previous)]
            previous, values = values, next_values
            ascending = ascending * (order + mode + 1) // (order + 1)
    return mode, count * (len(EDGES) - 1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output_dir', type=Path)
    parser.add_argument('--modes', type=int, nargs='+', choices=range(50), default=list(range(50)))
    parser.add_argument('--jobs', type=int, default=4)
    args = parser.parse_args()
    args.output_dir.mkdir(parents=True, exist_ok=True)
    endpoint_seeds = [seeds(r) for r in EDGES]
    jobs = [(m, endpoint_seeds, args.output_dir) for m in sorted(set(args.modes))]
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        counts = []
        for mode, count in pool.map(write_mode, jobs):
            counts.append(count)
            print(f'Mode {mode} checked {count} cells', flush=True)
    print(f'{sum(counts)} radial cells checked on the 2^-112 grid.')


if __name__ == '__main__':
    main()
