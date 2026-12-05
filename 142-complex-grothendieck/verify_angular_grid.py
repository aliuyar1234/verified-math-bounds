"""Form exact squared angular projections from verify_radial_grid.py output.

Output integer energies are in units of 2^-100. The base-2^320 matrix product
and the normalization are the ones in AngularProduct and EnergyGrid.
"""

import argparse
import base64
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
import json
from math import factorial
from pathlib import Path
import zlib

from verify_harmonic_witness import DATA
from verify_r3 import product

EDGES, DIRECTIONS, SHIFTS = json.loads(zlib.decompress(base64.b85decode(DATA)))
BITS = 320
BYTE_WIDTH = BITS // 8
BIAS = 1 << (BITS - 1)
ROWS = {21: 610, 22: 610, 23: 173, 25: 610, 26: 610}


@lru_cache(maxsize=4)
def read_radial(directory, mode):
    data = (directory / f'radial{mode:02d}.bin').read_bytes()
    orders = min(610, 611-mode)
    if len(data) != 96*15*orders:
        raise ValueError(f'Radial file for mode {mode} has the wrong length.')
    return [tuple(int.from_bytes(data[offset:offset+15], 'little', signed=True)
                  for offset in range(start, start+96*15, 15))
            for start in range(0, len(data), 96*15)]


@lru_cache(maxsize=1)
def field_numerators():
    rows = []
    for coefficients in DIRECTIONS:
        values = [-c for c in product(coefficients, product(coefficients, coefficients[::-1]))]
        for j, c in enumerate(coefficients):
            values[32+j] += 3*c*(1 << 32)
        rows.append(values)
    return rows


def pack(values):
    word = 0
    for value in reversed(values):
        word = (word << BITS) + value
    return word


def add_mode(energy, directory, shifts, mode):
    left_mode, right_mode = abs(mode), abs(1-mode)
    offset = (left_mode+right_mode-1)//2
    orders = len(energy)-offset
    left = read_radial(directory, left_mode)[:orders]
    right = read_radial(directory, right_mode)[:orders]
    left_words = [pack(column) for column in zip(*left)]
    fourier = field_numerators()
    columns = []
    for shift in shifts:
        a = abs(shift)*2048
        sign = -1 if shift < 0 and mode % 2 == 0 else 1
        word = 0
        for i, left_word in enumerate(left_words):
            b = (EDGES[i]+EDGES[i+1])*32768
            direction = (2049*a+b)//(2*(a+b))
            word += left_word * fourier[direction][mode+48]
        columns.append(sign*word)
    denominator = factorial(left_mode)
    left_denoms = []
    for u in range(orders):
        left_denoms.append((denominator, 2*((denominator.bit_length()-1)//2)))
        denominator = denominator*(u+left_mode+1)//(u+1)
    # The digit bias is added after the two signed matrix multiplications.
    bias_word = (((1 << (BITS*orders))-1)//((1 << BITS)-1))*BIAS
    denominator = factorial(right_mode)
    for v, radial in enumerate(right):
        word = sum(c*x for c, x in zip(columns, radial))+bias_word
        packed = word.to_bytes(BYTE_WIDTH*orders, 'little')
        shift_v = 2*((denominator.bit_length()-1)//2)
        for u, (denom_u, shift_u) in enumerate(left_denoms[:orders-v]):
            a = int.from_bytes(packed[BYTE_WIDTH*u:BYTE_WIDTH*(u+1)], 'little')-BIAS
            # 49 Fourier bits and 112 radial bits on each of the two axes.
            shift = 100+shift_u+shift_v-2*(49+2*112)
            d = denominator*denom_u
            square = a*a
            ticks = (square << shift)//d if shift >= 0 else square//(d << -shift)
            energy[offset+v+u][left_mode+2*u] += ticks
        denominator = denominator*(v+right_mode+1)//(v+1)


def write_row(args):
    directory, row = args
    energy = [[0]*(2*j+2) for j in range(ROWS[row])]
    for mode in range(-48, 49):
        add_mode(energy, directory, SHIFTS[str(row)], mode)
    path = directory / f'energy{row}.txt'
    with path.open('w') as stream:
        for line in energy:
            stream.write(' '.join(map(str, line))+'\n')
    return row


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('radial_dir', type=Path)
    parser.add_argument('--jobs', type=int, default=4)
    args = parser.parse_args()
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for row in pool.map(write_row, [(args.radial_dir, r) for r in ROWS]):
            print(f'Computed all 97 Fourier modes for row {row}.', flush=True)
