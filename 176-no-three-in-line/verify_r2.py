#!/usr/bin/env python3
"""Check the Track 176 lower-bound certificate. No input files or network.

The default mode compiles the embedded C99 integer loop (Clang or GCC with
__int128). R2_PURE=1 uses only Python, very slowly. R2_THREADS controls the
number of concurrent C batches. R2_STRESS=1 expands the rational ray tests.
R2_TRAP=1 requests Clang undefined-behavior traps.
See R2_PROOF.md for all continuous estimates.
"""

import ctypes
import os
import shutil
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path

W, V, R = 65536, 262144, 65536
COEFF = Fraction(303964, 10**6)
LIMIT = Fraction(49999, 50000)
RECORD = Fraction(310326058673, 200000000000)
# Shape integers at r=(j/14)^2, followed by the density on and above the diagonal.
# fmt: off
BETA = [2044647, 2044682, 2044697, 1924257, 1558667, 1230989, 983258, 797843, 656809, 544892, 453676, 370518, 319261, 272210, 162526, 116426, 110695, 117668, 139630, 133020, 53698, 51106, 51503, 54251, 58568, 63228, 67195, 69905, 71231]
UPPER = (
    (7397, 15864, 21760, 36282, 56898, 73823, 84731, 94565, 99170, 107179, 111649, 116077, 120090, 121161, 126204, 130407, 131293, 135198, 138108, 140194, 145500, 148495, 150755, 153958, 156230, 157183, 157520, 164633, 167517, 171469, 176047, 184215, 191078, 199837, 209465, 210982, 211944, 212123, 212455, 210203, 195817, 197097, 197262, 199735, 194955, 167366, 107780, 76143, 19759, 0, 0, 0,),
    (15678, 22451, 35739, 55926, 64133, 68058, 74077, 80112, 84577, 87178, 87227, 91296, 95759, 98919, 99542, 101675, 104841, 109196, 111330, 108885, 111936, 115915, 115690, 119009, 124388, 128184, 121487, 128170, 133854, 138259, 139878, 145810, 152028, 159592, 161922, 164076, 166103, 163379, 162474, 163466, 165593, 172075, 173872, 173863, 174193, 174253, 173697, 140512, 77843, 18719, 0,),
    (36339, 37198, 43197, 53499, 60559, 67799, 74190, 76476, 80673, 84699, 88515, 91487, 92511, 96024, 99306, 101280, 103717, 105367, 108108, 111174, 112778, 115145, 118154, 120427, 120744, 122670, 127801, 130995, 133757, 138807, 143014, 147913, 152142, 153162, 154276, 153213, 154138, 156058, 148058, 152719, 153402, 151893, 150447, 142675, 152779, 166185, 174575, 152751, 82594, 0,),
    (47567, 41024, 44112, 56005, 60069, 62392, 67144, 70785, 74567, 76905, 79915, 82109, 84902, 87610, 89188, 91326, 93616, 95706, 98162, 100584, 102772, 105174, 106161, 107880, 111595, 114207, 117104, 120583, 124067, 127411, 130716, 133359, 134719, 134727, 136163, 136154, 136128, 135045, 136971, 136861, 136690, 136993, 135955, 143999, 157610, 162994, 178954, 144153, 32647,),
    (48661, 39808, 41600, 51104, 57466, 59321, 62239, 65817, 68555, 70985, 73426, 75789, 78082, 79944, 82167, 84317, 86208, 88576, 90791, 92736, 94220, 96519, 99331, 101333, 103953, 106895, 109401, 112201, 114452, 116824, 118873, 119270, 120676, 121904, 123160, 123079, 123848, 123476, 123194, 124316, 125824, 131169, 138417, 144172, 149371, 171087, 177491, 103171,),
    (45891, 36486, 37189, 43964, 52531, 56518, 58424, 61054, 63487, 66085, 68191, 70398, 72289, 74265, 76451, 78386, 80466, 82357, 84034, 86158, 88725, 90676, 92936, 95478, 97651, 99781, 101676, 103358, 105273, 106086, 107746, 109194, 110481, 111410, 112221, 111446, 112210, 114300, 116370, 117730, 123486, 130152, 135748, 148139, 165315, 176595, 155666,),
    (38340, 35823, 36766, 39597, 46783, 52248, 54852, 57216, 59422, 61671, 63734, 65775, 67865, 69718, 71519, 73485, 75256, 77242, 79530, 81591, 83593, 85875, 87534, 89336, 90879, 92351, 93631, 95261, 96694, 97639, 99115, 100682, 102123, 101637, 102390, 103758, 105888, 110507, 113647, 118540, 123489, 129163, 144077, 160969, 192220, 218464,),
    (36417, 34459, 33121, 38066, 42244, 47854, 51557, 53773, 56371, 58112, 60120, 62268, 63988, 65876, 67721, 69439, 71550, 73522, 75396, 77333, 79098, 80462, 81738, 82919, 83954, 85257, 86946, 87818, 89108, 90479, 91476, 93158, 93459, 95424, 98484, 101484, 103761, 107344, 112835, 119139, 128806, 141519, 157219, 197223, 257483,),
    (31930, 32487, 33742, 34935, 38621, 44072, 47559, 50978, 53002, 55164, 57130, 58835, 60819, 62618, 64415, 66274, 68094, 69627, 71080, 72747, 73765, 74789, 75916, 77069, 78748, 77681, 80148, 81440, 82423, 84404, 86781, 88181, 90301, 92939, 97783, 100342, 104819, 110045, 116103, 127328, 141769, 162673, 198191, 266430,),
    (32418, 31313, 31504, 35197, 36586, 40330, 44854, 47266, 49864, 52327, 53982, 56150, 57857, 59470, 61516, 62610, 63846, 66090, 66852, 67808, 68717, 69782, 70904, 70471, 72344, 72791, 74070, 76094, 78249, 81118, 83369, 86964, 90137, 93185, 96674, 101789, 107717, 115984, 126579, 139546, 163655, 206960, 265981,),
    (29802, 30277, 31474, 32764, 35099, 38455, 41281, 44833, 46869, 49034, 51758, 53092, 54696, 56345, 57491, 58933, 60664, 61492, 62211, 63381, 63901, 64567, 65881, 65274, 66400, 68312, 70720, 76333, 77689, 80344, 82867, 87721, 90828, 95271, 100392, 106643, 115668, 128023, 143129, 164723, 213066, 278943,),
    (30293, 29797, 29270, 32523, 33477, 35793, 39820, 41620, 43915, 46680, 48195, 49706, 51468, 52502, 53751, 55822, 56225, 57118, 58285, 59273, 60115, 55182, 59607, 61625, 64207, 68788, 71791, 74793, 76820, 81006, 85248, 89047, 93521, 100563, 107630, 116660, 127116, 141690, 169043, 210706, 288212,),
    (27788, 29476, 30008, 30400, 32328, 34453, 36451, 39087, 41172, 42829, 44744, 46142, 47524, 49927, 51125, 51670, 52470, 52937, 52576, 52285, 53793, 54872, 57847, 61331, 68388, 69928, 71432, 75494, 81995, 83900, 88723, 94223, 99830, 107533, 117139, 127060, 142644, 177460, 212058, 299689,),
    (29073, 28061, 28276, 30428, 31269, 32496, 35844, 36999, 38541, 40899, 41912, 43278, 46078, 46445, 47114, 48180, 48679, 50258, 48388, 49812, 51721, 54996, 60749, 64183, 66351, 70062, 75789, 79711, 83854, 88346, 94526, 100836, 107996, 116146, 126836, 147892, 182325, 212937, 319162,),
    (27159, 28482, 28330, 28613, 30451, 31748, 33068, 34799, 36329, 37732, 39969, 42216, 42901, 43390, 44426, 44955, 44172, 41585, 45785, 49292, 53751, 61285, 63058, 65739, 70355, 76338, 79535, 83888, 90204, 94751, 100998, 108935, 116182, 129757, 153378, 185133, 221665, 339036,),
    (27704, 26678, 27380, 28929, 29430, 30103, 32363, 33268, 34725, 38153, 38623, 39268, 40960, 41284, 42196, 39282, 41713, 43349, 47268, 55034, 59027, 61680, 65810, 73963, 76118, 79848, 84801, 89740, 95219, 101222, 108276, 117274, 131870, 159729, 189579, 234494, 330901,),
    (26673, 27623, 26962, 27358, 28894, 29652, 30869, 33471, 35493, 36297, 37063, 37999, 38370, 39395, 33047, 38071, 41861, 47856, 56631, 58695, 62078, 68769, 73265, 76107, 80458, 86067, 90759, 95438, 103088, 109223, 120059, 137809, 164871, 196993, 244725, 325647,),
    (26205, 25944, 26656, 27307, 28070, 29443, 33013, 33452, 34087, 35694, 36200, 36917, 30023, 34351, 36732, 42099, 54305, 54507, 58735, 64009, 70865, 73178, 77036, 82866, 85824, 90654, 97914, 102808, 110692, 120508, 143523, 169270, 203849, 250953, 321885,),
    (25980, 26176, 26444, 27064, 30655, 31098, 31871, 33263, 33730, 33880, 32473, 30967, 32535, 37274, 47751, 53366, 56354, 60299, 69535, 70670, 73972, 78553, 82708, 87009, 92654, 98620, 104289, 110975, 127584, 148669, 173893, 208647, 253666, 321068,),
    (25932, 26119, 28447, 29715, 30432, 31253, 32438, 32584, 33915, 23490, 31036, 34103, 42896, 52341, 54028, 57557, 66552, 68594, 71227, 75110, 79929, 83909, 87983, 94900, 99620, 105666, 112130, 133472, 154073, 177610, 213751, 259570, 330573,),
    (27708, 29023, 29088, 29904, 31319, 31531, 32200, 26338, 28766, 34505, 39786, 52397, 53347, 55408, 62918, 66885, 69346, 72232, 78412, 80327, 84471, 92241, 95426, 100650, 103196, 118305, 139207, 157903, 184233, 219978, 270812, 328814,),
    (28878, 29176, 30507, 30945, 31500, 29203, 28496, 33821, 35851, 43326, 52233, 55478, 59763, 66365, 67140, 69923, 75924, 77059, 82053, 87984, 92405, 97103, 98225, 110784, 124663, 145531, 164400, 192921, 230352, 284559, 321298,),
    (30023, 30756, 31312, 32127, 25170, 31366, 33313, 36071, 41505, 52724, 60269, 65771, 65736, 68480, 73099, 76247, 79674, 84602, 90144, 94176, 97013, 100019, 114173, 130411, 149617, 176128, 206822, 253094, 302448, 300779,),
    (31160, 31888, 25440, 27632, 30438, 31631, 34895, 41561, 54607, 65951, 64891, 66944, 70898, 74735, 77650, 81409, 88309, 91563, 95031, 93548, 106584, 119183, 132013, 161938, 189434, 228836, 284196, 300500, 242209,),
    (26098, 29460, 29527, 29057, 31252, 35061, 43646, 61500, 65097, 65546, 69238, 73044, 76154, 79548, 86992, 88385, 92761, 88769, 99836, 110488, 122159, 143204, 172899, 203759, 262145, 299547, 268474, 192377,),
    (29905, 27882, 29189, 31912, 36406, 50591, 63271, 65349, 67756, 72505, 75022, 78080, 84184, 86550, 90710, 88692, 94683, 104171, 116421, 124060, 157942, 185209, 233791, 292108, 280310, 234073, 160766,),
    (28898, 30733, 33866, 43360, 55504, 64428, 66590, 71541, 73701, 76816, 82101, 85665, 88449, 88744, 89645, 99787, 109739, 114352, 140513, 169341, 211875, 273678, 285738, 251080, 207350, 143906,),
    (33135, 40745, 50908, 61446, 66386, 70995, 73012, 75956, 80592, 84410, 86567, 89507, 84645, 95383, 104565, 106187, 128669, 155675, 194512, 254506, 278847, 264472, 225750, 189584, 134076,),
    (49831, 59734, 66320, 70954, 72367, 75486, 79451, 83352, 85498, 88571, 81892, 91283, 100934, 102157, 117285, 145154, 179374, 234496, 266239, 265712, 241743, 207028, 177297, 125703,),
    (66227, 70468, 72044, 75039, 78561, 82952, 84321, 87510, 82253, 89920, 97827, 100400, 106922, 134176, 166754, 217276, 251047, 263074, 250181, 223954, 192342, 164935, 112970,),
    (72046, 74843, 78058, 82325, 83769, 86606, 80848, 87567, 95078, 98862, 99608, 125408, 156417, 201493, 234780, 256309, 257609, 239901, 215631, 188965, 167398, 128578,),
    (77907, 82545, 83275, 86145, 80743, 86478, 92991, 97889, 94245, 118292, 147121, 188037, 218840, 244747, 257719, 253813, 236606, 218039, 197656, 181704, 105378,),
    (82945, 85815, 80035, 86170, 91545, 99171, 92077, 111020, 138786, 173678, 203694, 232420, 253782, 261963, 257412, 244536, 233014, 220130, 163995, 56213,),
    (81702, 84832, 91105, 97805, 87890, 108179, 132012, 165263, 192309, 223467, 250355, 267445, 274452, 272461, 264203, 258223, 204127, 112478, 7548,),
    (91123, 97079, 87870, 107555, 126244, 158694, 191053, 225618, 258669, 283099, 297023, 302883, 302677, 295709, 245383, 154106, 60635, 0,),
    (84910, 108847, 121562, 151306, 195280, 241092, 281222, 313543, 335429, 347783, 352507, 349922, 293028, 198830, 95652, 21349, 0,),
    (119300, 146181, 200510, 256145, 303132, 339244, 364862, 380843, 388008, 387873, 329643, 221847, 110407, 29291, 0, 0,),
    (196914, 257200, 305413, 342135, 369449, 385991, 394065, 392076, 333119, 220944, 97523, 16707, 0, 0, 0,),
    (308190, 342173, 369252, 387238, 395987, 393768, 333205, 219205, 92289, 8224, 0, 0, 0, 0,),
    (367910, 388410, 398436, 397480, 335193, 219960, 92197, 5921, 0, 0, 0, 0, 0,),
    (401731, 401719, 339474, 223975, 94617, 7397, 0, 0, 0, 0, 0, 0,),
    (341972, 226237, 96858, 8649, 0, 0, 0, 0, 0, 0, 0,),
    (97289, 8654, 0, 0, 0, 0, 0, 0, 0, 0,),
    (0, 0, 0, 0, 0, 0, 0, 0, 0,),
    (0, 0, 0, 0, 0, 0, 0, 0,),
    (0, 0, 0, 0, 0, 0, 0,),
    (0, 0, 0, 0, 0, 0,),
    (0, 0, 0, 0, 0,),
    (0, 0, 0, 0,),
    (0, 0, 0,),
    (0, 0,),
    (0,),
)
# fmt: on
EXPECTED = Fraction(276992615, 177209344)


def require(test, message):
    if not test:
        raise ValueError(message)


def up(x, y):
    return -(-x // y)


def gap(lo, hi):
    if lo >= 0 or hi <= 0:
        return 0
    if hi - lo > 1 << 30:
        return min(-lo, hi)
    return up(-lo * hi, hi - lo)


def field(rows):
    n = len(rows)
    require(
        2 <= n <= 64 and all(len(row) == n - i for i, row in enumerate(rows)),
        "bad triangular table",
    )
    return [[rows[min(i, j)][abs(i - j)] for j in range(n)] for i in range(n)]


def validate(f, beta, expected):
    n = len(f)
    require(2 <= n <= 64 and all(len(row) == n for row in f), "bad shape")
    require(
        all(type(v) is int and 0 <= v < 8 * R for row in f for v in row), "density outside [0,8)"
    )
    require(all(f[i][j] == f[j][i] for i in range(n) for j in range(n)), "transposition symmetry")
    require(Fraction(sum(map(sum, f)), R * n * n) == expected, "mass mismatch")
    m = len(beta) // 2
    require(1 <= m <= 16 and len(beta) == 2 * m + 1, "bad knot count")
    require(all(type(b) is int and V // 16 <= b < 8 * V for b in beta), "bad axis ratio")
    require(
        beta[-1] <= V
        and all(
            4 * (y - x) * m * m <= 3 * V * (2 * j + 1)
            for j, (x, y) in enumerate(zip(beta, beta[1:]))
        ),
        "not nested",
    )


def lines(f):
    """Integral in projected length divided by primitive height."""
    n = len(f)
    peak = max(map(max, f))
    best = Fraction(max(map(sum, f)), n * R)
    # Symmetry permits taking the first coordinate as major.
    cutoff = 4
    for h in range(1, cutoff + 1):
        for k in range(1, h + 1):
            if gcd(h, k) != 1:
                continue
            for sign in (1, -1):
                largest = 0
                for c in range(-n * k, n * h + 1):
                    total = 0
                    for i in range(n):
                        lo, hi = k * i + c, k * (i + 1) + c
                        for j in range(max(0, lo // h), min(n, up(hi, h))):
                            length = min(hi, (j + 1) * h) - max(lo, j * h)
                            total += length * f[i][j if sign == 1 else n - 1 - j]
                    largest = max(largest, total)
                best = max(best, Fraction(largest, R * n * h * k))
    tail = Fraction(peak, R * (cutoff + 1))
    require(max(best, tail) < 2, "line load")
    return best, tail


class Reference:
    """Independent Python implementation using ordered event intervals."""

    def __init__(self, f, beta):
        self.f, self.beta = f, beta
        self.n, self.m = len(f), len(beta) // 2
        self.Q = self.n * W
        self.peak = max(map(max, f))
        self.flat = max(
            up(sum(self.at(i, j - (i < a), rev) for i in range(self.n)), self.n)
            for rev in (0, 1)
            for j in range(self.n + 1)
            for a in range(self.n + 1)
        )

    def at(self, i, j, rev):
        if 0 <= i < self.n and 0 <= j < self.n:
            return self.f[i][self.n - 1 - j if rev else j]
        return 0

    def coeff(self, S, D):
        m, B, Q = self.m, self.beta, self.Q
        j = max(
            t for t, b in enumerate(B) if V * (S * m) ** 2 + b * (D * m) ** 2 >= V * (t * Q) ** 2
        )
        if j == 2 * m:
            return B[j], j
        db = B[j + 1] - B[j]
        num = V * (B[j] * (2 * j + 1) * Q**2 + db * ((S * m) ** 2 - (j * Q) ** 2))
        return num // (V * (2 * j + 1) * Q**2 - db * (D * m) ** 2), j

    def data(self, x, y, d):
        D = abs(x - y)
        bl, lo = self.coeff(x + y, max(0, D - d))
        bh, hi = self.coeff(x + y + 2 * d, D + d)
        values = [bl, bh] + list(self.beta[lo + 1 : hi + 1])
        low, high = min(values), 1 + max(values)
        error = high - low
        if lo == hi and lo < 2 * self.m:
            db = self.beta[lo + 1] - self.beta[lo]
            a = D + d if db > 0 else max(0, D - d)
            den = V * (2 * lo + 1) * self.Q**2 - db * (self.m * a) ** 2
            num = abs(db) * self.m**2 * ((V + high) * d * d + 2 * (high - low) * (D + d) * d)
            error = min(error, 1 + up(num, 2 * den))
        points = [(i, j, self.coeff(i + j, i - j)[0]) for j in (y, y + d) for i in (x, x + d)]
        return points, low, high, error

    def chord(self, rev, x, y, u, k, P):
        if rev:
            y = self.Q - y
        # Positions multiplied by k. Midpoints identify the open cells.
        a, b = sorted((x * k, (x + u) * k))
        start = x * k - y * P
        events = sorted(
            {a, b}
            | {i * W * k for i in range(self.n + 1)}
            | {start + j * W * P for j in range(self.n + 1)}
        )
        total = 0
        for v, w in zip(events, events[1:]):
            if w <= a or b <= v:
                i = (v + w) // (2 * W * k)
                j = (v + w - 2 * start) // (2 * W * P)
                total += (w - v) * self.at(i, j, rev)
        return up(total, k * self.Q)

    def end(self, data, rev, k, P):
        points, low, high, error = data
        p, q = (P - k, P + k) if rev else (P + k, P - k)
        step, mass, v = [], [], []
        for x, y, B in points:
            num = -2 * P * (V * (x + y) * p + B * (x - y) * q)
            den = V * p * p + B * q * q
            u = abs(num) // den * (1 if num >= 0 else -1)
            step.append(u)
            mass.append(self.chord(rev, x, y, u, k, P))
            v.append(q * q * u + 2 * P * q * (x - y))
        amin, amax = V * p * p + low * q * q, V * p * p + high * q * q
        es = up(
            4 * amax + (high - low) * (max(v) - min(v)) + 4 * error * max(map(abs, v)), 4 * amin
        )
        return step, mass, es

    def bend(self, data, rev, d, lo_num, h, P, left, right):
        points, low, high, _ = data
        x, y, _ = points[0]
        D, S = abs(x - y) + d, x + y + 2 * d
        if rev:
            y = self.Q - y - d
        a, _, el = left
        b, _, eh = right
        limit = self.peak * self.Q
        if max(el, eh) >= self.Q:
            return [limit] * 8
        sigma = -1 if rev else 1
        pa, pb, qa, qb = P + sigma * lo_num, P + sigma * h, P - sigma * lo_num, P - sigma * h
        amin = V * min(pa, pb) ** 2 + low * min(qa, qb) ** 2
        da = max(abs(V * (pa + pb) - v * (qa + qb)) for v in (low, high))
        r = max(lo_num * max(map(abs, a)), h * max(map(abs, b)))
        st = max(abs(h * i - lo_num * j) for i, j in zip(b, a))
        es = lo_num * el + h * eh
        main = 2 * P * (S * V + D * high) + (V + high) * (r + es)
        er = max(el, eh) + up(main * (h - lo_num) + da * (st + es), amin * (h - lo_num))
        if er >= self.Q:
            return [limit] * 8
        z = [p[0] + u for steps in (a, b) for p, u in zip(points, steps)]
        zl, zh, ul, uh = min(z), max(z), min(a + b), max(a + b)
        yl = y + min((ul - er) * v for v in (lo_num, h)) // P
        yh = y + d + up(max((uh + er) * v for v in (lo_num, h)), P)
        xs = range(max(0, (zl - er - 1) // W), min(self.n, 1 + (zh + er + 1) // W))
        ys = range(max(0, (yl - 1) // W), min(self.n, 1 + (yh + 1) // W))

        def f(i, j):
            return self.at(i, j, rev)

        def cost(change):
            return max(0, -change if ul < 0 else 0, change if uh > 0 else 0)

        loc = max((f(i, j) for i in xs for j in ys), default=0)
        loss = loc * er + 2 * gap(ul, uh) * f(x // W, y // W)
        extra = [0] * 8
        for i in range(self.n + 1):
            factor = gap(zl - i * W, zh - i * W)
            if factor:
                loss += factor * max((cost(f(i, j) - f(i - 1, j)) for j in ys), default=0)
        for j in range(self.n + 1):
            if not y * P - (x + d) * h <= j * W * P <= (y + d) * P + (self.Q - x) * h:
                continue
            v = j * W - y
            L = x + min((v - d) * P // k for k in (lo_num, h))
            H = x + d + max(up(v * P, k) for k in (lo_num, h))
            if L < zh and H > zl:
                loss += gap(zl - H, zh - L) * max(
                    (cost(f(i, j) - f(i, j - 1)) for i in xs), default=0
                )
            for i in range(self.n + 1):
                if not L < i * W < H or min(x + d, zh) < i * W < max(x, zl):
                    continue
                mix = f(i, j) + f(i - 1, j - 1) - f(i - 1, j) - f(i, j - 1)
                if mix > 0:
                    for side, t in enumerate((lo_num, h)):
                        for idx, (px, py, _) in enumerate(points):
                            y0 = self.Q - py if rev else py
                            num = (j * W - y0) * P
                            if i * W - L < H - i * W:
                                charge = i * W - px - num // t
                            else:
                                charge = px + up(num, t) - i * W
                            extra[4 * side + idx] += mix * max(0, charge)
        if loss + max(extra) >= limit:
            return [limit] * 8
        return [loss + v for v in extra]

    def box(self, x, y, d, N):
        P = N * N
        scores = [4 * self.flat**2] * 4
        for swap in (False, True):
            data = self.data(y, x, d) if swap else self.data(x, y, d)
            for rev in (False, True):
                left = self.end(data, rev, 1, P)
                for k in range(1, N):
                    lo_num, h = k * k, (k + 1) ** 2
                    right = self.end(data, rev, h, P)
                    costs = self.bend(data, rev, d, lo_num, h, P, left, right)
                    cap = self.flat if h * self.n <= P else self.peak
                    values = []
                    for i, (h0, h1) in enumerate(zip(left[1], right[1])):
                        a = (h0 + up(costs[i], self.Q)) ** 2
                        b = (h1 + up(costs[i + 4], self.Q)) ** 2
                        values.append(up(a + b, 2) + up(max(0, b - a) * (h - lo_num), 6 * lo_num))
                    if max(values) > cap**2:
                        values = [cap**2] * 4
                    for idx, val in zip((0, 2, 1, 3) if swap else range(4), values):
                        scores[idx] += (h - lo_num) * val
                    left = right
        return max(scores)


ACCEL = r"""
/* Integer enclosure for a family of nested ellipses. See R2_PROOF. */
#include <stdint.h>
#include <stdlib.h>
typedef int64_t I;
typedef __int128 Z;
enum { W=65536, V=262144, R=65536, MAXN=64 };
static inline I mn(I x,I y){return x<y?x:y;}
static inline I mx(I x,I y){return x>y?x:y;}
static inline I ab(I x){return x>=0?x:-x;}
static inline Z zabs(Z x){return x>=0?x:-x;}
static inline I dn(I x,I y){return x/y-(x%y<0);}
static inline I up(I x,I y){return -dn(-x,y);}
static inline I zu(Z x,Z y){return (I)((x+y-1)/y);} /* x>=0,y>0 */
static inline I gap(I l,I h){
    if(l>=0 || h<=0) return 0;
    if(h-l>(1LL<<30))return mn(-l,h);
    return up((-l)*h,h-l);
}
typedef struct {
    I n,Q,m,peak,flat;
    const I *b;
    I f[2][MAXN+2][MAXN+2];
    I mix[2][MAXN+1][MAXN+1];
} Board;
static void setup(Board *b,I n,I m,const I *f,const I *beta){
    b->n=n;b->Q=n*W;b->m=m;b->peak=b->flat=0;b->b=beta;
    for(I rev=0;rev<2;rev++){
        for(I i=0;i<n;i++)for(I j=0;j<n;j++){
            I c=f[i*n+(rev?n-1-j:j)];
            b->f[rev][i+1][j+1]=c;b->peak=mx(b->peak,c);
        }
        for(I j=0;j<=n;j++){
            I z=0;
            for(I i=1;i<=n;i++)z+=b->f[rev][i][j+1];
            b->flat=mx(b->flat,up(z,n));
            for(I i=1;i<=n;i++){
                z+=b->f[rev][i][j]-b->f[rev][i][j+1];
                b->flat=mx(b->flat,up(z,n));
            }
        }
        for(I i=0;i<=n;i++)for(I j=0;j<=n;j++){
            b->mix[rev][i][j]=mx(0,b->f[rev][i+1][j+1]-b->f[rev][i+1][j]
                                      -b->f[rev][i][j+1]+b->f[rev][i][j]);
        }
    }
}
/* B at the solution of r=S^2+B(r)D^2, rounded down in units of 1/V.
   S,D are in board ticks. Knots are (j/m)^2. */
static I coeff(const Board *b,I S,I D,I *seg){
    I m=b->m,l=0,h=2*m+1;
    I U=S*S*m*m,T=D*D*m*m,A=b->Q*b->Q;
    while(l+1<h){
        I j=(l+h)/2;
        if((Z)V*(U-j*j*A)+(Z)b->b[j]*T>=0)l=j;else h=j;
    }
    *seg=l;
    if(l==2*m)return b->b[l];
    I db=b->b[l+1]-b->b[l];
    return (I)((Z)V*((Z)b->b[l]*(2*l+1)*A+(Z)db*(U-l*l*A))/
               ((Z)V*(2*l+1)*A-(Z)db*T));
}
typedef struct {
    I x[4],y[4],B[4],blo,bhi,err,Smax,Dmax;
} Box;
static void init(const Board *b, Box *p,I x,I y,I d){
    I D=ab(x-y),m=b->m,Q=b->Q,lo,hi,tmp;
    p->Smax=x+y+2*d;p->Dmax=D+d;
    I bl=coeff(b,x+y,mx(0,D-d),&lo),bh=coeff(b,x+y+2*d,D+d,&hi);
    p->blo=mn(bl,bh);p->bhi=mx(bl,bh);
    for(I j=lo+1;j<=hi;j++){
        p->blo=mn(p->blo,b->b[j]);p->bhi=mx(p->bhi,b->b[j]);
    }
    p->bhi++;
    for(I i=0;i<4;i++){
        I X=x+(i&1)*d,Y=y+(i>>1)*d;
        p->x[i]=X;p->y[i]=Y;p->B[i]=coeff(b,X+Y,X-Y,&tmp);
    }
    p->err=p->bhi-p->blo;
    if(lo==hi && lo<2*m){
        I diff=b->b[lo+1]-b->b[lo];
        I a=diff>0?D+d:mx(0,D-d);
        Z den=(Z)V*(2*lo+1)*Q*Q-(Z)diff*m*m*a*a;
        Z num=(Z)ab(diff)*m*m*((Z)(V+p->bhi)*d*d+2*(Z)(p->bhi-p->blo)*(D+d)*d);
        p->err=mn(p->err,1+zu(num,2*den));
    }
}
/* Signed step u to the other intersection. Positions x,y are in ticks.
   The major coordinate is multiplied by k (slope magnitude k/P) in chord(). */
typedef struct {I u[4],mass[4],err;} End;
static I chord(const Board *b,I rev,I x,I y,I u,I k,I P){
    const I (*f)[MAXN+2]=b->f[rev];
    if(rev)y=b->Q-y;
    I A=k*(x+mn(0,u)),B=k*(x+mx(0,u));
    I c=x*k-y*P,dx=W*k,dy=W*P;
    I a=mx(0,c),i=a/dx,j=mx(0,-c)/dy;
    I X=(i+1)*dx,Y=c+(j+1)*dy,z=0;
    while(i<b->n && j<b->n){
        I h=mn(X,Y);
        I len=mx(0,mn(h,A)-a)+mx(0,h-mx(a,B));
        z+=len*f[i+1][j+1];
        a=h;
        if(X==h){i++;X+=dx;}
        if(Y==h){j++;Y+=dy;}
    }
    return up(z,k*b->Q);
}
/* Adjacent boxes often test the same corner. Cache each exact ray once. */
typedef struct {I u,mass;} Ray;
static void trace(const Board *b,I x,I y,I B,I rev,I N,Ray *r){
    I P=N*N;
    for(I j=1;j<=N;j++){
        I k=j*j,a=P+(rev?-k:k),c=2*P-a;
        Z v=-2*(Z)P*((Z)V*(x+y)*a+(Z)B*(x-y)*c);
        I u=(I)(v/((Z)V*a*a+(Z)B*c*c)); /* truncation error at most one */
        r[j].u=u;
        r[j].mass=chord(b,rev,x,y,u,k,P);
    }
}
static void endpoint(const Box *p,I rev,I j,I P,Ray *r[4],End *e){
    I k=j*j,a=P+(rev?-k:k),c=2*P-a;
    Z vmin=0,vmax=0,base=(Z)V*a*a;
    for(I i=0;i<4;i++){
        I u=r[i][j].u;
        e->u[i]=u;e->mass[i]=r[i][j].mass;
        Z t=(Z)c*c*u+2*(Z)P*c*(p->x[i]-p->y[i]);
        if(!i || t<vmin)vmin=t;
        if(!i || t>vmax)vmax=t;
    }
    Z low=base+(Z)p->blo*c*c,high=base+(Z)p->bhi*c*c;
    Z mag=zabs(vmin)>zabs(vmax)?zabs(vmin):zabs(vmax);
    e->err=zu(4*high+(p->bhi-p->blo)*(vmax-vmin)+4*p->err*mag,4*low);
}
static I rtError(const Box *p,I rev,I l,I h,I P,const End *a,const End *e){
    I pa=P+(rev?-l:l),pb=P+(rev?-h:h),qa=2*P-pa,qb=2*P-pb;
    I step=0,rmax=0;
    for(I i=0;i<4;i++){
        step=mx(step,ab(h*e->u[i]-l*a->u[i]));
        rmax=mx(rmax,mx(ab(h*e->u[i]),ab(l*a->u[i])));
    }
    I er=l*a->err+h*e->err;
    Z amin=(Z)V*mn(pa,pb)*mn(pa,pb)+(Z)p->blo*mn(qa,qb)*mn(qa,qb);
    I da=mx(ab(V*(pa+pb)-p->blo*(qa+qb)),ab(V*(pa+pb)-p->bhi*(qa+qb)));
    Z main=2*(Z)P*(p->Smax*V+p->Dmax*p->bhi)+(Z)(V+p->bhi)*(rmax+er);
    return mx(a->err,e->err)+zu(main*(h-l)+(Z)da*(step+er),amin*(h-l));
}
/* Bounding the sum of concave bends of an ordered list of line events.
   Result in density units times ticks, rounded upwards. */
static void bend(I add[8],const Board *b,const Box *p,I rev,I d,I l,I h,I P,const End *a,const End *e){
    I Q=b->Q,n=b->n,x=p->x[0],y=rev?Q-p->y[0]-d:p->y[0];
    const I (*f)[MAXN+2]=b->f[rev];
    if(a->err>=Q||e->err>=Q)goto trivial;
    I er=rtError(p,rev,l,h,P,a,e);
    if(er>=Q)goto trivial;
    I zl=a->u[0]+x,zh=zl,ul=a->u[0],uh=ul;
    for(I i=0;i<4;i++){
        I v=mn(a->u[i],e->u[i]),w=mx(a->u[i],e->u[i]);
        zl=mn(zl,p->x[i]+v);zh=mx(zh,p->x[i]+w);
        ul=mn(ul,v);uh=mx(uh,w);
    }
    I yl=y+dn((ul-er)*((ul-er)<0?h:l),P);
    I yh=y+d+up((uh+er)*((uh+er)>0?h:l),P);
    I il=mx(0,dn(zl-er-1,W)),ih=mn(n-1,dn(zh+er+1,W));
    I jl=mx(0,dn(yl-1,W)),jh=mn(n-1,dn(yh+1,W));
    I loc=0;
    for(I i=il;i<=ih;i++)for(I j=jl;j<=jh;j++)loc=mx(loc,f[i+1][j+1]);
    I penalty=loc*er+2*gap(ul,uh)*f[x/W+1][y/W+1];
    for(I i=mx(0,up(zl,W));i<=n && i*W<zh;i++){
        I c=0;
        for(I j=jl;j<=jh;j++){
            I df=f[i+1][j+1]-f[i][j+1];
            if(ul<0)c=mx(c,-df);
            if(uh>0)c=mx(c,df);
        }
        penalty+=c*gap(zl-i*W,zh-i*W);
    }
    I j0=mx(0,up(y*P-(x+d)*h,W*P)),j1=mn(n,dn((y+d)*P+(Q-x)*h,W*P));
    for(I j=j0;j<=j1;j++){
        I v=j*W-y,w=v-d;
        I low=x+dn(w*P,w<0?l:h),high=x+d+up(v*P,v>0?l:h);
        if(low<zh && high>zl && il<=ih){
            I c=0;
            for(I i=il;i<=ih;i++){
                I df=f[i+1][j+1]-f[i+1][j];
                if(ul<0)c=mx(c,-df);
                if(uh>0)c=mx(c,df);
            }
            penalty+=c*gap(zl-high,zh-low);
        }
        for(I i=mx(0,up(low,W));i<=n && i*W<high;i++){
            if(i*W>mn(x+d,zh) && i*W<mx(x,zl))continue;
            I c=b->mix[rev][i][j];
            if(c && i*W>low){
                /* Either positive part convexifies a downward bend.
                   Pick the side with shorter maximum excursion. */
                int below=(i*W-low<high-i*W);
                for(I t=0;t<2;t++)for(I r=0;r<2;r++){
                    I num=(v-r*d)*P,den=t?h:l;
                    I amount=below?i*W-x-dn(num,den):x+d+up(num,den)-i*W;
                    I idx=4*t+2*(r^rev)+(below?0:1);
                    add[idx]+=c*mx(0,amount);
                    add[idx^1]+=c*mx(0,amount-d);
                }
            }
        }
        if(penalty>=b->peak*Q)goto trivial;
    }
    for(I i=0;i<8;i++){
        add[i]+=penalty;
        if(add[i]>=b->peak*Q)goto trivial;
    }
    return;
trivial:
    for(I i=0;i<8;i++)add[i]=b->peak*Q;
}
/* At all slopes use one common cap decision for the four spatial corners. */
void batch(I n,I m,const I *f,const I *beta,I N,I d,I count,const I *xy,I *out){
    Board board={0};
    Board *b=&board;
    setup(b,n,m,f,beta);
    if(count<1 || count>64)return; /* Python enforces this batch limit. */
    I P=N*N,T[64][4]={{0}},cx[256],cy[256];
    Ray *memo=malloc(4*count*(N+1)*sizeof(Ray));
    if(!memo){for(I i=0;i<count;i++)out[i]=-1;return;}
    for(I chart=0;chart<4;chart++){
      I used=0,rev=chart&1;
      for(I z=0;z<count;z++){
        I x=xy[2*z],y=xy[2*z+1];Box p;
        init(b,&p,chart<2?x:y,chart<2?y:x,d);
        Ray *r[4];
        for(I i=0;i<4;i++){
            I j=0;
            while(j<used && (cx[j]!=p.x[i] || cy[j]!=p.y[i]))j++;
            r[i]=memo+j*(N+1);
            if(j==used){
                cx[j]=p.x[i];cy[j]=p.y[i];used++;
                trace(b,cx[j],cy[j],p.B[i],rev,N,r[i]);
            }
        }
        End old,cur;
        endpoint(&p,rev,1,P,r,&old);
        for(I i=0;i<4;i++)T[z][i]+=b->flat*b->flat;
        for(I k=1;k<N;k++){
            I l=k*k,h=(k+1)*(k+1),q=h-l;
            endpoint(&p,rev,k+1,P,r,&cur);
            I add[8]={0};
            bend(add,b,&p,rev,d,l,h,P,&old,&cur);
            I cap=(h*b->n<=P)?b->flat:b->peak;
            I s[4],maxi=0;
            for(I i=0;i<4;i++){
                I a=old.mass[i]+up(add[i],b->Q),c=cur.mass[i]+up(add[i+4],b->Q);
                a*=a;c*=c;
                I extra=c>a?up((c-a)*q,6*l):0;
                s[i]=(a+c+1)/2+extra;
                maxi=mx(maxi,s[i]);
            }
            for(I i=0;i<4;i++){
                I idx=chart<2?i:2*(i&1)+(i>>1);
                T[z][idx]+=q*(maxi>cap*cap?cap*cap:s[i]);
            }
            old=cur;
        }
    }
    }
    free(memo);
    for(I i=0;i<count;i++)out[i]=mx(mx(T[i][0],T[i][1]),mx(T[i][2],T[i][3]));
}
/* Each bin contributes a lower bound for its average earlier mass.
   This routine is only for the fixed-clock variational upper certificate. */
typedef struct {I u,er;} Cut;
static Cut cut(I x,I y,I b,I rev,I k,I P){
    I a=P+(rev?-k:k),c=2*P-a;
    Z low=(Z)V*a*a+(Z)b*c*c;
    I u=(I)(-2*(Z)P*((Z)V*(x+y)*a+(Z)b*(x-y)*c)/low);
    Z t=(Z)c*c*u+2*(Z)P*c*(x-y);
    Cut ans={u,1+zu(zabs(t),low)};
    return ans;
}
static I ce(I x,I y,I b,I rev,I l,I h,I P,Cut a,Cut e){
    I pa=P+(rev?-l:l),pb=P+(rev?-h:h),qa=2*P-pa,qb=2*P-pb;
    I step=ab(h*e.u-l*a.u),rmax=mx(ab(h*e.u),ab(l*a.u));
    I er=l*a.er+h*e.er;
    Z amin=(Z)V*mn(pa,pb)*mn(pa,pb)+(Z)b*mn(qa,qb)*mn(qa,qb);
    I da=mx(ab(V*(pa+pb)-b*(qa+qb)),ab(V*(pa+pb)-(b+1)*(qa+qb)));
    Z main=2*(Z)P*((x+y)*V+ab(x-y)*(b+1))+(Z)(V+b+1)*(rmax+er);
    return mx(a.er,e.er)+zu(main*(h-l)+(Z)da*(step+er),amin*(h-l));
}
static I lower(I l0,I l1,I l,I h){
    return mx(0,dn(l0+l1,2)-up(mx(0,l0-l1)*(h-l),6*l));
}
static void dualrow(const Board *b,I X,I Y,I N,I *out){
    I Q=b->Q,n=b->n,P=N*N,junk,bs=coeff(b,X+Y,X-Y,&junk),norm=0;
    for(I i=0;i<n*n;i++)out[i]=0;
    for(I chart=0;chart<4;chart++){
        I rev=chart&1,x=chart<2?X:Y,y=chart<2?Y:X,ry=rev?Q-y:y;
        Cut prev=cut(x,y,bs,rev,1,P);
        for(I k=1;k<N;k++){
            I l=k*k,h=(k+1)*(k+1);
            Cut cur=cut(x,y,bs,rev,h,P);
            if(prev.er>=Q||cur.er>=Q){prev=cur;continue;}
            I er=ce(x,y,bs,rev,l,h,P,prev,cur);
            if(er>=Q){prev=cur;continue;}
            I L0=x+mn(0,prev.u-er),L1=x+mn(0,cur.u-er);
            I H0=x+mx(0,prev.u+er),H1=x+mx(0,cur.u+er);
            I c=x*(l+h)-ry*2*P,dx=W*(l+h),dy=W*2*P;
            I i=mx(0,c)/dx,j=mx(0,-c)/dy;
            I tx=(i+1)*dx,ty=c+(j+1)*dy;
            I sz=0,ids[2*MAXN],width[2*MAXN],mass=0;
            while(i<n && j<n){
                I v=j*W-ry;
                I x0=mx(i*W,x+up(v*P,l)),x1=mx(i*W,x+up(v*P,h));
                I z0=mn((i+1)*W,x+dn((v+W)*P,l)),z1=mn((i+1)*W,x+dn((v+W)*P,h));
                I len=lower(mn(z0,L0)-x0,mn(z1,L1)-x1,l,h)
                     +lower(z0-mx(x0,H0),z1-mx(x1,H1),l,h);
                if(len){
                    I J=rev?n-1-j:j;
                    ids[sz]=chart<2?i*n+J:J*n+i;
                    width[sz++]=len;
                    mass+=len*b->f[rev][i+1][j+1];
                }
                I vmin=mn(tx,ty);
                if(tx==vmin){i++;tx+=dx;}
                if(ty==vmin){j++;ty+=dy;}
            }
            I test=mass/Q;
            norm+=test*test*(h-l);
            for(I j=0;j<sz;j++)out[ids[j]]+=test*(h-l)*width[j];
            prev=cur;
        }
    }
    out[n*n]=norm;
}
void rows(I n,I m,const I *f,const I *beta,I N,I count,const I *xy,I *out){
    Board b={0};
    setup(&b,n,m,f,beta);
    for(I i=0;i<count;i++)dualrow(&b,xy[2*i],xy[2*i+1],N,out+i*(n*n+1));
}
"""
PRICE_DEN = 100000000000
# Axes and slope-minus-one diagonals, then pivot coordinates in half-cell units.
# fmt: off
LINE_PRICES = [('d', 81, 18371388), ('d', 80, 36633601), ('d', 79, 46290641), ('d', 78, 52011963), ('d', 77, 54751305), ('d', 76, 52648370), ('d', 75, 44722249), ('d', 74, 29370426), ('d', 73, 4124535), ('a', 51, 2874722472), ('a', 50, 2680435639), ('a', 49, 2492305143), ('a', 48, 2299024172), ('a', 47, 2099168105), ('a', 46, 1895502929), ('a', 45, 1691455720), ('a', 44, 1492371841), ('a', 43, 1293653136), ('a', 42, 1098253819), ('a', 41, 907698620), ('a', 40, 722663186), ('a', 39, 545431204), ('a', 38, 371991037), ('a', 37, 205600880), ('a', 36, 68741896), ('a', 35, 7351074), ('a', 0, 184084979)]
PIVOT_PRICES = (
    (0, 0, 1828575002), (0, 2, 162889466), (0, 16, 120344831), (0, 18, 193904045), (0, 20, 252482165),
    (0, 22, 200160726), (0, 26, 847188826), (0, 28, 261628924), (0, 30, 255411690), (0, 32, 359938133),
    (0, 34, 394487869), (0, 38, 801538247), (0, 40, 279438607), (0, 42, 281231673), (0, 44, 324607538),
    (0, 46, 315128765), (0, 48, 355300921), (0, 50, 160529656), (0, 53, 290307533), (0, 54, 661583706),
    (0, 56, 285542261), (0, 58, 327248579), (0, 60, 330207617), (0, 62, 311901386), (0, 64, 312718986),
    (0, 66, 311274255), (0, 68, 311694309), (0, 71, 257102002), (0, 73, 238237077), (0, 74, 152207971),
    (0, 77, 329175341), (0, 79, 255617892), (0, 81, 219821337), (0, 82, 291143616), (0, 84, 10345290),
    (0, 85, 28436539), (0, 86, 4405804), (1, 2, 3988777502), (1, 4, 2525188870), (1, 6, 2757286058),
    (1, 8, 2213202742), (1, 10, 1956814721), (1, 12, 1821859256), (1, 14, 1781792076), (1, 16, 1598797054),
    (1, 18, 1429215730), (1, 20, 1270484250), (1, 22, 1266534960), (1, 24, 1140236817), (1, 25, 466307393),
    (1, 26, 392221514), (1, 28, 921679008), (1, 30, 988635196), (1, 32, 861167887), (1, 34, 752838483),
    (1, 36, 761606714), (1, 37, 537179576), (1, 38, 179996719), (1, 40, 715999769), (1, 42, 757156812),
    (1, 44, 695979404), (1, 46, 689014355), (1, 48, 626710295), (1, 50, 524882637), (1, 51, 374775118),
    (1, 52, 266552127), (1, 53, 581824317), (1, 54, 22844144), (1, 56, 563477972), (1, 58, 529140554),
    (1, 60, 505001536), (1, 62, 502360027), (1, 64, 468264907), (1, 66, 460887324), (1, 68, 409289792),
    (1, 70, 554739097), (1, 72, 465736643), (1, 75, 526995292), (1, 77, 225980746), (1, 79, 193921574),
    (1, 81, 81556682), (1, 84, 273873653), (1, 86, 79182716), (1, 87, 133288697), (1, 89, 101347341),
    (2, 4, 1160906446), (2, 6, 553590237), (2, 8, 3552867), (2, 91, 4457132), (2, 93, 39987731),
    (3, 90, 211610972), (3, 92, 92557007), (3, 93, 22130257), (3, 95, 57401526), (4, 5, 715011295),
    (4, 6, 777386554), (4, 92, 53820597), (4, 95, 1334184), (5, 8, 161136890), (5, 10, 333389293),
    (5, 12, 193687988), (5, 14, 191685959), (5, 16, 149279670), (5, 18, 120951541), (5, 20, 101342709),
    (5, 22, 147835416), (5, 24, 112080538), (5, 26, 108361909), (5, 28, 130808573), (5, 30, 113678249),
    (5, 32, 100759073), (5, 34, 99866966), (5, 36, 126321490), (5, 38, 57775924), (5, 40, 83785813),
    (5, 42, 83399363), (5, 44, 71573552), (5, 46, 69646595), (5, 48, 58446755), (5, 50, 74946549),
    (5, 52, 73775006), (5, 56, 32792084), (5, 58, 30990096), (5, 60, 29150627), (5, 62, 25966719),
    (5, 64, 14056300), (5, 66, 18152696), (5, 68, 24729214), (5, 70, 61653750), (5, 72, 42189764),
    (5, 74, 60932834), (5, 77, 9524747), (5, 85, 49835741), (5, 87, 67064052), (5, 89, 32071360),
    (5, 94, 71506570), (6, 6, 639605219), (6, 8, 523490384), (6, 9, 115726929), (6, 12, 351941959),
    (6, 13, 78287286), (6, 14, 280971800), (6, 15, 31658227), (6, 16, 289041916), (6, 18, 255914729),
    (6, 20, 217664760), (6, 89, 50953510), (6, 96, 32132251), (6, 97, 22468301), (7, 10, 386729713),
    (7, 22, 171198158), (7, 24, 160855216), (7, 26, 148235425), (7, 28, 134466645), (7, 30, 99493261),
    (7, 32, 92738763), (7, 34, 93017907), (7, 36, 62113904), (7, 38, 50542266), (7, 40, 21331783),
    (7, 42, 22968952), (7, 44, 17476460), (7, 46, 17118934), (7, 48, 37509712), (7, 50, 26530497),
    (7, 52, 19898355), (7, 54, 17596236), (7, 56, 37092808), (7, 58, 35170934), (7, 60, 35504588),
    (7, 62, 38732253), (7, 64, 23895727), (7, 66, 44242177), (7, 68, 47007085), (7, 70, 71760221),
    (7, 72, 65458965), (7, 75, 31144677), (7, 76, 43622546), (7, 78, 50982627), (7, 79, 199457),
    (7, 80, 49895965), (7, 83, 47792739), (7, 85, 20485082), (7, 86, 93332635), (7, 91, 20238555),
    (7, 96, 84955091), (8, 9, 506679731), (8, 10, 668803789), (8, 38, 97752718), (8, 40, 108000166),
    (8, 42, 94795014), (8, 44, 93462452), (8, 46, 90535183), (8, 50, 83859273), (8, 52, 72228764),
    (8, 99, 2766609), (9, 12, 380762450), (9, 14, 294705520), (9, 16, 229424671), (9, 18, 195899411),
    (9, 20, 200136701), (9, 22, 133874609), (9, 24, 124223424), (9, 26, 119022112), (9, 28, 92688069),
    (9, 30, 99729416), (9, 32, 101614521), (9, 34, 95694532), (9, 36, 92309135), (9, 48, 69417695),
    (9, 54, 45233631), (9, 56, 52846629), (9, 58, 49329566), (9, 60, 54614794), (9, 62, 45190261),
    (9, 64, 47381422), (9, 66, 61481223), (9, 68, 69924980), (9, 71, 94048379), (9, 72, 77605733),
    (9, 74, 61412305), (9, 76, 73782382), (9, 79, 75497361), (9, 81, 70195863), (9, 83, 82978111),
    (9, 84, 60282878), (9, 86, 130787001), (9, 89, 77538711), (9, 90, 54730980), (9, 92, 142981037),
    (9, 97, 2677323), (9, 98, 202855922), (9, 99, 6680937), (10, 11, 265891824), (10, 12, 730742669),
    (10, 94, 159662843), (10, 101, 32465820), (11, 14, 341099671), (11, 16, 214628458), (11, 18, 199324093),
    (11, 20, 166950072), (11, 22, 140941745), (11, 24, 129246884), (11, 26, 114155863), (11, 28, 111348152),
    (11, 30, 109373881), (11, 32, 99836148), (11, 34, 94888082), (11, 36, 84199038), (11, 38, 102242188),
    (11, 40, 101318608), (11, 42, 83480472), (11, 44, 86280326), (11, 46, 86114820), (11, 48, 64638653),
    (11, 50, 81643286), (11, 52, 73266657), (11, 54, 56727844), (11, 56, 64732580), (11, 58, 67788522),
    (11, 60, 62574569), (11, 62, 70980749), (11, 64, 74194516), (11, 66, 68071408), (11, 68, 113404820),
    (11, 71, 96370051), (11, 72, 90713950), (11, 74, 106001304), (11, 77, 78783782), (11, 79, 113657490),
    (11, 81, 50221975), (11, 82, 103839622), (11, 84, 64359870), (11, 87, 116562105), (11, 89, 43599840),
    (11, 91, 25770395), (11, 92, 13191557), (11, 95, 1794487), (11, 100, 148877924), (11, 101, 13647596),
    (12, 14, 513842114), (12, 16, 299536985), (12, 95, 48829361), (13, 13, 230443322), (13, 18, 168276770),
    (13, 20, 228348991), (13, 22, 155997136), (13, 24, 152217550), (13, 26, 127633825), (13, 28, 120085009),
    (13, 30, 113707537), (13, 32, 106434712), (13, 34, 99495707), (13, 36, 96284313), (13, 38, 98136273),
    (13, 40, 95466474), (13, 42, 87115555), (13, 44, 84797299), (13, 46, 77979297), (13, 48, 72567458),
    (13, 50, 76932373), (13, 52, 76494181), (13, 54, 74325659), (13, 56, 81148966), (13, 58, 71897724),
    (13, 60, 76873151), (13, 62, 95945103), (13, 64, 91978195), (13, 66, 88336917), (13, 68, 130261292),
    (13, 70, 110884016), (13, 72, 103168230), (13, 74, 117283026), (13, 76, 146849305), (13, 79, 62652080),
    (13, 80, 127749355), (13, 82, 63214794), (13, 84, 153281485), (13, 87, 40921332), (13, 88, 77549315),
    (13, 90, 156803682), (13, 94, 38818492), (13, 95, 55031167), (13, 97, 28374423), (14, 15, 123647069),
    (14, 16, 551100376), (14, 18, 412409606), (14, 89, 27614133), (14, 92, 136298913), (14, 97, 18204612),
    (14, 101, 40021311), (15, 20, 211187017), (15, 22, 246893460), (15, 24, 209630103), (15, 26, 154857356),
    (15, 28, 144080588), (15, 30, 125814573), (15, 32, 107118289), (15, 34, 106930163), (15, 36, 33730090),
    (15, 38, 28095670), (15, 40, 18018656), (15, 42, 80864619), (15, 44, 85515751), (15, 46, 91278159),
    (15, 48, 87896889), (15, 50, 91937275), (15, 52, 91531960), (15, 54, 79464441), (15, 56, 85324028),
    (15, 58, 87789213), (15, 60, 105894447), (15, 63, 91189588), (15, 64, 144404226), (15, 66, 77729693),
    (15, 68, 129984913), (15, 70, 142380341), (15, 72, 95582068), (15, 74, 72552689), (15, 75, 61126795),
    (15, 77, 153132187), (15, 78, 87404807), (15, 81, 135802160), (15, 83, 74226196), (15, 85, 103606876),
    (15, 86, 82882061), (15, 92, 24706858), (15, 96, 113712694), (16, 17, 166873124), (16, 18, 240829394),
    (16, 20, 333198766), (16, 36, 160136488), (16, 38, 159430210), (16, 40, 169935431), (16, 86, 100506594),
    (16, 88, 110295551), (16, 92, 50857218), (16, 98, 8673300), (16, 99, 55847792), (16, 101, 27217278),
    (17, 22, 152683351), (17, 24, 26221872), (17, 26, 167194293), (17, 28, 169814428), (17, 30, 152016436),
    (17, 32, 129285747), (17, 34, 116606294), (17, 42, 99800226), (17, 44, 100167684), (17, 46, 34744206),
    (17, 48, 18411824), (17, 50, 93522586), (17, 52, 103454168), (17, 54, 86269671), (17, 56, 95635604),
    (17, 58, 111111734), (17, 61, 122077365), (17, 62, 95497879), (17, 65, 159035164), (17, 66, 76729032),
    (17, 68, 149989393), (17, 71, 109606926), (17, 72, 174839601), (17, 74, 130192407), (17, 76, 93505308),
    (17, 78, 175137302), (17, 81, 54102072), (17, 82, 80910723), (17, 83, 39609948), (17, 85, 5169251),
    (17, 90, 75321187), (17, 93, 57030938), (17, 95, 32812556), (17, 97, 87076976), (17, 101, 86065933),
    (17, 103, 108011085), (18, 18, 255739423), (18, 21, 418961559), (18, 22, 270761463), (18, 24, 483906695),
    (18, 46, 154863650), (18, 48, 159487054), (18, 95, 55690528), (18, 99, 78829176), (18, 102, 79453825),
    (18, 103, 63457964), (19, 26, 121090697), (19, 28, 196203393), (19, 30, 191842522), (19, 32, 162559825),
    (19, 34, 148171160), (19, 36, 125883183), (19, 38, 134062204), (19, 40, 133339664), (19, 42, 98921082),
    (19, 44, 95573358), (19, 50, 100113031), (19, 52, 128524298), (19, 54, 89668122), (19, 56, 108357263),
    (19, 58, 129392225), (19, 60, 137159648), (19, 62, 112978545), (19, 65, 124385556), (19, 66, 121852850),
    (19, 69, 130163323), (19, 70, 124641307), (19, 72, 126246763), (19, 74, 178405149), (19, 76, 75487799),
    (19, 79, 107800446), (19, 80, 115985178), (19, 82, 90790258), (19, 84, 107534239), (19, 87, 51607627),
    (19, 88, 146090278), (19, 91, 45236006), (19, 92, 133046177), (20, 26, 306293940), (20, 82, 42879069),
    (20, 84, 127544111), (20, 91, 16153635), (20, 93, 12059327), (20, 94, 7517207), (20, 96, 98404004),
    (20, 101, 1244904), (20, 103, 113053569), (21, 21, 135661034), (21, 22, 221763231), (21, 25, 226757338),
    (21, 28, 88403861), (21, 30, 75348334), (21, 32, 159487311), (21, 34, 185155252), (21, 36, 126200156),
    (21, 38, 126927908), (21, 40, 123886121), (21, 42, 115055368), (21, 44, 110148735), (21, 46, 137537857),
    (21, 48, 118777018), (21, 50, 105890717), (21, 53, 124923795), (21, 54, 103798002), (21, 56, 117231563),
    (21, 58, 116956033), (21, 60, 131119516), (21, 62, 162212797), (21, 65, 90413230), (21, 67, 143627080),
    (21, 68, 110690172), (21, 70, 129131972), (21, 72, 122516810), (21, 75, 145306463), (21, 76, 117224298),
    (21, 78, 89298349), (21, 86, 34742246), (21, 88, 87427286), (21, 92, 13848685), (21, 98, 57442910),
    (21, 99, 34098035), (21, 101, 57832820), (22, 24, 59941555), (22, 28, 306730663), (22, 30, 254436680),
    (22, 80, 149927456), (22, 81, 18544501), (22, 92, 79858191), (22, 93, 32089075), (22, 95, 9846258),
    (22, 96, 19438414), (22, 98, 25512391), (22, 100, 35729795), (22, 101, 2474057), (22, 103, 133620226),
    (23, 23, 134520811), (23, 24, 123914903), (23, 26, 45660398), (23, 32, 193365668), (23, 35, 200459514),
    (23, 36, 129525879), (23, 38, 125974491), (23, 40, 143284967), (23, 42, 141670351), (23, 44, 122560531),
    (23, 46, 111863297), (23, 48, 125377735), (23, 50, 126565660), (23, 52, 114519494), (23, 54, 105969178),
    (23, 56, 137007928), (23, 58, 96696471), (23, 61, 124623072), (23, 63, 198337955), (23, 64, 45101450),
    (23, 66, 108935490), (23, 68, 105693565), (23, 70, 131865061), (23, 72, 207914071), (23, 75, 16754146),
    (23, 76, 104377166), (23, 78, 65684230), (23, 83, 41041286), (23, 84, 121666009), (23, 87, 377574),
    (23, 88, 116112561), (23, 98, 68699327), (24, 26, 357028123), (24, 64, 137180583), (24, 82, 6449370),
    (24, 88, 7501435), (24, 89, 24078880), (24, 91, 37014009), (24, 94, 58649487), (24, 99, 21045566),
    (24, 101, 9860649), (24, 103, 33328235), (24, 104, 83501251), (25, 29, 228868815), (25, 30, 149614411),
    (25, 32, 206846451), (25, 34, 131814435), (25, 36, 146138958), (25, 38, 197819512), (25, 40, 8015663),
    (25, 42, 137450257), (25, 44, 163272918), (25, 46, 98229859), (25, 48, 118364446), (25, 50, 158049791),
    (25, 52, 85227237), (25, 54, 123156301), (25, 57, 130523371), (25, 58, 136320615), (25, 60, 125921853),
    (25, 63, 97713741), (25, 66, 121579373), (25, 68, 116721570), (25, 70, 75994520), (25, 73, 147390046),
    (25, 74, 123816113), (25, 76, 63863251), (25, 78, 36210429), (25, 81, 118827767), (25, 84, 80199470),
    (25, 86, 40666438), (25, 94, 39673260), (25, 95, 7036076), (26, 29, 116320470), (26, 40, 219021741),
    (26, 70, 47714339), (26, 76, 59351813), (26, 78, 141517010), (26, 88, 30417705), (26, 89, 38108130),
    (26, 95, 14651817), (26, 97, 12652304), (26, 98, 1200210), (26, 103, 13294806), (26, 104, 39670374),
    (27, 27, 168872040), (27, 31, 19296818), (27, 33, 182344604), (27, 34, 149152308), (27, 36, 8378871),
    (27, 39, 146875145), (27, 42, 7940477), (27, 45, 153514206), (27, 46, 113109108), (27, 48, 117283640),
    (27, 51, 142624693), (27, 52, 109081898), (27, 54, 136231220), (27, 56, 109983160), (27, 58, 98949954),
    (27, 60, 184657394), (27, 64, 132611220), (27, 66, 80166739), (27, 68, 99340162), (27, 70, 141217380),
    (27, 72, 38509605), (27, 75, 7996900), (27, 80, 13708469), (27, 82, 40295752), (27, 84, 50531960),
    (27, 91, 48873242), (27, 94, 28090248), (28, 30, 303089247), (28, 36, 296767376), (28, 42, 261373490),
    (28, 62, 138287450), (28, 72, 91906439), (28, 74, 149140288), (28, 80, 48230855), (28, 84, 13974253),
    (28, 86, 80544712), (28, 90, 28052831), (28, 92, 7700745), (28, 94, 17188546), (28, 97, 4858083),
    (28, 103, 21516745), (29, 31, 7541380), (29, 32, 130939405), (29, 34, 81214747), (29, 38, 61223922),
    (29, 40, 27844457), (29, 44, 100825836), (29, 46, 41391605), (29, 48, 162947634), (29, 50, 77499556),
    (29, 52, 109242830), (29, 54, 116454766), (29, 56, 111334917), (29, 58, 93371608), (29, 61, 120207717),
    (29, 62, 11669668), (29, 64, 68555704), (29, 66, 113354609), (29, 71, 91357245), (29, 76, 18271741),
    (29, 79, 56755238), (29, 80, 33799307), (29, 91, 537344), (29, 97, 2839038), (29, 103, 10483668),
    (30, 38, 129253404), (30, 40, 181607779), (30, 46, 149597200), (30, 61, 26364987), (30, 68, 169476977),
    (30, 73, 55850697), (30, 76, 139006888), (30, 82, 80103097), (30, 84, 12776416), (30, 85, 6928621),
    (30, 88, 55692576), (30, 89, 5819018), (30, 91, 24317818), (30, 94, 20726868), (30, 95, 1056244),
    (30, 103, 20923333), (31, 31, 84030668), (31, 33, 81381198), (31, 34, 153558246), (31, 37, 146682903),
    (31, 43, 160561833), (31, 44, 66031717), (31, 49, 133337468), (31, 50, 107688706), (31, 52, 90197151),
    (31, 54, 110237520), (31, 56, 122750295), (31, 58, 149452505), (31, 63, 110139813), (31, 64, 23752605),
    (31, 66, 34045642), (31, 70, 74016281), (31, 72, 1940777), (31, 80, 3314832), (31, 86, 3584187),
    (31, 103, 44186507), (31, 104, 43608745), (32, 32, 57314056), (32, 60, 103375423), (32, 64, 82942496),
    (32, 69, 19272181), (32, 70, 63486246), (32, 72, 118044140), (32, 74, 53983305), (32, 78, 50405160),
    (32, 79, 10530043), (32, 80, 44881605), (32, 84, 44300741), (32, 86, 33058671), (32, 89, 14117914),
    (32, 91, 19306020), (32, 94, 5452083), (32, 100, 5847508), (32, 104, 8583980), (33, 35, 193720677),
    (33, 37, 82163354), (33, 38, 53932628), (33, 40, 159887702), (33, 42, 40175826), (33, 44, 84608924),
    (33, 46, 158131359), (33, 51, 101512289), (33, 52, 90208353), (33, 54, 54993996), (33, 56, 5997862),
    (33, 59, 118538714), (33, 60, 5262694), (33, 62, 11564705), (33, 66, 83996754), (33, 74, 34576164),
    (33, 103, 23050363), (34, 39, 141267242), (34, 42, 18122391), (34, 43, 101623724), (34, 44, 10225493),
    (34, 48, 160076011), (34, 52, 16348741), (34, 54, 93320486), (34, 56, 175374311), (34, 61, 83139798),
    (34, 62, 54350141), (34, 64, 29323752), (34, 68, 77932603), (34, 70, 10785211), (34, 73, 56442639),
    (34, 75, 10699258), (34, 76, 86321102), (34, 78, 2628531), (34, 82, 46291801), (34, 86, 6794051),
    (34, 87, 9922971), (34, 88, 17204849), (34, 90, 5740142), (34, 92, 12869406), (34, 103, 2520935),
    (34, 104, 49468827), (35, 35, 26030148), (35, 36, 44104419), (35, 42, 27815668), (35, 47, 7366145),
    (35, 48, 20492179), (35, 50, 14725810), (35, 67, 48967881), (35, 70, 112685085), (35, 81, 33444537),
    (35, 84, 4341926), (36, 36, 84997332), (36, 40, 147586646), (36, 44, 109153402), (36, 46, 103491194),
    (36, 50, 120199930), (36, 52, 92218897), (36, 53, 31113510), (36, 54, 4570678), (36, 58, 98198323),
    (36, 62, 41672797), (36, 64, 72390433), (36, 72, 40180417), (36, 74, 60916673), (36, 78, 85363194),
    (36, 84, 37772115), (36, 87, 5295536), (36, 89, 6566005), (36, 104, 43827080), (37, 39, 36591221),
    (37, 48, 2889073), (37, 57, 71719368), (37, 60, 20921043), (37, 66, 37443106), (37, 68, 53422104),
    (37, 73, 63193761), (37, 104, 11832149), (38, 38, 74608578), (38, 42, 160856970), (38, 45, 83294351),
    (38, 48, 106462361), (38, 54, 127160054), (38, 59, 11123347), (38, 60, 44733038), (38, 63, 24664001),
    (38, 65, 3302319), (38, 70, 130746098), (38, 72, 438604), (38, 73, 4556870), (38, 76, 45516932),
    (38, 81, 31778337), (38, 82, 16251107), (38, 84, 1232101), (38, 90, 5141098), (39, 46, 22432454),
    (39, 50, 28258817), (39, 53, 16913850), (39, 56, 32738511), (39, 64, 16826361), (39, 66, 25139592),
    (39, 74, 73769199), (39, 76, 6966717), (39, 78, 10526705), (39, 85, 12954849), (39, 87, 9430185),
    (39, 90, 2468560), (39, 104, 24128346), (40, 40, 71490429), (40, 46, 60695663), (40, 48, 15246522),
    (40, 50, 92628239), (40, 52, 22898839), (40, 53, 54134705), (40, 57, 1269348), (40, 58, 18283137),
    (40, 60, 3667305), (40, 64, 173343), (40, 66, 38878928), (40, 69, 32992960), (40, 72, 72668697),
    (40, 74, 6000997), (40, 75, 5211019), (40, 78, 69102538), (40, 81, 4160709), (40, 87, 5014982),
    (41, 43, 75845168), (41, 44, 40968357), (41, 56, 28729188), (41, 63, 7995593), (41, 68, 23833841),
    (41, 72, 43678159), (41, 83, 25721838), (41, 85, 10891239), (41, 87, 2773606), (41, 88, 1735928),
    (41, 90, 2943454), (41, 103, 3429135), (42, 43, 8974389), (42, 44, 50721338), (42, 46, 56703120),
    (42, 48, 67524363), (42, 54, 21059391), (42, 64, 6710997), (42, 66, 25348684), (42, 67, 5168538),
    (42, 70, 62998183), (42, 71, 27611222), (42, 74, 68489321), (42, 76, 42146432), (42, 80, 37404598),
    (42, 90, 7195034), (42, 91, 436437), (43, 50, 51026728), (43, 53, 41254848), (43, 61, 3060657),
    (43, 70, 52807), (43, 81, 14264127), (43, 83, 3291452), (43, 84, 19229498), (44, 47, 24112153),
    (44, 52, 5485543), (44, 65, 6279192), (44, 68, 63960519), (44, 72, 76473402), (44, 74, 37630435),
    (44, 76, 24459591), (44, 77, 4197350), (44, 78, 25818587), (44, 83, 8060747), (44, 86, 33421666),
    (44, 88, 1715358), (44, 89, 10829844), (44, 91, 6259770), (44, 101, 48094913), (45, 45, 38021677),
    (45, 48, 36795044), (45, 51, 42307789), (45, 53, 3662099), (45, 54, 1887414), (45, 59, 1030468),
    (45, 67, 1169068), (45, 73, 6972719), (45, 78, 19862658), (45, 81, 5189279), (45, 83, 8378837),
    (45, 90, 6336887), (46, 46, 19521829), (46, 49, 7594234), (46, 53, 6130486), (46, 54, 705675),
    (46, 59, 311602), (46, 60, 1040501), (46, 66, 24763813), (46, 70, 87233471), (46, 71, 1823444),
    (46, 73, 49886407), (46, 80, 45967326), (46, 82, 4096681), (46, 87, 19212323), (47, 49, 42492007),
    (47, 65, 10049773), (47, 75, 52829291), (47, 76, 3936850), (47, 83, 18458993), (47, 84, 20018350),
    (47, 89, 14386971), (47, 91, 15182574), (47, 92, 7556963), (47, 99, 32578525), (48, 51, 4433362),
    (48, 52, 1761883), (48, 58, 2763889), (48, 59, 560255), (48, 64, 3767897), (48, 66, 13513482),
    (48, 69, 41367791), (48, 71, 25152716), (48, 76, 43282425), (48, 83, 9711784), (48, 85, 11193361),
    (48, 92, 2276865), (48, 93, 9006008), (49, 63, 4685518), (49, 66, 13017106), (49, 72, 89539297),
    (49, 79, 17608757), (49, 80, 33198884), (49, 87, 23191602), (49, 89, 9719731), (49, 90, 3919512),
    (49, 94, 5599579), (50, 50, 2041306), (50, 62, 4486131), (50, 66, 34950854), (50, 70, 12951202),
    (50, 74, 15298734), (50, 78, 5277255), (50, 84, 32415637), (50, 87, 9884585), (50, 89, 10007073),
    (50, 91, 16981376), (50, 94, 13117210), (51, 55, 747614), (51, 56, 1641714), (51, 61, 2451581),
    (51, 69, 37761952), (51, 71, 25576528), (51, 73, 44202560), (51, 75, 21720431), (51, 76, 44640340),
    (51, 81, 7370287), (51, 86, 713154), (51, 95, 4840090), (52, 57, 472009), (52, 60, 136299),
    (52, 63, 1600430), (52, 64, 17209415), (52, 70, 32545658), (52, 80, 31406002), (52, 83, 8926791),
    (52, 85, 13718372), (52, 87, 5161336), (52, 89, 15161066), (52, 92, 19455701), (53, 54, 2532386),
    (53, 59, 1735049), (53, 64, 5071359), (53, 67, 23577909), (53, 69, 16907355), (53, 73, 50644738),
    (53, 74, 23065914), (53, 79, 9732469), (53, 91, 5806517), (53, 94, 23761810), (54, 55, 439837),
    (54, 61, 2582890), (54, 62, 10881948), (54, 66, 27167343), (54, 70, 81457483), (54, 71, 7124602),
    (54, 73, 46102287), (54, 75, 8874361), (54, 76, 49086258), (54, 78, 12832485), (54, 81, 20595500),
    (54, 83, 17398077), (54, 86, 24186089), (54, 90, 21562895), (54, 92, 182721), (55, 65, 15467246),
    (55, 78, 8833890), (56, 60, 6897879), (56, 71, 45778533), (56, 79, 11209141), (56, 85, 4720171),
    (56, 86, 8309318), (56, 90, 5946198), (56, 91, 8548978), (57, 57, 199461), (57, 60, 3509292),
    (57, 63, 23439992), (57, 64, 8824028), (57, 66, 8813023), (57, 68, 48260770), (57, 73, 46591176),
    (57, 74, 34586161), (57, 76, 29488015), (57, 81, 20398399), (57, 83, 13052571), (57, 87, 14535174),
    (58, 58, 4982494), (58, 62, 223411), (58, 64, 12627548), (58, 66, 29410268), (58, 69, 13868626),
    (58, 70, 52855849), (58, 73, 58345754), (58, 75, 19633346), (58, 78, 30117154), (58, 80, 3973817),
    (58, 82, 19560948), (58, 85, 13159129), (58, 88, 4431298), (58, 89, 5320854), (59, 61, 24528420),
    (59, 81, 401997), (60, 62, 14844159), (60, 65, 30028808), (60, 70, 88134703), (60, 76, 21691108),
    (60, 83, 14244176), (60, 86, 11356421), (60, 87, 4099985), (61, 66, 21859929), (61, 72, 35369798),
    (61, 74, 22157201), (61, 78, 14781602), (61, 80, 15026417), (62, 62, 25537483), (62, 66, 26101460),
    (62, 68, 32236553), (62, 69, 11420839), (62, 72, 63277192), (62, 74, 40376202), (62, 77, 10919352),
    (62, 79, 1988588), (62, 81, 8053008), (62, 84, 14091397), (62, 85, 2334061), (63, 65, 19585401),
    (63, 68, 17296445), (64, 65, 11835630), (64, 70, 82817781), (64, 75, 27989779), (64, 79, 5304731),
    (64, 82, 9462168), (64, 83, 467015), (65, 66, 31609951), (65, 72, 37188168), (65, 76, 9186878),
    (66, 68, 49428463), (66, 70, 14453118), (66, 72, 84228570), (66, 75, 35865694), (66, 77, 2468735),
    (66, 78, 2539875), (66, 80, 9670933), (67, 70, 3771755), (68, 68, 27911409), (68, 70, 29183949),
    (68, 71, 32051616), (68, 73, 57975291), (68, 76, 23157120), (68, 77, 4730573), (68, 78, 8376886),
    (69, 70, 24498517), (70, 71, 56563668), (70, 73, 82850145), (70, 74, 32713077), (70, 75, 34416335),
    (71, 76, 25566374), (72, 76, 10558369), (73, 73, 44328796), (73, 74, 14768994), (74, 74, 12541893),
)
# fmt: on


# The price list is used only for the upper bound on this fixed-clock family.
# Its entries have no role in the positive construction.
def lower_row(ref, X, Y, N):
    n, Q, P = ref.n, ref.Q, N * N
    B = ref.coeff(X + Y, X - Y)[0]
    row = [0] * (n * n + 1)
    for swap in (False, True):
        x, y = (Y, X) if swap else (X, Y)
        for rev in (0, 1):
            sign = 1 - 2 * rev
            ry = Q - y if rev else y

            def cut(k):
                p, q = P + sign * k, P - sign * k
                den = V * p * p + B * q * q
                t = -2 * P * (V * (x + y) * p + B * (x - y) * q)
                u = (1 if t >= 0 else -1) * (abs(t) // den)
                return u, 1 + up(abs(q * q * u + 2 * P * q * (x - y)), den)

            for k in range(1, N):
                lo_num, h = k * k, (k + 1) ** 2
                u, du = cut(lo_num)
                v, dv = cut(h)
                if max(du, dv) >= Q:
                    continue
                ps, qs = [P + sign * j for j in (lo_num, h)], [P - sign * j for j in (lo_num, h)]
                amin = V * min(ps) ** 2 + B * min(qs) ** 2
                da = max(abs(V * sum(ps) - b * sum(qs)) for b in (B, B + 1))
                e = lo_num * du + h * dv
                main = 2 * P * ((x + y) * V + abs(x - y) * (B + 1)) + (V + B + 1) * (
                    max(abs(lo_num * u), abs(h * v)) + e
                )
                err = max(du, dv) + up(
                    main * (h - lo_num) + da * (abs(h * v - lo_num * u) + e), amin * (h - lo_num)
                )
                if err >= Q:
                    continue

                def ends(i, j, r, w):
                    start = max(i * W, x + up((j * W - ry) * P, r))
                    end = min((i + 1) * W, x + ((j + 1) * W - ry) * P // r)
                    return min(end, x, x + w - err) - start, end - max(start, x, x + w + err)

                lengths = []
                for i in range(n):
                    a = 2 * P * ry + (i * W - x) * (lo_num + h)
                    b = a + W * (lo_num + h)
                    for j in range(max(0, a // (2 * P * W)), min(n, up(b, 2 * P * W))):
                        w = sum(
                            max(0, (c + d) // 2 - up(max(0, c - d) * (h - lo_num), 6 * lo_num))
                            for c, d in zip(ends(i, j, lo_num, u), ends(i, j, h, v))
                        )
                        J = n - 1 - j if rev else j
                        lengths.append((J * n + i if swap else i * n + J, w))
                test = sum(ref.f[t // n][t % n] * w for t, w in lengths) // Q
                row[-1] += (h - lo_num) * test**2
                for j, w in lengths:
                    row[j] += (h - lo_num) * test * w
    return row


def ceiling(n, evaluate_rows):
    """Fixed order, uniform grid, risk constraints at all spatial pivots."""
    N = 2048
    Q = n * W
    zeta_hi = sum(Fraction(1, i * i) for i in range(1, 2049)) + Fraction(1, 2048)
    require(2 * 303963 * zeta_hi < 10**6, "lower primitive coefficient")
    coordinates = [(x * W // 2, y * W // 2) for x, y, _ in PIVOT_PRICES]
    require(all(0 <= x <= Q and 0 <= y <= Q for x, y in coordinates), "dual coordinates")
    total = 0
    scale = 10**6
    price = [0] * (n * n)
    for how, v, w in LINE_PRICES:
        require(w >= 0 and how in ("a", "d"), "negative line price or bad line")
        total += w
        for i in range(n):
            j = v if how == "a" else v - i
            if 0 <= j < n:
                price[n * i + j] += (w * scale) // (2 * n)
    for (_, _, w), data in zip(PIVOT_PRICES, evaluate_rows(coordinates, N), strict=True):
        require(
            w > 0 and len(data) == n * n + 1 and min(data) >= 0 and data[-1] > 0,
            "invalid dual data",
        )
        total += w
        den = 1 + isqrt(data[-1] * N * N * Q * Q * 10**6 // 303963)
        for j, c in enumerate(data[:-1]):
            price[j] += (w * scale * c) // den
    for i in range(n):
        for j in range(i, n):
            require(
                (price[n * i + j] + price[n * j + i]) * n * n >= 2 * PRICE_DEN * scale,
                ("uncovered dual coordinate", i, j),
            )
    bound = Fraction(total, PRICE_DEN)
    require(EXPECTED < bound < Fraction(1565, 1000), "family upper target")
    require(bound == Fraction(78246850867, 50000000000), "unexpected price sum")
    print("Fixed order and grid, all pivots tested, mass at most", bound, flush=True)
    return bound


def threshold(N):
    return int(LIMIT * R**2 * N**2 / COEFF)


def parameters(f, d, N, xy):
    Q = len(f) * W
    require(
        1 <= d <= W and W % d == 0 and 8 <= N <= 2048 and N * N >= len(f),
        "unsupported box or slope mesh",
    )
    require(
        all(0 <= x <= Q - d and 0 <= y <= Q - d and x % d == 0 and y % d == 0 for x, y in xy),
        "boxes must stay inside single cells",
    )


@contextmanager
def evaluator(f, beta):
    ref = Reference(f, beta)
    cc = shutil.which("cc")
    if os.getenv("R2_PURE") or not cc:
        print("Using exact Python loop (very slow)", flush=True)

        def pure(xy, d, N):
            parameters(f, d, N, xy)
            return [ref.box(x, y, d, N) for x, y in xy]

        ceiling(len(f), lambda coords, N: (lower_row(ref, x, y, N) for x, y in coords))
        yield pure
        return
    here = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(dir=here) as tmp:
        path = Path(tmp) / "interval.so"
        flags = ["-O3"]
        if os.getenv("R2_TRAP"):
            flags = ["-O2", "-fsanitize=undefined", "-fsanitize-trap=undefined"]
        subprocess.run(
            [cc, "-std=c99", *flags, "-shared", "-fPIC", "-x", "c", "-", "-o", str(path)],
            input=ACCEL,
            text=True,
            check=True,
            env=dict(os.environ, TMPDIR=tmp),
        )
        library = ctypes.CDLL(str(path))
        Int = ctypes.c_int64
        A = ctypes.POINTER(Int)
        batch = library.batch
        batch.argtypes = [Int, Int, A, A, Int, Int, Int, A, A]
        batch.restype = None
        n = len(f)
        table = (Int * (n * n))(*(v for row in f for v in row))
        coeff = (Int * len(beta))(*beta)
        threads = max(1, min(32, int(os.getenv("R2_THREADS", "8"))))
        with ThreadPoolExecutor(threads) as pool:

            def fast(xy, d, N):
                parameters(f, d, N, xy)

                def part(i):
                    chunk = xy[i : i + 64]
                    require(1 <= len(chunk) <= 64, "batch length")
                    coords = (Int * (2 * len(chunk)))(*(v for point in chunk for v in point))
                    out = (Int * len(chunk))()
                    batch(n, len(beta) // 2, table, coeff, N, d, len(chunk), coords, out)
                    return list(out)

                result = [v for chunk in pool.map(part, range(0, len(xy), 64)) for v in chunk]
                require(
                    len(result) == len(xy)
                    and all(0 <= v <= 4 * N * N * ref.peak**2 for v in result),
                    "invalid integer loop output",
                )
                return result

            for depth, N in [(0, 13), (2, 19), (5, 47), (8, 73), (15, 31), (16, 8)]:
                d = W >> depth
                q = n * W - d
                points = [
                    (0, 0),
                    (q, 0),
                    (q, q),
                    (n // 2 * W, n // 2 * W - d),
                    ((q // d * 73 // 127) * d, (q // d * 173 // 191) * d),
                ]
                require(
                    fast(points, d, N) == [ref.box(x, y, d, N) for x, y in points],
                    "C/Python disagreement",
                )
            print("Independent Python event sweep agrees on 30 boxes", flush=True)
            rows = library.rows
            rows.argtypes = [Int, Int, A, A, Int, Int, A, A]
            rows.restype = None

            def dual_rows(coords, N):
                require(
                    8 <= N <= 2048 and all(0 <= x <= n * W and 0 <= y <= n * W for x, y in coords),
                    "dual input",
                )

                def chunk(i):
                    pts = coords[i : i + 8]
                    cxy = (Int * (2 * len(pts)))(*(v for point in pts for v in point))
                    stride = n * n + 1
                    dest = (Int * (stride * len(pts)))()
                    rows(n, len(beta) // 2, table, coeff, N, len(pts), cxy, dest)
                    return [dest[j * stride : (j + 1) * stride] for j in range(len(pts))]

                for values in pool.map(chunk, range(0, len(coords), 8)):
                    yield from values

            coords = [(0, 0), (n * W, n * W), (7 * W, 12 * W), (W // 2, n * W - W // 2)]
            require(
                list(dual_rows(coords, 43)) == [lower_row(ref, x, y, 43) for x, y in coords],
                "C/Python lower rows disagree",
            )
            ceiling(n, dual_rows)
            yield fast


def certify(f, evaluate):
    n = len(f)
    xy = [(x * W, y * W) for x in range(n) for y in range(x, n)]
    bins = (24, 48, 80, 144, 288, 384, 512, 704, 960, 1280, 1792, 2048)
    area = leaves = 0
    peak = Fraction(0)
    for depth in range(17):
        d = W >> depth
        N = bins[min(depth, len(bins) - 1)]
        values = evaluate(xy, d, N)
        cutoff = threshold(N)
        children = []
        accepted = top = 0
        for (x, y), value in zip(xy, values, strict=True):
            if value <= cutoff:
                accepted += 1
                top = max(top, value)
                area += d * d * (1 if x == y else 2)
            else:
                require(d >= 2, ("unresolved", x, y, d, N, value, cutoff))
                for i in (x, x + d // 2):
                    for j in (y, y + d // 2):
                        if i <= j:
                            children.append((i, j))
        leaves += accepted
        peak = max(peak, COEFF * top / (R * N) ** 2)
        print("depth", depth, "slopes", N, "checked", len(xy), "accepted", accepted, flush=True)
        xy = children
        if not xy:
            break
    require(not xy and area == (n * W) ** 2 and peak <= LIMIT, "incomplete spatial proof")
    return leaves, peak


def reject(call, why):
    try:
        call()
    except ValueError as exc:
        require(str(exc) == why, ("unexpected rejection", str(exc), why))
    else:
        raise ValueError(("negative control passed", why))


def risk_test(value, N):
    require(value <= threshold(N), "risk")


def origin_lower(f, N=4096):
    # For 0<s<1 the entire positive ray at the origin precedes it.
    # Retain only the part of each cell present for the whole slope bin.
    n = len(f)
    score = 0
    for k in range(1, N):
        total = 0
        for i in range(n):
            for j in range(i * k // N, min(n, up((i + 1) * (k + 1), N))):
                lo = max(i * W, up(j * W * N, k))
                hi = min((i + 1) * W, (j + 1) * W * N // (k + 1))
                total += max(0, hi - lo) * f[i][j]
        score += total * total
    zeta_upper = sum(Fraction(1, i * i) for i in range(1, 129)) + Fraction(1, 128)
    return Fraction(score, N * (R * W * n) ** 2) / zeta_upper


def controls(f, beta):
    bad = [row[:] for row in f]
    bad[0][0] = -1
    reject(lambda: validate(bad, beta, EXPECTED), "density outside [0,8)")
    bad[0][0] = f[0][0] + 1
    reject(lambda: validate(bad, beta, EXPECTED), "mass mismatch")
    broken = list(beta)
    broken[0], broken[1] = V // 8, 2 * V
    reject(lambda: validate(f, broken, EXPECTED), "not nested")
    reject(lambda: lines([[2 * R] * len(f) for _ in f]), "line load")
    # At (0,0) every positive-chart ray is earlier except its origin.
    # A constant 3/2 passes all line bounds but fails risk at the origin.
    uniform = [[3 * R // 2] * len(f) for _ in f]
    validate(uniform, beta, Fraction(3, 2))
    lines(uniform)
    require(origin_lower(uniform, 256) > 1, "uniform lower check")
    ref = Reference(uniform, beta)
    reject(lambda: risk_test(ref.box(0, 0, 1, 37), 37), "risk")
    inflated = [[v * 101 // 100 for v in row] for row in f]
    require(origin_lower(inflated, 8192) > 1, "inflated lower check")
    ref = Reference(inflated, beta)
    reject(lambda: risk_test(ref.box(0, 0, 1, 97), 97), "risk")
    reject(lambda: parameters(f, W, 13, [(1, 0)]), "boxes must stay inside single cells")
    print(
        "Negative controls rejected density, mass, nesting, line saturation,",
        "uniform risk, inflated risk and a misaligned box",
    )


def alternative_sieve():
    # Additional route through the finite sieve in agolkjaoi, Theorem 1.1.
    scale = 10**22
    d = 3 * scale // 4
    count = 0
    for p in range(3, 56892, 2):
        if all(p % q for q in range(3, isqrt(p) + 1, 2)):
            d = up(d * (p * p - 1), p * p)
            count += 1
        if p == 1049:
            require(count == 175 and 125 * d <= 76 * scale, "R1 odd prime sieve")
    require(count == 5766 and d <= 2 * COEFF * scale, "R2 odd prime sieve")


def audit_samples(f, beta, samples=80):
    """Test interior rays against the enclosure, solving the clock over Q."""
    from random import Random

    rand = Random(176)
    F = Fraction
    ref = Reference(f, beta)
    n, m, Q = ref.n, ref.m, ref.Q

    def shape(x, y):
        S, D = (x + y) / Q, (x - y) / Q
        for j in range(2 * m):
            slope = F((beta[j + 1] - beta[j]) * m * m, V * (2 * j + 1))
            delta = F(beta[j], V) - slope * F(j * j, m * m)
            r = (S * S + delta * D * D) / (1 - slope * D * D)
            if F(j * j, m * m) <= r <= F((j + 1) ** 2, m * m):
                return slope * r + delta
        raise ValueError("clock has no solution")

    def exact(x, y, s, rev):
        B = shape(x, y)
        t = -s if rev else s
        p, q = 1 + t, 1 - t
        u = -2 * ((x + y) * p + B * (x - y) * q) / (p * p + B * q * q)
        cuts = {x, x + u} | {F(i * W) for i in range(n + 1)}
        cuts.update(x + (i * W - y) / t for i in range(n + 1))
        cuts = sorted(cuts)
        total = F(0)
        for a, b in zip(cuts, cuts[1:]):
            X = (a + b) / 2
            Y = y + t * (X - x)
            if (
                0 < X < Q
                and 0 < Y < Q
                and (X + Y) ** 2 + B * (X - Y) ** 2 > (x + y) ** 2 + B * (x - y) ** 2
            ):
                total += f[X // W][Y // W] * (b - a)
        return total / Q

    for j in range(samples):
        d = W >> rand.randrange(17)
        N = rand.choice((13, 48, 144, 240, 352, 640, 2048))
        k = rand.choice((1, N - 1, rand.randrange(1, N)))
        lo_num, h = k * k, (k + 1) ** 2
        a, b = (d * rand.randrange(Q // d) for _ in range(2))
        if j % 7 == 0:
            b = a
        if j % 11 == 0:
            a = 0
        if j % 13 == 0:
            b = Q - d
        rev = j % 2
        x, y = F(rand.randrange(18), 17), F(rand.randrange(18), 17)
        v = F(rand.choice((1, 2, 37, 90, 96)), 97)
        s = (lo_num + v * (h - lo_num)) / (N * N)
        theta = v * h / (lo_num + v * (h - lo_num))
        data = ref.data(a, b, d)
        L, H = [ref.end(data, rev, i, N * N) for i in (lo_num, h)]
        err = ref.bend(data, rev, d, lo_num, h, N * N, L, H)
        weights = [(1 - x) * (1 - y), x * (1 - y), (1 - x) * y, x * y]
        upper = sum(
            weights[i]
            * ((1 - theta) * (L[1][i] + F(err[i], Q)) + theta * (H[1][i] + F(err[4 + i], Q)))
            for i in range(4)
        )
        value = exact(a + d * x, b + d * y, s, rev)
        require(value <= upper, ("interior ray", j, value, upper))


def stress(f, beta):
    from random import Random

    if not os.getenv("R2_STRESS"):
        audit_samples(f, beta)
        print("Exact interior ray checks passed on 80 samples", flush=True)
        return
    audit_samples(f, beta, 2800)
    rng = Random(72)
    for n in (3, 10, 24, 64):
        for m in (1, 7, 16):
            table = [
                [rng.choice((0, 8 * R - 1, rng.randrange(8 * R))) for _ in range(n)]
                for _ in range(n)
            ]
            for i in range(n):
                for j in range(i):
                    table[i][j] = table[j][i]
            shape = [8 * V - 1]
            for j in range(2 * m):
                high = min(8 * V - 1, shape[-1] + (3 * V * (2 * j + 1)) // (4 * m * m))
                shape.append(rng.choice((V // 16, high, rng.randint(V // 16, high))))
            shape[-1] = min(V, shape[-1])
            validate(table, shape, Fraction(sum(map(sum, table)), R * n * n))
            audit_samples(table, shape, 200)
    print("Exact interior ray checks passed on 5200 samples", flush=True)


def residue_checks():
    # Verify the direction multiplicities and coset averaging used in section 9.
    for q, number, cycles in [(2, 3, 3), (3, 8, 4), (4, 12, 6), (6, 24, 12)]:
        types = [(a, b) for a in range(q) for b in range(q)]
        units = [(a, b) for a, b in types if gcd(a, b, q) == 1]
        subgroups = set()
        require(len(units) == number, "primitive classes")
        for a, b in units:
            cycle = {((j * a) % q, (j * b) % q) for j in range(q)}
            require(len(cycle) == q, "wrong orbit length")
            subgroups.add(tuple(sorted(cycle)))
            multiplicities = [0] * (q * q)
            for x, y in types:
                for i, j in cycle:
                    multiplicities[((x + i) % q) * q + (y + j) % q] += 1
            require(multiplicities == [q] * (q * q), "coset averaging")
        require(len(subgroups) == cycles, "subgroup count")


def arithmetic_limits():
    """Evaluate the uniform C intermediate bounds derived in section 12."""
    n, m, N = 64, 16, 2048
    Q, P, U, M = n * W, N * N, 8 * V, 8 * R - 1
    require((W, V, R) == (65536, 262144, 65536), "accelerator scales")
    # Include the maximum denominator when the C loop rounds up via x+y-1.
    quad = (4 * m + 8 * m * m) * V * Q**2
    shape_num = V * U * (4 * m + 4 * m * m) * Q**2
    spatial_num = U * m * m * ((V + U) * W**2 + 2 * U * Q * W)
    high = 36 * V * P**2
    step_num = 40 * V * P**2 * Q
    v = 84 * P**2 * Q
    endpoint_num = 4 * high + U * (2 * v) + 4 * U * v
    span = 2 * N - 1
    angular_num = 218 * V * P * Q * span + 36 * V * P * 42 * P * Q
    require(
        max(
            shape_num + quad,
            spatial_num + 2 * quad,
            step_num + high,
            endpoint_num + 4 * high,
            angular_num + high * span,
        )
        < 2**127,
        "signed 128-bit bounds",
    )
    # Include bounds for signed differences before clipping, not just final outputs.
    hinges = ((n + 1) ** 2 + 2 * (n + 1) + 2) * 44 * Q * (2 * M)
    narrow = (
        (2 * m * Q) ** 2,
        50 * U * m * m + 2,
        2**16 * Q,
        2**18 * Q,
        22 * P * Q,
        42 * P * Q,
        36 * V * P,
        P * Q * M,
        2**60,
        hinges,
        (2 * M) ** 2 * span,
        4 * P * M * M,
        2 * (P + 24) * Q * span,
        4 * P * M * W,
    )
    require(max(narrow) < 2**63, "signed 64-bit bounds")


def main():
    arithmetic_limits()
    residue_checks()
    alternative_sieve()
    f = field(UPPER)
    validate(f, BETA, EXPECTED)
    require(EXPECTED > RECORD and EXPECTED > Fraction(39077, 25000), "target")
    # Integral tail from 2049 to infinity is a strict lower bound.
    zeta_lower = sum(Fraction(1, i * i) for i in range(1, 2049)) + Fraction(1, 2049)
    require(2 * zeta_lower * COEFF > 1, "primitive coefficient")
    # Extra deposits due to making a fixed finite schedule (proof, section 10).
    dt = Fraction(1, 10**24)
    require(Fraction(160, len(f) * 10**27) + Fraction(1, 10**25) <= dt, "clock discretization")
    shell = Fraction(1, 10**9)
    require(
        4 * 8 * 2049 * dt < shell**2
        and LIMIT + 4 * COEFF * 16 * 8 * shell < Fraction(99999, 100000),
        "finite-phase margin",
    )
    best, tail = lines(f)
    require(
        (best, tail) == (Fraction(6815577, 3407872), Fraction(401731, 327680)),
        "unexpected line transcript",
    )
    print(
        "Exact mass", EXPECTED, "line peak through height 4", best, "tail from 5", tail, flush=True
    )
    # Optional independent comparison with the parameters in Theorem 1.1.
    high = max(best, tail)
    K, kH = (2 + high) / 2, (2 - high) / 2
    require(
        high == K - kH
        and 0 < K < 2
        and kH > 0
        and Fraction(8, 20) <= Fraction(9, 20) - Fraction(1, 20) < Fraction(1, 2),
        "alternative loads",
    )
    r, d, gamma = (Fraction(v, 400000) for v in (399996, 399998, 399999))
    require(
        r == Fraction(99999, 100000)
        and 0 < r < d < gamma < 1
        and 0 < Fraction(1, 10**7) < d
        and 1 - d - 3 * Fraction(1, 10**7) > 0,
        "alternative exponents",
    )
    controls(f, BETA)
    stress(f, BETA)
    with evaluator(f, BETA) as evaluate:
        leaves, peak = certify(f, evaluate)
    require(peak <= LIMIT, "risk")
    # Replay fingerprints supplement the inequality and area checks.
    require(
        (leaves, peak) == (354783, Fraction(89058659397035657453, 89060441849856000000)),
        "unexpected cover transcript",
    )
    print("Cover area 1, leaves", leaves, "upper bound", peak, "<=", LIMIT)
    print("PASS", EXPECTED)


if __name__ == "__main__":
    main()
