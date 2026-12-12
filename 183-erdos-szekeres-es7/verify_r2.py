#!/usr/bin/env python3
"""Track 183. Reconstruct the source, then check a trimmed reverse unit propagation (RUP) proof.
Python 3.10+ standard library and C++17. No SAT solver and no network.
"""
import argparse
import hashlib
from itertools import combinations
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import zlib

sys.dont_write_bytecode = True
from r2_sources import generate, require
from r2_four import four_cups, last_gap
from r2_trailing import three_trailing
from r2_balance import balance
from r2_armpair import arms
from r2_cross import ambient
from r2_crossmid import contact_case
from r2_rejected import high_points, contacts

ROOT = Path(__file__).resolve().parent
# Family, case number, variables, generated clauses, retained
# clauses, derived clauses, SHA256 of the certificate as distributed.
PROOFS = (
    ('B', 26, 133211, 1973213, 31125, 158391,
     'df768ec5f2ecec20f07e52885e8f4adf6c72745db319e279f6a6471f93d26752'),
    ('D', 29, 152174, 3507064, 123914, 2342580,
     '1fd1c97027ac262a824fb82dd15d158f8c36c8913110744933f4841adb1c5cd3'),
    ('T', 24, 89233, 2491155, 93153, 1070996,
     'b54fd66119f62838b63fb85ef9db680834b856b3091a753f34c14d0b8a5f84b2'),
    ('H', 12, 17465, 342949, 6251, 3487,
     'bef88c815a7155e1812620c8f3ce0367ffc0fc6363c84d44425fc7fa3035dd17'),
    ('K', 10, 17465, 424833, 11351, 5063,
     '47dc59642c5d75aa0034d0d32b4aebcdff90a7664367649b5a20de048780256f'),
    ('F', 3, 34756, 974322, 197, 1,
     'c11b1fe44741fdaaa7f7da64739ef54c22142ee7ab63c7243a08ebe466ad0955'),
    ('F', 4, 38984, 1157145, 1811, 457,
     '4abc09075ad376cf5e2ba767a6ffbd58ceea23176de14d71ac87c5a119b49912'),
    ('F', 5, 43207, 1355288, 14081, 6962,
     '8b3a22a5dfaddbfe61a83d10111023a3671cf68cef6f822fb8a71044bb1025be'),
    ('F', 6, 47639, 1570143, 43340, 47681,
     '9a22a54adf47c6c882f8dbced59770e3ad22832d79e7c4268510004c4aa740a4'),
    ('F', 7, 52284, 1802349, 87084, 199497,
     '89c2b7f627f4210fe6e4d084e4d764f12f11b11a3f688e30465a0c14dc471d88'),
    ('F', 8, 57146, 2052553, 136938, 496735,
     '926be00269a06368e5a9030cd512f575bc6856345db2a303f7a92b69b1d9d849'),
    ('F', 9, 62229, 2321410, 167656, 668487,
     '8275768260c73baf4c99e1971fef95a17aa589c1f665d5e048febdfcb5eed04c'),
    ('F', 10, 67537, 2609583, 160447, 530306,
     '044c39434b34d793426046a86e571b9ac0082285bf16dbd458e34090a4378f96'),
    ('F', 11, 73074, 2917743, 96030, 169031,
     'c0b075a597d9c27f6ca8649fa1d16416a88a5c5f97c5b89026fde6bfa1b62f72'),
    ('J', 1, 32708, 817657, 187, 1,
     '47e24e0e013b6678323a3547a7c7a751155f7a525e0a0ad48158871f94ecf750'),
    ('J', 2, 36916, 993145, 1082, 189,
     'd60de0361b07b8051be5a82cd67a00bae92073d41f3f817b3f710000e05b5040'),
    ('J', 3, 41119, 1183918, 3645, 1176,
     '004dc14f8a1d02506622d0c1cb216a43a65e723bdf70c29b4ecd543e8a117891'),
    ('J', 4, 45531, 1391371, 13604, 8062,
     '187ede8f33a95fe272b1c304183669caf4efa4b9977e20e6a8f1891c05e3a766'),
    ('J', 5, 50156, 1616146, 42956, 43133,
     '86ae0ad6b651bb61a1d5f6bfc1bdb3a96844a72c70fef2adcc440c59c43e65b3'),
    ('J', 6, 54998, 1858893, 83641, 173757,
     '3769310d145c7362c147c8687246daab727771f597a3b116ec755db26ff82130'),
    ('J', 7, 60061, 2120270, 92217, 181978,
     'c7a615b3fdc00be8e6473103623ed36e9800a682e69d41d2688e76c9187d9d35'),
    ('J', 8, 65349, 2400943, 80137, 106180,
     '7e3e1a784500d21bec38ed6692af984971e8a435831499690b33e20b4e7da886'),
    ('J', 9, 70866, 2701586, 44017, 37322,
     '965fffab3773a0bfd03a6012f23220b25a81694f04ee0a96d937c9b77311ca57'),
    ('Y', 12, 6815, 109024, 942, 190,
     'bd30652320d5386a4e1a50000faa11dab5e68e88ce48fa254a479fd886c23435'),
    ('I', 14, 7733, 131600, 2275, 944,
     '11c7be686e376b67d803213936d9aa1de5c6b629555729a307ceceff75ba201d'),
    ('S', 5, 19399, 606947, 1729, 506,
     'e8549d221788e01e770f869eb8996dfa77110552a7c9923cdac58a0a27343db3'),
    ('S', 6, 21889, 725877, 7665, 4719,
     '2acfc1080cab12978e0cecb2c9aebd371329643cc561ff311c8021b53fba019e'),
    ('S', 7, 24522, 856619, 14898, 17905,
     'c5b3b66962aadb5820f6ed0dfdc25242a06c33c8d9517022d36537f482b5c713'),
    ('S', 8, 27301, 999693, 26794, 54226,
     'e705e58d22954608aec7c95bf738dcc3cd7c25ede773e98ff26de7027153448d'),
    ('S', 9, 30229, 1155626, 34132, 79237,
     '42ae6d177a0240f7aa28a8dc9d327ad20a9cace87c77327188666f2976697893'),
    ('S', 10, 33309, 1324952, 33782, 64153,
     'fc89c338ea88d90164168467daa389fe0fcd8bea82bd9b788791e7d92520aab5'),
    ('S', 11, 36544, 1508212, 23612, 28997,
     '09beae9fdbe09ceb637851be7b4d7c9ad42e8852d078705ad5dfd3b5a111213d'),
    ('M', 3, 25805, 1007720, 1406, 420,
     '82f0bd50871c82ae6568c9c65acd553f356a63bc267fb5dd6345fce0be73cd13'),
    ('M', 4, 29289, 1207751, 9972, 5654,
     'ff6f3f3a7ad3ab8159d887652383c21250a22264bbc7ad9671daf19bc951bc05'),
    ('M', 5, 32728, 1424296, 41595, 66853,
     'abe9c34079dd1d1b8456a71537d395859d300985a830aee9a5573f6e1e23d1d4'),
    ('M', 6, 36335, 1658738, 103072, 441068,
     '26a1551f11e3923e0e9d430a3e89978b1b17b187208d439ac659893a84b6626c'),
    ('L', 3, 34874, 951499, 9555, 6348,
     '0aad8aab93b3aca4e4dfc1ed80b2a3405f35eb4eab9d8b36552c35f496ca2d88'),
    ('L', 4, 38576, 1124227, 65389, 122776,
     '21f0b32b5ed153818b8349c254da43f62d8a68f49c6fab8c794ba24012275b78'),
    ('L', 5, 42229, 1311043, 114794, 357936,
     'f20efc9b5218649fb31c0e99938ee9403e62a4abf724268fb5dd073275529814'),
    ('L', 6, 46046, 1513278, 166321, 752825,
     'ea23b4936e779f17ea9c59c6e92e61bdec0ce4d81ed871d29a090b859ceb480a'),
    ('Q', 14, 11289, 232403, 12324, 13258,
     'ec5b179e08fed7113c96e3ea3c8265887a8532ea8a10305285d1cf6426dcf15b'),
    ('N', 1, 17661, 427394, 253, 9,
     '1df32a76b5d0095a4da62a79b4f14432c84608e07041c76a440d6644507c08b6'),
    ('N', 2, 17655, 427100, 279, 23,
     'c2b225376cf6a6f7406d98108fafae9ce0fca7fdbad251b92b0e25c7c314a371'),
    ('N', 3, 17649, 426841, 1510, 338,
     '8aa18fe03d1966dcb8bdfa3e3b70d4836cc829b74a0ed4ca2208347c7aff2457'),
    ('N', 4, 17643, 426615, 2397, 594,
     'd0bd127ff225d795633b7a5190b736b0711c0a0ef69b80fd67bdf489767006d1'),
    ('N', 5, 17637, 426420, 3858, 1136,
     '3a4002eddbabce9a980e5aabb7a81822cac38ef3905bb4fe4784b394a72ccbab'),
    ('N', 6, 17670, 426372, 4847, 1390,
     '653a7e4b26fea97a96f703d5b3ddbe4f8304794fe59726e75241ee676ccdaba5'),
    ('N', 7, 17625, 426115, 6753, 2900,
     'dad238eed50630fddb6ec7a09a84ea44c8dd29604b47594e1db699882040ef3b'),
    ('N', 8, 17619, 426001, 6327, 2670,
     'de35a47fd1e7a8650f2817b45af97d122f14b7d70d2021f27833a3bed110a628'),
    ('N', 9, 17613, 425910, 8047, 3473,
     '59ff88142de4f28dc0bf5f717c339db8dfd9b0e74c067a719ba82f01df654841'),
    ('N', 10, 17608, 425845, 7730, 3531,
     '8c228a56517dcd85df41b46e4fe7431fc07c99b527e651e2fa1c8c250e997c8d'),
    ('N', 11, 17604, 425803, 9040, 4807,
     '8e5457375adf9db7967098e33ecaab3ac0b6b9d1174fd9a63e8a27776c3a9280'),
    ('N', 12, 17600, 425780, 5301, 2825,
     '88cf15857796a8dcb3c35badeb0d504942f46afb17dfb78ed9b3e23849703e83'),
    ('N', 13, 19492, 490055, 4982, 1421,
     '120d1516d943c10970c5d4f019e3f43a5856b9482c77ee120d55332d4129520e'),
    ('N', 14, 19492, 490055, 5057, 1721,
     '10afb6422952aec1a0ead3a62475a052c59cf7e49bf1dab5b4df7287cadffcbe'),
    ('N', 15, 19492, 490055, 4772, 1396,
     '325a18d50738a3dcd5326ab90bda8d5a19b8713a00358168953014acedce4b5a'),
    ('N', 16, 19492, 490055, 4768, 1508,
     '37afb438b5a0eb1ae2dfa3ca91eb7cf46cbfa10fc63910cb3bc8ce8bfd757d35'),
    ('N', 17, 19492, 490055, 4648, 1520,
     '806f577e4b773eb39e0142955f7239552752b4ff11b34be46b5281f8fe68cbf5'),
    ('N', 18, 19491, 490050, 4312, 1187,
     'f956fe9b04e5874b330e995bdb739455980d06c995f4ffaa5dced3bbb24bad3c'),
    ('N', 19, 19490, 490045, 4078, 1218,
     'ff112a9ecaebfb7d1751dbd4c210dc70f5576e453c1e82b5af64aa438e18d23d'),
    ('N', 20, 19489, 490040, 4684, 1498,
     'f4964e886713fedbd6566d94ea0e0bdcf567d435d630c30e86c845ca0fd77abd'),
    ('N', 21, 19488, 490035, 4125, 1205,
     '57935c7e6e3be932b641b3a731e21c616775d2f04618df352b2743c9b43999ee'),
    ('N', 22, 19487, 490030, 3213, 910,
     '0330fff4675791d65a097134c87385610ee056ea9077d5ca429f5bea45a1f813'),
)


def number(n):
    require(0 <= n < 2**31, 'varint overflow')
    data = bytearray()
    while n >= 128:
        data.append((n & 127) + 128)
        n >>= 7
    data.append(n)
    return data


def prefix(data):
    pos = 0

    def read():
        nonlocal pos
        start = pos
        value = 0
        for offset in range(0, 35, 7):
            require(pos < len(data), 'truncated number')
            b = data[pos]
            pos += 1
            value |= (b & 127) << offset
            if b < 128:
                require(value < 2**31 and (pos == start+1 or b), 'bad number')
                return value
        raise ValueError('invalid number')

    n, m = read(), read()
    require(0 < n <= 10**7 and 0 < m <= 5*10**7, 'proof dimensions')
    rows = []
    current = 0
    for _ in range(n):
        delta = read()
        require(delta > 0, 'nonincreasing source identifier')
        current += delta
        rows.append(current)
    return n, m, rows, pos


def unpack(compressed, digest):
    require(hashlib.sha256(compressed).hexdigest() == digest, 'certificate digest mismatch')
    obj = zlib.decompressobj()
    raw = obj.decompress(compressed)
    require(obj.eof and not obj.unused_data and not obj.unconsumed_tail, 'zlib framing')
    return raw


def replay(executables, entry, audit):
    task, size, variables, clauses, retained, additions, digest = entry
    name = task + str(size)
    data = unpack((ROOT / ('r2_' + name + '.rup.z')).read_bytes(), digest)
    n, m, rows, pos = prefix(data)
    require((n, m) == (retained, additions) and rows[-1] <= clauses, 'inventory mismatch')
    # Only the named rows are used. Their literals come entirely from the
    # mathematical generator. No source literal is read from the proof.
    buffer = number(variables) + number(n) + number(m)
    used = 0

    def select(i, clause):
        nonlocal used
        if used == n or i != rows[used]:
            return
        lits = sorted(set(clause), key=abs)
        require(lits and len({abs(x) for x in lits}) == len(lits), 'tautology or empty source')
        buffer.extend(number(len(lits)))
        for x in lits:
            require(1 <= abs(x) <= variables, 'bad source literal')
            buffer.extend(number(2*abs(x) + (x < 0)))
        used += 1

    if task == 'H':
        dims = high_points(size, 1, False, select)
    elif task == 'K':
        dims = high_points(size, 2, True, select, gap=1)
    elif task in ('F', 'J'):
        dims = contacts(task, 23 if task == 'F' else 21, size, select)
    elif task in ('I', 'Y'):
        dims = arms(task, size, select)
    elif task in ('S', 'M', 'L'):
        dims = balance(task, 24 if task == 'S' else 23, size, select)
    elif task == 'Q':
        dims = ambient(size, select)
    elif task == 'N':
        dims = contact_case(size, select)
    else:
        dims = generate(task, size, select)
    require(dims == (variables, clauses), 'source dimensions')
    require(used == n, 'missing source')
    cut = len(buffer)
    buffer.extend(memoryview(data)[pos:])
    del data
    for executable in executables:
        result = subprocess.run([executable], input=buffer, capture_output=True)
        require(result.returncode == 0, result.stderr.decode())
        print(name, result.stdout.decode().strip(), flush=True)
    if audit:
        # Corrupt already decompressed data. Neither digest nor zlib is
        # involved in these negative tests.
        buffer[cut:cut+2] = bytes([1, 0])
        for executable in executables:
            rejected(executable, buffer, 'bad import')


def rejected(executable, data, why):
    result = subprocess.run([executable], input=data, capture_output=True)
    require(result.returncode == 1 and why.encode() in result.stderr, 'missed corruption '+why)


def negative_tests(executable):
    # Positive controls. Rows use code 2*v + sign. Source codes are
    # absolute, learned codes and imports are positive deltas.
    units = [1, 2, 1, 1, 2, 1, 3]
    good = bytes(units + [2, 1, 1, 0])
    xor = bytes([2, 4, 2, 2, 2, 4, 2, 2, 5, 2, 3, 4, 2, 3, 5,
                 4, 1, 1, 1, 1, 1, 2, 0])
    # At step 65 import an earlier conclusion and the opposite unit.
    boundary = [1, 2, 65, 1, 2, 1, 3, 2, 1, 1] + [1, 2]*64
    for test in (good, xor, bytes(boundary + [2, 2, 64, 0])):
        require(subprocess.run([executable], input=test, capture_output=True).returncode == 0,
                'positive RUP control')
    for data, why in [
        (good[:-1], 'early EOF'),
        (good + bytes([0]), 'trailing bytes'),
        (bytes(units + [1, 1, 0]), 'RUP failed'),
        (bytes(units + [2, 1, 2, 0]), 'bad import'),
        (bytes(units + [3, 1, 1, 1, 0]), 'too many imports'),
        (good[:4] + bytes([0]) + good[5:], 'invalid literal'),
        (bytes([2, 1, 1, 2, 2, 3, 1, 1, 0]), 'invalid literal'),
        (bytes(units + [2, 1, 1, 1, 2]), 'bad clause length'),
        (bytes(boundary + [1, 1, 0]), 'RUP failed'),
        # (x or y), (x or not y) entail x but do not entail y.
        (bytes([2, 2, 3, 2, 2, 4, 2, 2, 5, 2, 1, 1, 1, 2, 1, 4, 0]), 'RUP failed'),
        (bytes([129, 0]) + good[1:], 'noncanonical number'),
        (bytes([128]*4 + [8]), 'oversize integer'),
    ]:
        rejected(executable, data, why)
    stream = zlib.compress(good)
    for wrong, digest in [(stream, '0'*64), (stream[:-1], None), (stream+stream, None)]:
        try:
            unpack(wrong, digest or hashlib.sha256(wrong).hexdigest())
        except (ValueError, zlib.error):
            continue
        raise ValueError('missed malformed certificate stream')
    for data in (b'', bytes([2, 1, 1]), bytes([2, 1, 1, 0]), bytes([129, 0, 1, 1])):
        try:
            prefix(data)
        except ValueError:
            continue
        raise ValueError('missed malformed source list')


def block(a, b):
    if min(a, b) == 2:
        return [0]
    return block(a, b-1) + [100**(a+b-5)+y for y in block(a-1, b)]


def example(lo, hi):
    return [(1000*i+x, i*i*10**13+y) for i in range(lo, hi+1)
            for x, y in enumerate(block(9-i, i))]


def orient(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (c[0]-a[0])*(b[1]-a[1])


def witness(points, cup, cap, residual=False):
    """Longest chains with a fixed first point and exact final edge."""
    n = len(points)
    require(all(a[0] < b[0] for a, b in zip(points, points[1:])), 'x order')
    signs = {}
    for t in combinations(range(n), 3):
        value = orient(*(points[i] for i in t))
        require(value, 'collinearity')
        signs[t] = 1 if value > 0 else -1
    return check_paths(n, signs, cup, cap, residual)


def check_paths(n, signs, cup, cap, residual=False):
    best = {}
    for c in (1, -1):
        for i in range(n-1):
            last = {}
            for k in range(i+1, n):
                last[i, k] = 2
                for j in range(i+1, k):
                    r = max((last[h, j] for h in range(i, j) if signs[h, j, k] == c), default=0)
                    last[j, k] = r+1 if r else 0
                best[c, i, k] = max(last[j, k] for j in range(i, k))
    require(all(best[1, i, j]+best[-1, i, j] <= 8 for i, j in combinations(range(n), 2)),
            'convex heptagon')
    for c, expected in ((1, cup), (-1, cap)):
        require(max(best[c, i, j] for i, j in combinations(range(n), 2)) == expected,
                'wrong maximum chain')
    if residual:
        for i in range(n):
            incoming = max((best[1, j, i] for j in range(i)), default=1)
            outgoing = max((best[-1, i, j] for j in range(i+1, n)), default=1)
            require(incoming < 5 or outgoing < 4, 'forbidden junction')
    return best


def six_ends():
    """A real standalone residual activating all six endpoint shapes."""
    points = [
        (0, 0), (22026465795, 19652513898), (22026465840, 19652514000),
        (22026482149, 19652555164), (22026483544, 19652559865),
        (27233369941, 38870065504), (30155399768, 23788537517),
        (30155797091, 23786490778), (30156126752, 23785847491),
        (30168398613, 23795281353), (30168398659, 23795281389),
        (30168872233, 23793270815), (30168872278, 23793270843),
        (30174106900, 23795168874), (30174106945, 23795168900),
        (31816402134, 24589980308), (31816402180, 24589980332),
        (51619053615, 34379167889),
    ]
    paths = witness(points, 6, 4, True)
    ends = {j for (c, i, j), length in paths.items() if c == 1 and length == 6}
    require(ends == {5, 10, 12, 14, 16, 17}, 'six endpoints')
    pairs = {w[-2:] for w in combinations(range(len(points)), 6)
             if all(orient(points[i], points[j], points[k]) > 0
                    for i, j, k in combinations(w, 3))}
    require({(11, 12), (13, 14), (15, 16)} <= pairs, 'three gap pairs')
    return points


def four_ends():
    """Stage 1 integer control with four distinct endpoints, rechecked here."""
    points = [
        (-44510703, 480345288), (-42851268, 464865844),
        (2139060, 18664894), (3283107, 76596),
        (7964354, 6327199), (8093350, 3740692),
        (8173578, -9793916), (9556825, -26987407),
        (18543228, 66520777), (18757430, 73943890),
        (18760851, 73911441), (18915872, 57315451),
        (20384702, 76216302), (23551839, -303693593),
        (25346661, -239977565), (31835368, -50186084),
        (32147519, -53048255), (33417704, -64166351),
        (34159246, 194530079), (34263400, 178294339),
        (34965674, 181634038), (37619827, 197640946),
        (40803750, 348556872), (43066640, 368013023),
        (45862178, 401033300), (46147445, 406047847),
    ]
    paths = witness(points, 6, 4, True)
    ends = {j for (c, i, j), length in paths.items() if c == 1 and length == 6}
    require(ends == {22, 23, 24, 25}, 'four endpoints')
    return points


def greedy_example(n, signs, starts, tau):
    """Compute the actual greedy class and its exact transversal number."""
    cups = [w for w in combinations(range(n), 6)
            if all(signs[w[i:i+3]] == 1 for i in range(4))]
    require({w[0] for w in cups} == starts, 'wrong ambient starters')
    retained = set()
    for j in reversed(range(n)):
        if not any(w[0] == j and retained.issuperset(w[1:]) for w in cups):
            retained.add(j)
    rejected = set(range(n)) - retained
    require(rejected == starts, 'wrong greedy set')
    inside = [set(w) for w in cups if rejected.issuperset(w)]
    require(len({max(w) for w in inside}) == tau, 'wrong internal endpoints')
    if tau == 0:
        return inside
    require(all(any(w.isdisjoint(pair) for w in inside)
                for pair in combinations(sorted(rejected), tau-1)), 'small hitting set')
    return inside


def doubled_example(g):
    shifts = {0: -979, 1: -127, 2: -1262, 3: -1575, 4: -3038, 10: 101}
    twice = []
    for x, y in g:
        twice.append((1000*x, 1000*y))
        if x in shifts:
            twice.append((1000*x+1, 1000*y+shifts[x]))
    witness(twice, 6, 5)
    signs = {t: 1 if orient(*(twice[j] for j in t)) > 0 else -1
             for t in combinations(range(22), 3)}
    inside = greedy_example(22, signs, {*range(10), 15, 16}, 2)
    require(any(a.isdisjoint(b) for a, b in combinations(inside, 2)),
            'two disjoint internal cups')


def controls():
    for lo, hi, n, cup, cap in ((4, 6, 25, 5, 4), (4, 7, 26, 6, 4),
                                (2, 7, 32, 6, 6), (3, 6, 30, 5, 5)):
        points = example(lo, hi)
        require(len(points) == n, 'example order')
        paths = witness(points, cup, cap, lo == 4)
    # A positively oriented change of coordinates on a subset of the
    # 32-point example reaches the terminal upper bound.
    p = example(2, 7)
    indices = [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 25, 24, 23, 22,
               21, 20, 19, 4, 18, 3, 17, 2, 1, 16, 30, 29, 0]
    points = [(10000*(y-80000000000*x)+x, -x) for i in indices for x, y in (p[i],)]
    require(len(points) == 27 and len(set(indices)) == 27, 'terminal example')
    witness(points, 5, 5)
    witness(points[:23], 5, 4)
    require(all(orient(*t) > 0 for t in combinations(points[22:], 3)), 'terminal tail')
    tail = [(10**21+x, y) for x, y in (
        (0, -3000000000), (10**8, -10000000), (10**8+10000, 1246877),
        (10**8+10100, 5000000), (10**8+10101, 3000000000000))]
    shared = points[:23]+tail
    witness(shared, 6, 5)
    require(all(orient(*t) > 0 for x in points[:23] for t in combinations([x]+tail, 3)),
            'shared retained tail')
    signs = {t: 1 if orient(*(shared[j] for j in t)) > 0 else -1
             for t in combinations(range(28), 3)}
    greedy_example(28, signs, set(range(23)), 0)
    earlier = witness(shared[:27], 5, 5)
    low = {j for j in range(27) if all(earlier[c, i, j] < 5
                                       for i in range(j) for c in (1, -1))}
    require(low == {*range(17), 18, 20, 25} and
            all(earlier[1, j, 26] == 5 for j in (18, 20)), 'interleaved low vertices')
    z = list(enumerate([0, -260345, -520699, -781064, -1033022, -1293855,
                        -1554697, -1815467, -2076286, -1927980, -2224469, -2524076,
                        -2814986, -3113926, -3410415, -3654017, -3956165, -4258304,
                        -4560432, -4945203, -5206502, -5466827, 0]))
    witness(z, 5, 5)
    witness(z[:19], 4, 4)
    require(all(orient(*t) > 0 for t in combinations(z[18:], 3)), 'short terminal tail')
    full_prefix = list(enumerate(block(5, 5)))
    witness(full_prefix, 4, 4)
    full_prefix.append((20, 10**18))
    witness(full_prefix, 5, 4)
    require(all(orient(*t) > 0 for t in combinations(full_prefix[16:], 3)),
            'fourth-last prefix starter')
    g = list(enumerate([0, -1300, -2117, -2285, -2088, -6511, -5396, -4270,
                        -3134, -818, -880, -998, -1107, -1200, -1118, 0]))
    witness(g, 6, 4)
    cups = [w for w in combinations(range(16), 6)
            if all(orient(g[i], g[j], g[k]) > 0 for i, j, k in combinations(w, 3))]
    starts = {w[0] for w in cups}
    require(starts == {0, 1, 2, 3, 4, 10} and tuple(sorted(starts)) in cups,
            'G16 starters')
    require(all(any(w[0] == i and starts.isdisjoint(w[1:]) for w in cups)
                for i in starts), 'G16 retained cups')
    doubled_example(g)
    print('Integer examples passed for B, D, ES, C, T = 23, Z = 19, D18, G16, G22 and 23 shared-tail rejections.', flush=True)
    return points, g


def abstract_models():
    """Finite obstructions to some stronger abstract auxiliary statements."""
    sizes = {'T23': 27, 'D24': 24, 'G25': 25}
    tables = {}
    for line in (ROOT / 'r2_models.txt').read_text().splitlines():
        name, raw = line.split()
        require(name in sizes and name not in tables, 'model identifier')
        n = sizes[name]
        triples = list(combinations(range(n), 3))
        require(len(raw) == len(triples) and set(raw) <= {'+', '-'}, 'model data')
        signs = {t: 1 if s == '+' else -1 for t, s in zip(triples, raw)}
        tables[name] = signs
        for group in combinations(range(n), 4):
            seq = [signs[t] for t in combinations(group, 3)]
            require(sum(a != b for a, b in zip(seq, seq[1:])) <= 1, 'packet violation')
    require(tables.keys() == sizes.keys(), 'missing model')
    t = tables['T23']
    check_paths(27, t, 5, 5)
    check_paths(23, t, 5, 4)
    require(all(t[q] > 0 for q in combinations(range(22, 27), 3)), 'T23 tail')
    check_paths(24, tables['D24'], 6, 4, True)
    check_paths(25, tables['G25'], 6, 5)
    inside = greedy_example(25, tables['G25'], {*range(12), 17, 18, 19}, 3)
    require(len(inside) == 21, 'G25 internal cup count')
    print('Abstract controls passed for T23, D24 and G25.', flush=True)
    return tables


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--audit', action='store_true')
    args = parser.parse_args()
    required = {('B', 26), ('D', 29), ('T', 24), ('H', 12), ('K', 10)}
    required.update(('J', h) for h in range(1, 10))
    required.update(('F', h) for h in range(3, 12))
    required.update({('Y', 12), ('I', 14)})
    required.update(('S', h) for h in range(5, 12))
    required.update(('M', h) for h in range(3, 7))
    required.update(('L', h) for h in range(3, 7))
    required.add(('Q', 14))
    required.update(('N', i) for i in range(1, 23))
    require(len(PROOFS) == len(required) and {p[:2] for p in PROOFS} == required,
            'missing or duplicated case')
    six_ends()
    terminal, g = controls()
    models = abstract_models()
    four_cups()
    last_gap()
    for early in (False, True):
        three_trailing(early)
        if args.audit:
            try:
                three_trailing(early, corrupt=True)
            except ValueError:
                pass
            else:
                raise ValueError('reversed trailing-point premise accepted')
    if args.audit:
        try:
            four_cups(corrupt=True)
        except ValueError:
            pass
        else:
            raise ValueError('reversed four-cup premise accepted')
        try:
            last_gap(corrupt=True)
        except ValueError:
            pass
        else:
            raise ValueError('reversed final-gap premise accepted')
    print('Both 24-point obstructions and both trailing-point cases checked.', flush=True)
    if args.audit:
        from r2_positive import positive, positive_signs
        positive('B', example(4, 6), 25)
        positive('T', terminal, 23)
        positive_signs('T', 27, models['T23'], 23)
        positive('D', four_ends(), 26)
        positive_signs('D', 24, models['D24'], 24)
        from r2_rejpos import control
        for label in ('H', 'J', 'F'):
            control(label, models['G25'], 12, 3)
        integer_signs = {t: 1 if orient(*(g[i] for i in t)) > 0 else -1
                         for t in combinations(range(16), 3)}
        for label in ('H', 'F'):
            control(label, integer_signs, 5, 1)
        from r2_balancepos import controls as balance_controls, positive as balance_positive
        from r2_armspos import controls as arm_controls
        balance_controls(example, witness)
        same = arm_controls(example, witness, orient)
        witness(same, 5, 5)
        balance_positive('S', same, 16)
        from r2_crosspos import cross_control
        cross_control(models['G25'], [*range(12), 17, 18, 19])
        cross_control(models['G25'], [*range(4, 12), 17, 18, 19])
        cross_control(integer_signs, [0, 1, 2, 3, 4, 10])
        cross_control(models['G25'], [*range(12), 17, 18, 19], True)
        cross_control(models['G25'], [*range(12), 17, 18, 19], True, 7)
        cross_control(models['G25'], [*range(4, 12), 17, 18, 19], True, 7)
        cross_control(integer_signs, [0, 1, 2, 3, 4, 10], True)
    with tempfile.TemporaryDirectory(dir=ROOT, prefix='r2_check_') as work:
        executables = []
        env = dict(os.environ, TMPDIR=work)
        sources = ['r2_rup'] + (['r2_bitverify'] if args.audit else [])
        for name in sources:
            executable = Path(work)/name
            subprocess.run(['c++', '-std=c++17', '-O3', str(ROOT/(name+'.cpp')),
                            '-o', str(executable)], env=env, check=True)
            executables.append(executable)
        for proof in PROOFS:
            replay(executables, proof, args.audit)
        if args.audit:
            for executable in executables:
                negative_tests(executable)
            print('Corruption controls passed.', flush=True)
    print('B = 25, T = 23. With the hand reductions: C <= 46, D <= 28, greedy R <= 24, ES(7) <= 72.')


if __name__ == '__main__':
    main()
