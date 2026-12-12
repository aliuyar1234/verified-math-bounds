"""Two direct implications on 24 ordered vertices. Names are abscissa indices."""
from itertools import combinations
from r2_sources import require


def four_cups(corrupt=False):
    # The four given chains in the order used in Section 4.
    chains = [(0, 1, 2, 3, 4, 10), tuple(range(4, 10)),
              tuple(range(11, 17)), tuple(range(18, 24))]
    signs, steps, turn, forbid, packet = rules(chains, (11, 17, 18), corrupt)
    forbid(1, (0, 1, 4, 6, 7, 8, 9))
    forbid(1, (0, 1, 2, 3, 4, 8, 9))
    forbid(1, (0, 1, 2, 3, 4, 10, 11))
    forbid(1, (0, 1, 2, 3, 4, 10, 16))
    forbid(1, (4, 5, 6, 7, 8, 9, 10))
    forbid(1, (10, 11, 12, 13, 14, 15, 16))
    forbid(1, (11, 12, 13, 14, 15, 18), (11, 17, 18))
    forbid(1, (14, 18, 19, 20, 21, 22, 23))
    forbid(1, (11, 12, 13, 14, 15, 16, 23))
    forbid(1, (17, 18, 19, 20, 21, 22, 23))
    packet(1, 4, 6, 10, 1)
    packet(3, 4, 8, 10, 1)
    packet(4, 6, 10, 16, -1)
    packet(4, 8, 10, 16, -1)
    packet(14, 15, 18, 19, -1)
    for i in (7, 8):
        forbid(1, (4, 5, 6, i, 12), (4, 10, 11, 12))
    forbid(1, (6, 12, 13, 14, 15, 16), (6, 10, 16))
    forbid(1, (11, 12, 13, 14, 19), (11, 17, 18, 19))
    forbid(1, (15, 19, 20, 21, 22, 23), (15, 16, 23))
    for i in (7, 8):
        packet(6, i, 12, 13, -1)
    packet(14, 15, 19, 20, -1)
    for i in (7, 8):
        forbid(-1, (6, i, 13, 14, 19, 20))
    forbid(-1, (7, 8, 10, 16), (7, 13, 14, 15, 16))
    forbid(-1, (8, 9, 10, 16), (8, 13, 14, 15, 16))
    packet(4, 9, 10, 16, -1)
    for t in steps((4, 5, 6, 7, 8, 10)):
        turn(t, 1)
    turn((4, 9, 10), -1)


def last_gap(corrupt=False):
    """Second implication using the numbering of Section 4."""
    chains = [(0, 1, 2, 3, 4, 10), (0, 1, 2, 3, 4, 11),
              tuple(range(4, 10)), tuple(range(12, 18)),
              tuple(range(18, 24)), (0, 10, 11, 12, 18)]
    signs, steps, turn, forbid, packet = rules(chains, (12, 18, 19), corrupt)
    forbid(1, (0, 18, 19, 20, 21, 22, 23))
    forbid(1, (0, 1, 2, 3, 4, 8, 9))
    forbid(1, (0, 1, 2, 3, 11, 12, 18))
    for j in (11, 12):
        forbid(1, (0, 1, 2, 3, 4, 10, j))
    for j in (12, 17):
        forbid(1, (0, 1, 2, 3, 4, 11, j))
    forbid(1, (0, 10, 12, 14, 15, 16, 17))
    forbid(1, (0, 10, 11, 12, 15, 16, 17))
    forbid(1, (0, 10, 11, 12, 18, 20, 21))
    for j in (19, 20):
        forbid(1, (12, 13, 14, 15, 16, j), (12, 18, j))
    for j in (18, 23):
        forbid(1, (12, 13, 14, 15, 16, 17, j))
    forbid(1, (17, 18, 19, 20, 21, 22, 23))
    packet(3, 4, 8, 11, 1)
    packet(3, 8, 11, 12, -1)
    packet(4, 8, 11, 17, -1)
    forbid(1, (4, 5, 6, 7, 14), (4, 10, 12, 14))
    forbid(1, (4, 5, 6, 7, 15), (4, 11, 12, 15))
    forbid(1, (4, 5, 6, 7, 8, 11), (4, 10, 11))
    forbid(1, (16, 19, 20, 21, 22, 23), (16, 17, 23))
    packet(15, 16, 19, 20, -1)
    forbid(1, (7, 14, 15, 16, 17), (7, 8, 11, 17))
    forbid(-1, (6, 7, 15, 16, 19, 20))
    forbid(-1, (7, 8, 11, 12, 17), (7, 15, 16, 17))
    forbid(-1, (6, 7, 14, 15, 19, 20))
    forbid(1, (0, 10, 11, 12, 17, 19), (0, 18, 19))
    forbid(-1, (12, 17, 18, 19), (12, 13, 14, 15, 19))
    forbid(1, (0, 10, 11, 12, 17, 18, 23))
    forbid(1, (16, 20, 21, 22, 23), (16, 17, 18, 23))
    forbid(1, (17, 19, 20, 21, 22, 23), (17, 18, 23))
    packet(15, 16, 20, 21, -1)
    forbid(1, (12, 13, 14, 15, 20), (12, 17, 19, 20))
    for t in steps((6, 7, 14, 15, 20, 21)):
        turn(t, -1)


def rules(chains, negative, corrupt):
    signs = {t: 1 for chain in chains for t in combinations(chain, 3)}
    require(negative not in signs, 'inconsistent premises')
    signs[negative] = 1 if corrupt else -1

    def turn(triple, sign):
        require(signs.get(triple) == sign, ('unproved turn', triple, sign))

    def put(triple, sign):
        require(len(triple) == 3 and 0 <= triple[0] < triple[1] < triple[2] < 24,
                'wrong triple order')
        require(triple not in signs, 'repeated conclusion')
        signs[triple] = sign

    def steps(chain):
        require(all(a < b for a, b in zip(chain, chain[1:])), 'chain order')
        return [chain[i:i+3] for i in range(len(chain)-2)]

    def forbid(sign, chain, opposite=None):
        # Deduce the only missing turn by contradiction.
        if opposite is None:
            require(len(chain) == (7 if sign == 1 else 6), 'unjustified chain bound')
        else:
            require(len(chain) + len(opposite) == 9 and chain[0] == opposite[0] and
                    chain[-1] == opposite[-1], 'bad polygon endpoints')
            for triple in steps(opposite):
                turn(triple, -sign)
        missing = [t for t in steps(chain) if t not in signs]
        require(len(missing) == 1, ('ambiguous missing turn', chain))
        for t in steps(chain):
            if t != missing[0]:
                turn(t, sign)
        put(missing[0], -sign)

    def packet(a, b, d, k, sign):
        rows = list(combinations((a, b, d, k), 3))
        unknown = [t for t in rows if t not in signs]
        targets = []
        for t in unknown:
            for subseq in combinations(rows, 3):
                if t not in subseq or any(z not in signs for z in subseq if z != t):
                    continue
                x, y, z = [signs.get(r, -sign) for r in subseq]
                if x == z and x != y:
                    targets.append(t)
        require(targets, 'packet does not force the turn')
        for t in set(targets):
            put(t, sign)

    return signs, steps, turn, forbid, packet
