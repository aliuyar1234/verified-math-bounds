"""Two strict-order cases for the three trailing points in Section 4."""
from itertools import combinations
from r2_sources import require


def three_trailing(early, corrupt=False):
    """No comparison of unrelated names is used. They may even coincide."""
    chains = ('X1234A', 'X1234B', '4pquvw', 'Rijklm', 'Tdefgh',
              'XABRS', 'XABRT', 'XABST')
    # p,q,u,v,w are Q1,...,Q5. i,...,m are R1,...,R5. d,...,h are T1,...,T5.
    earlier = set()
    for chain in ('X1234pquvwABRSTdefgh', 'Rijklm', 'Tk' if early else 'kT'):
        earlier.update(combinations(chain, 2))
    names = {p for pair in earlier for p in pair}
    for v in sorted(names):
        earlier.update((i, j) for i in names for j in names
                       if (i, v) in earlier and (v, j) in earlier)
    require(all(i != j for i, j in earlier), 'inconsistent order')

    def check(word):
        require(all(p in earlier for p in combinations(word, 2)), 'unjustified order '+word)

    signs = {}
    for chain in chains:
        check(chain)
        for t in combinations(chain, 3):
            signs[''.join(t)] = 1
    signs['RST'] = 1 if corrupt else -1

    def imply(row):
        missing = [key for key, value in row if key not in signs]
        require(len(missing) == 1, 'not a unit implication')
        for key, value in row:
            if key != missing[0]:
                require(signs[key] == value, 'inconsistent antecedent '+key)
        signs[missing[0]] = -next(v for k, v in row if k == missing[0])

    def packet(word, skip, first):
        check(word)
        seq = [''.join(t) for t in combinations(word, 3)]
        del seq[skip]
        imply(list(zip(seq, (first, -first, first))))

    def turns(c, word):
        check(word)
        return [(word[i:i+3], c) for i in range(len(word)-2)]

    def forbid(c, word, other=''):
        row = turns(c, word)
        if other:
            require(word[0] == other[0] and word[-1] == other[-1] and
                    len(word)+len(other) == 9, 'wrong polygon')
            row.extend(turns(-c, other))
        else:
            require(len(word) == (7 if c == 1 else 6), 'wrong chain length')
        imply(row)

    forbid(1, 'XABRklm')
    if early:
        forbid(-1, 'RSTl', 'Rijkl')
        packet('BRTk', 3, 1)
        packet('BSTl', 1, 1)
        packet('BTkl', 2, -1)
        packet('Tklm', 1, 1)
        final, color = 'XABSTlm', 1
    else:
        forbid(1, 'X1234vw')
        forbid(1, 'X123BRT')
        for word in ('X1234AB', 'X1234AR', 'X1234Bm', 'XARjklm',
                     'STdefgh', 'XABSTgh'):
            forbid(1, word)
        packet('34vB', 3, -1)
        packet('34vB', 2, -1)
        packet('3vBR', 1, 1)
        packet('4vBm', 1, 1)
        forbid(1, '4pquj', '4ARj')
        forbid(1, '4pquvB', '4AB')
        forbid(1, 'Rdefg', 'RSTg')
        forbid(1, 'Rijkd', 'RSTd')
        forbid(1, 'ujklm', 'uvBm')
        forbid(-1, 'uvBRkd')
        packet('Rkde', 1, 1)
        final, color = 'qujkde', -1
    for triple, value in turns(color, final):
        require(signs.get(triple) == value, 'unfinished contradiction '+triple)
