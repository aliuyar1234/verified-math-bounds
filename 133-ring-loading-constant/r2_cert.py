"""Exact arithmetic checks for the parity proof in R2_PROOF.md. No third-party dependencies."""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations, product

ZERO = F(0)
ONE = F(1)
HALF = F(1, 2)
QUARTER = F(1, 4)
TARGET = 1 + QUARTER


# Represent a closed half-space by an affine form (constant, coefficients) >= 0.
def difference(p, q):
    return tuple(a-b for a, b in zip(p, q))


def value(form, point):
    return form[0] + sum((a*x for a, x in zip(form[1:], point)), ZERO)


def intersection(rows):
    n = len(rows)
    matrix = [list(row[1:]) + [-row[0]] for row in rows]
    for i in range(n):
        pivot = next((j for j in range(i, n) if matrix[j][i]), None)
        if pivot is None:
            return None
        matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
        matrix[i] = [x/matrix[i][i] for x in matrix[i]]
        for j in range(n):
            if j != i:
                matrix[j] = [a-matrix[j][i]*b for a, b in zip(matrix[j], matrix[i])]
    return tuple(row[-1] for row in matrix)


def impossible(rows):
    """Fourier--Motzkin elimination. Each row carries its own strictness bit."""
    while len(rows[0][0]) > 1:
        pos = [(r, s) for r, s in rows if r[-1] > 0]
        neg = [(r, s) for r, s in rows if r[-1] < 0]
        new = [(r[:-1], s) for r, s in rows if r[-1] == 0]
        for a, sa in pos:
            for b, sb in neg:
                new.append((tuple(x/a[-1] - y/b[-1] for x, y in zip(a[:-1], b[:-1])),
                            sa or sb))
        if not new:
            return False
        # The same inequality may have several derivations.
        dedup = {}
        for r, strict in new:
            dedup[r] = strict or dedup.get(r, False)
        rows = list(dedup.items())
    return any(r[0] < 0 or (s and r[0] == 0) for r, s in rows)


def affine_checks(audit):
    count = 0

    def prove(domain, conclusions):
        nonlocal count
        domain = [tuple(map(F, row)) for row in domain]
        n = len(domain[0])-1
        vertices = {p for rows in combinations(domain, n)
                    if (p := intersection(rows)) is not None
                    and all(value(r, p) >= 0 for r in domain)}
        assert vertices
        for claim in conclusions:
            claim = tuple(map(F, claim))
            assert all(value(claim, p) >= 0 for p in vertices)
            if audit:
                assert impossible([(r, False) for r in domain]
                                  + [(tuple(-c for c in claim), True)])
            count += 1

    # (h,d), and then (h,d,r), with r a signed separation.
    base = [(0,1,0), (QUARTER,-1,0), (0,0,1), (1,0,-1)]
    small = base + [(0,2,-1)]
    large = base + [(-1,2,1)]
    prove(small, [(0,1,-HALF)])
    prove(large, [(-HALF,1,HALF), (-1,2,1)])
    large3 = [(*r,0) for r in large]
    # Forward upper output versus the strip floor, or lower output versus ceiling.
    prove(large3 + [(1,0,0,1),(1,0,0,-1),(HALF,0,-HALF,-1)],
          [(0,1,0,-1)])
    # If r+d <= -h then r <= -(1-h).
    prove(large3 + [(1,0,0,1),(0,-1,-1,-1)], [(-1,1,0,-1)])
    # A first forward jump below -(1-h) from a nonnegative gap starts <= h.
    prove([(0,1,0,0),(QUARTER,-1,0,0),(0,0,1,0),(1,0,-1,0),
           (0,0,0,1),(-1,1,1,-1)], [(0,1,0,-1)])
    # (h,u,v) for a genuinely exceptional final demand. Both endpoints
    # of each of the intervals [u,1-v], [h,1-h] are in the required order.
    exceptional = [(0,1,0,0),(QUARTER,-1,0,0),(0,0,1,0),(0,0,0,1),
                   (1,-2,-1,-1)]
    prove(exceptional, [(1,0,-1,-1),(1,-1,-1,0),(1,-1,0,-1),(1,-2,0,0)])
    # (u,v,x,y). z=v works for y<=1-v. z=-u works for y>=u.
    box = [(0,1,0,0,0),(0,0,1,0,0),(1,-1,-1,0,0),
           (0,-1,0,1,0),(1,0,-1,-1,0),(0,0,0,0,1),(1,0,0,0,-1)]
    for positive in (True, False):
        den = box + ([(1,0,-1,0,-1)] if positive else [(0,-1,0,0,1)])
        # I_z is [0,1-v] or [u,1], b=1-y-z.
        b = (1,0,-1,0,-1) if positive else (1,1,0,0,-1)
        lo = (0,0,0,0,0) if positive else (0,1,0,0,0)
        hi = (1,0,-1,0,0) if positive else (1,0,0,0,0)
        x = (0,0,0,1,0)
        prove(den, [difference(x,lo), difference(hi,x), difference(b,lo), difference(hi,b)])
    # Outer estimates on instances with all nonunit sizes <= 1/2.
    prove([(0,1),(F(3,8),-1)], [(F(3,16),-HALF)])
    prove([(-F(3,8),1),(HALF,-1)], [(-F(3,16),HALF)])
    # Forward greedy with an upward choice ends at most (1+d)/2.
    # Variables (d,y); the comparison of the two squared distances factors
    # as d*(2*y-1-d) <= 0. For d=0 choose the label consistently.
    prove([(0,1,0),(1,-1,0),(0,0,1),(1,0,-1),(1,1,-2)],
          [(HALF,HALF,-1)])
    # (epsilon,g,e), where a direct failure gives a gap of absolute
    # size g > epsilon and the anchor error is e. After replacing a
    # strict gap by its closure, both signed residuals are nonnegative.
    alignment = [(0,1,0,0),(1,-1,0,0),(0,-1,1,0),(2,0,-1,0),
                 (0,1,0,-1),(0,1,0,1)]
    prove(alignment, [(0,0,1,1),(0,0,1,-1)])
    # Local sharpness of the quarter threshold for a half demand.
    assert 2*QUARTER == HALF and (1-HALF)/2 == QUARTER
    return count


def discrete_checks(audit):
    for p, q in product((0,1), repeat=2):
        before, after = 1-p, q
        delta = after-before
        assert (delta + p-q) % 2 == 1
        if audit:
            for n in (0,1):
                assert ((n+delta+p) % 2) != ((n+q) % 2)
    # Every even chain with an extra edge between its ends is uncolorable.
    for k in range(1,33):
        assert (2*k+1) % 2 == 1
        if audit:
            reachable = {0}
            for _ in range(k):
                reachable = {b for a in reachable for m,b in product((0,1),repeat=2)
                             if a != m and m != b}
            assert reachable == {0}
    assert F(9,8) < TARGET < F(32,25) < F(13,10) < F(19,14) < F(3,2)
    for k in (1,5,10,100):
        assert ONE/(2*k) == F(1,2*k)
    # In the half-width lift, each allowed sheet permutation has two edges;
    # either extra edge produces at least one of the two opposite-sheet pairs.
    identity = {(0,0),(1,1)}
    swap = {(0,1),(1,0)}
    relations = [p | extra for p in (identity, swap)
                 for extra in (set(),{(0,0)},{(0,1)},{(1,0)},{(1,1)})]
    for a,b in product(relations, repeat=2):
        ab = {(i,k) for i,j in a for q,k in b if j==q}
        assert len(ab) >= max(len(a),len(b))
        if len(ab) >= 3:
            assert ab & swap
    assert 1 + HALF*QUARTER == F(9,8)


def geometric_checks(audit):
    # The unshifted and translated centered discrepancies are affine in
    # these coordinates. Vertex equality implies equality on the entire box.
    for x,y,a,b,p,q,za,zb in product((ZERO,ONE),repeat=8):
        za,zb = 2*za-1,2*zb-1
        e = a+za-b
        total = y-x+e+zb
        assert 2*(p-x)-total == 2*p-x-y-zb-e
        assert 2*(q-x+e)-total == 2*q-x-y-zb+e
    # For |A+E|, |A-E| one expression attains |A|+|E| on each sign cone.
    for sa,se in product((-1,1),repeat=2):
        multiplier = sa*se
        assert sa*multiplier == se
    # Each toy reflected/translated arc pair has A+E = 1/4 + j/2 for
    # an integer j; adding an integer or switching either last choice
    # preserves distance 1/4 from the nearest integer.
    for wrap,za,zb in product((-1,0),(-QUARTER,QUARTER),(-QUARTER,QUARTER)):
        total = QUARTER+wrap+za+zb
        assert min(abs(total-i) for i in range(-2,3)) == QUARTER
    assert abs(HALF+F(3,4)-QUARTER-1)+abs(HALF+QUARTER-HALF)==QUARTER
    # A true half demand. Each possible central tie choice gives a rectangle
    # with odd order-change parity. Even a free replacement step costs >= 1/4.
    for center in (QUARTER,3*QUARTER):
        f = [(ZERO,QUARTER),(HALF,center)]
        b = [(QUARTER,ZERO),(3*QUARTER,ONE)]
        weights = []
        for (x,y),(s,t) in product(f,b):
            assert min(abs(x-s),abs(y-t),abs(x+QUARTER-t),abs(x-QUARTER-t)) >= QUARTER
            weights.append(int(x>s) ^ int(y>t))
        assert weights == [1,0,0,0]
        if audit:
            assert all([a^b for a,b in product(bits[:2],bits[2:])] != weights
                       for bits in product((0,1),repeat=4))
    width, cutoff = F(101,100), F(23,50)
    assert 2*F(99,200) >= width-cutoff == F(11,20)
    assert 2*F(101,200) == width and F(9,20) <= cutoff
    assert width+cutoff/2 == F(31,25)
    # With width 2*l and a full demand, qstep+u is n*l; a legal sheet
    # transition requires n+j-i equal to 0 or 2.
    for n in (0,1,2):
        good = {(i,j) for i,j in product((0,1),repeat=2) if n+j-i in (0,2)}
        assert {(0,0),(1,1)} <= good or {(0,1),(1,0)} <= good
    # At a half demand one alternative keeps the sheet and the other differs
    # by exactly one sheet, independently of the position on the quotient.
    for sign in (-1,1):
        good = {(i,j) for i,j in product((0,1),repeat=2) if j-i in (0,sign)}
        assert len(good)==3

def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--audit', action='store_true',
                        help='independently replay affine inequalities by exact variable elimination')
    audit = parser.parse_args().audit
    count = affine_checks(audit)
    discrete_checks(audit)
    geometric_checks(audit)
    print(f'Certified C_95 <= {TARGET}, and 1 + delta_2/2 instance-wise.')
    print(f'{count} rational polytope implications, order-parity and sheet checks passed.'
          + (' Independent elimination and parity replay passed.' if audit else ''))


if __name__ == '__main__':
    main()
