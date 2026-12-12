#!/usr/bin/env python3
"""Track 192, Stage 2. Standalone exact certificates, including Stage 1.

Only the Python standard library is needed. No external data files are read or written.
"""
if not __debug__:
    raise RuntimeError("The exact verifier requires assertions. Do not use -O or -OO.")

from collections import Counter, defaultdict
from fractions import Fraction as R
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial, gcd, isqrt, lcm, prod


def factors(n):
    assert n > 0
    d = 2
    while d <= n // d:
        if n % d == 0:
            yield d
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        yield n


def primary(n, p):
    a = 1
    while n % (a*p) == 0:
        a *= p
    return a


def prime_list(n):
    return [p for p in range(2, n+1) if all(p % q for q in range(2, isqrt(p)+1))]


def order_mod(q, p):
    assert 1 < q < p
    return next(i for i in range(1, p) if pow(q, i, p) == 1)


def geometric(ps):
    return prod((R(q, q-1) for q in ps), start=R(1))


def minimal(D):
    out = []
    for a in sorted(set(D)):
        if all(a % b for b in out):
            out.append(a)
    return tuple(out)


@cache
def _density(D):
    if not D:
        return R(0)
    d, rest = D[0], D[1:]
    return R(1, d) + _density(rest) - _density(minimal(lcm(d, i) for i in rest))


def density(D):
    return _density(minimal(D))


def subsumed(A, B):
    return all(any(a % b == 0 for b in B) for a in A)


def bits(m):
    while m:
        k = m.bit_length()-1
        yield k
        m ^= 1 << k


def pack(xs):
    a = 0
    for i in xs:
        a |= 1 << i
    return a


def subsets(v):
    for k in range(len(v)+1):
        yield from combinations(v, k)


def antichains(D):
    # Split on the pivot of highest comparability degree.
    if not D:
        yield ()
        return
    comp = {d: tuple(t for t in D if d % t and t % d) for d in D}
    x = min(D, key=lambda d: len(comp[d]))
    yield from antichains(tuple(t for t in D if t != x))
    for tail in antichains(comp[x]):
        yield tuple(sorted((x,)+tail))


def compose(a, b):
    return tuple(map(a.__getitem__, b))


def cycle(n, letters):
    c = list(range(n))
    for a, b in zip(letters, letters[1:]+letters[:1]):
        c[a] = b
    return tuple(c)


def even(x):
    # Cycle decomposition, independent of the inversion sign.
    seen = set()
    sign = 0
    for i in range(len(x)):
        if i not in seen:
            sign ^= 1
            while i not in seen:
                seen.add(i)
                i = x[i]
                sign ^= 1
    return sign == 0


def multiplication(elements, fn):
    X = list(elements)
    index = {x:i for i, x in enumerate(X)}
    assert len(X) == len(index)
    return [[index[fn(a, b)] for b in X] for a in X]


def symmetric(n, alternating=True):
    X = [x for x in permutations(range(n)) if not alternating or even(x)]
    assert len(X) == factorial(n) // (2 if alternating else 1)
    return multiplication(X, compose)


def matrices(p, projective=False):
    # Represent SL_2 faithfully on vectors. For PSL_2 use its action on lines.
    def point(a, b):
        if not projective:
            return (a, b)
        return (a * pow(b, -1, p) % p, 1) if b else (1, 0)
    pts = sorted({point(a, b) for a, b in product(range(p), repeat=2) if a or b})
    ids = {x:i for i, x in enumerate(pts)}
    images = []
    for a, b, c, d in product(range(p), repeat=4):
        if (a*d-b*c) % p == 1:
            images.append(tuple(ids[point((a*x+b*y) % p, (c*x+d*y) % p)] for x, y in pts))
    assert len(images) == (p*p-1)*p
    assert set(Counter(images).values()) == ({2} if projective else {1})
    return multiplication(sorted(set(images)), compose)


def cyclic(n):
    return [[(a+b) % n for b in range(n)] for a in range(n)]


def direct(X, Y):
    return [[a*len(Y)+b for a in row for b in col] for row in X for col in Y]


def affine(p):
    # Act faithfully by permutations of the binary vector space.
    if p == 5:
        points = [v for v in range(32) if v.bit_count() % 2 == 0]
        linear = [[sum(1 << pi[j] for j in bits(x)) for x in points]
                  for pi in permutations(range(5)) if even(pi)]
        assert len(points) == 16 and len(linear) == 60
    else:
        assert p == 7
        points = list(range(8))
        r = (0, 2, 4, 6, 3, 1, 7, 5)
        assert all(r[x ^ y] == r[x] ^ r[y] for x in points for y in points)
        linear = [tuple(points)]
        for _ in range(6):
            linear.append(compose(r, linear[-1]))
        assert compose(r, linear[-1]) == linear[0] and len(set(linear)) == 7
        assert {f[1] for f in linear} == set(range(1, 8))
    ids = {x:i for i, x in enumerate(points)}
    X = [tuple(ids[t ^ v] for v in f) for t in points for f in linear]
    return multiplication(X, compose)


class FiniteGroup:
    def __init__(self, table):
        self.table = T = table
        self.n = n = len(T)
        self.full = (1 << n)-1
        self.flag = [1 << x for x in range(n)]
        all_rows = list(range(n))
        assert T[0] == all_rows and [row[0] for row in T] == all_rows
        assert all(sorted(row) == all_rows for row in T)
        self.inv = [row.index(0) for row in T]
        assert all(T[y][i] == 0 for i, y in enumerate(self.inv))
        # Verify the right-action associativity equations for spanning letters.
        letters = []
        reach = 1
        while reach != self.full:
            s = (self.full ^ reach).bit_length()-1
            letters.append(s)
            for x, row in enumerate(T):
                assert [T[a][s] for a in row] == [row[r[s]] for r in T]
            reach = self.span(letters)
        self.gen = tuple(letters)
        self.conj = [[T[z][y] for z in row] for row, y in zip(T, self.inv)]
        self.powers = {}
        self.order = []
        for i in all_rows:
            c = self.span([i])
            n_i = c.bit_count()
            assert n % n_i == 0
            self.order.append(n_i)
            self.powers.setdefault(c, i)

    def span(self, letters, base=1):
        rows = [self.table[g] for g in letters]
        flags = self.flag
        found = base
        todo = list(bits(base))
        while todo:
            x = todo.pop()
            for row in rows:
                z = row[x]
                f = flags[z]
                if not found & f:
                    found |= f
                    todo.append(z)
        return found

    def image(self, row, A):
        return sum(self.flag[row[x]] for x in bits(A))

    def cosets(self, H, ambient=None):
        todo = self.full if ambient is None else ambient
        while todo:
            x = todo.bit_length()-1
            C = self.image(self.table[x], H)
            assert C & todo == C and C.bit_count() == H.bit_count()
            yield C
            todo ^= C

    def lattice(self):
        # Extend by one generator of each cyclic subgroup. Also prune by
        # H-double cosets and normalizer conjugation. No maximal-subgroup list.
        reps = [(1, ())]
        subgroups = {1}
        normal = []
        seeds = [self.flag[x] for x in self.powers.values()]
        for H, gens in reps:
            normalizer = [x for x, row in enumerate(self.conj)
                          if all(self.flag[row[g]] & H for g in gens)]
            assert len(normalizer) % H.bit_count() == 0
            if len(normalizer) == self.n:
                normal.append(H)
            covered = H
            for b in seeds:
                if covered & b:
                    continue
                x = b.bit_length()-1
                todo = [self.conj[t][x] for t in normalizer]
                # All elements visited here give conjugate extensions.
                covered |= pack(todo)
                while todo:
                    t = todo.pop()
                    for g in gens:
                        v = self.table[t][g]
                        if not self.flag[v] & covered:
                            todo.append(v)
                            covered |= self.flag[v]
                K = self.span(gens+(x,), H)
                if K not in subgroups:
                    reps.append((K, gens+(x,)))
                    orbit = [K]
                    subgroups.add(K)
                    for U in orbit:
                        for s in self.gen:
                            Y = self.image(self.conj[s], U)
                            if Y not in subgroups:
                                orbit.append(Y)
                                subgroups.add(Y)
        assert self.full in normal
        for H in subgroups:
            assert H & 1 and self.n % H.bit_count() == 0
            X = list(bits(H))
            assert all(self.flag[self.inv[x]] & H for x in X)
            assert all(self.flag[row[y]] & H for x in X for row in [self.table[x]] for y in X)
        assert set(normal) == {H for H in subgroups
                               if all(self.image(self.conj[g], H) == H for g in self.gen)}
        assert sum(self.n // sum(all(self.flag[row[g]] & H for g in gens) for row in self.conj)
                   for H, gens in reps) == len(subgroups)
        self.reps = {H:gs for H, gs in reps}
        self.subgroups = subgroups
        self.normal = set(normal)
        self.rows = defaultdict(list)
        self.first = defaultdict(list)
        for H in sorted(subgroups-{self.full}):
            k = self.n // H.bit_count()
            self.rows[k].extend(self.cosets(H))
            if H in self.reps:
                self.first[k].append(H)
        self.spec = tuple(sorted(self.rows))
        assert all(len(set(cosets)) == len(cosets) for cosets in self.rows.values())

    def derived_size(self):
        # A commutator subgroup is generated by conjugates of commutators
        # of generators. Check the abelian quotient on all pairs as well.
        A = self.full
        while True:
            letters = []
            H = 1
            for x in bits(A):
                if not H & self.flag[x]:
                    letters.append(x)
                    H = self.span(letters, H)
            assert H == A
            basic = {self.table[self.conj[s][t]][self.inv[t]]
                     for s, t in combinations(letters, 2)}
            K = self.span({self.conj[x][b] for x in bits(A) for b in basic})
            assert K in self.normal and K & A == K
            assert all(K & self.flag[self.table[self.conj[x][y]][self.inv[y]]]
                       for x in bits(A) for y in bits(A))
            if A == K:
                return K.bit_count()
            A = K

    def local(self, check_six=False):
        for H in self.reps:
            for K in self.subgroups:
                if gcd(self.n//H.bit_count(), self.n//K.bit_count()) == 1:
                    assert (H & K).bit_count()*self.n == H.bit_count()*K.bit_count()
        for N in self.normal:
            n = N.bit_count()
            fibers = tuple(self.cosets(N))
            for H in self.subgroups:
                K = H & N
                assert K in self.subgroups
                a = K.bit_count()
                h = len(fibers)//(H.bit_count()//a)
                assert h*(n//a) == self.n//H.bit_count()
                assert [n0 for F in fibers if (n0 := (F & H).bit_count())] == [a]*(H.bit_count()//a)
        p = max(factors(self.n))
        F = self.span([x for x, k in enumerate(self.order) if primary(k, p) == k])
        assert F in self.normal and self.n//F.bit_count() % p
        sizes = {H:F.bit_count()//H.bit_count() for H in self.subgroups if H & F == H != F}
        assert min(sizes.values()) >= p
        if p == 5:
            assert 8 not in sizes.values()
        if check_six:
            assert p == 7
            assert all(m % p == 0 or any(m % q**order_mod(q, p) == 0 for q in factors(m))
                       for m in sizes.values())
        for H, m in sizes.items():
            if m == p+1:
                for K, k in sizes.items():
                    if k % p and k % (p+1):
                        assert (H & K).bit_count()*F.bit_count() == H.bit_count()*K.bit_count()
        return F.bit_count()


    def cover(self):
        # Split the sorted indices into two halves. Enumerate the left and
        # right arithmetic selections separately, then join by cardinality.
        split = len(self.spec)//2
        n = self.n

        def half(indices):
            def extend(i, mass, chosen, ok):
                yield mass, chosen, ok
                for j in range(i, len(indices)):
                    d = indices[j]
                    if n//d+mass <= n and all(gcd(d, e) != 1 for e in chosen):
                        allowed = ok & compatible[d]
                        yield from extend(j+1, mass+n//d, chosen+(d,), allowed)
            yield from extend(0, 0, (), (1 << len(self.spec))-1)
        pos = {e:i for i, e in enumerate(self.spec)}
        compatible = {d:pack(i for i, e in enumerate(self.spec) if gcd(d, e) != 1)
                      for d in self.spec}
        tails = defaultdict(list)
        for t, D, _ in half(self.spec[split:]):
            tails[n-t].append((D, pack(pos[e] for e in D)))
        lists = []
        for t, D, ok in half(self.spec[:split]):
            for E, need in tails[t]:
                if need & ok == need:
                    lists.append(D+E)
        assert len(lists) == len(set(lists))
        assert all(sum(n//i for i in D) == n and all(gcd(i, j) > 1 for i, j in combinations(D, 2))
                   for D in lists)
        # Work with the surviving lists themselves. At the root we may take
        # one subgroup per conjugacy class. No such restriction is made later.
        nodes = 0

        def fits(free, options):
            nonlocal nodes
            nodes += 1
            if not free:
                return () in options
            branch = defaultdict(set)
            for D in options:
                assert D
                branch[D[0]].add(D[1:])
            for d, tails_here in branch.items():
                rows = self.first[d] if free == self.full else self.rows[d]
                for C in rows:
                    if C & free != C:
                        continue
                    rem = free ^ C
                    possible = {e:any((k & rem) == k for k in self.rows[e])
                                for e in {x for D in tails_here for x in D}}
                    D = [t for t in tails_here if all(possible[e] for e in t)]
                    if D and fits(rem, D):
                        return True
            return False
        assert not fits(self.full, lists)
        return len(lists), nodes


def cost_bounds(group):
    # Cross-check the antichain recursion against filtering all subsets.
    D = (1,)+group.spec
    ac = list(antichains(D))
    assert len(set(ac)) == len(ac)
    assert set(ac) == {T for T in subsets(D) if all(b % a for a, b in combinations(T, 2))}
    cyclic = {d:pack(range(0, group.n, d)) for d in D}
    ratios = []
    for T in ac:
        if not T:
            continue
        union = 0
        for d in T:
            union |= cyclic[d]
        comp = union.bit_count()
        assert comp == group.n*density(T)
        sizes = tuple(group.n//d for d in T)
        bound = max(sum(V)-sum(gcd(i, j) for i, j in combinations(V, 2)) for V in subsets(sizes))
        assert bound > 0
        ratios.append(R(comp, bound))
    return max(ratios), len(ac)


# Independent transcription of the target spectra in R1, lines 281-297.
CASES = (
    ("A5", 60, 59, 60, 60, 0, "5 6 10 12 15 20 30 60"),
    ("A6", 360, 501, 360, 360, 0, "6 10 15 20 30 36 40 45 60 72 90 120 180 360"),
    ("A5xC2", 120, 164, 60, 60, 2, "2 5 6 10 12 15 20 24 30 40 60 120"),
    ("SL2(5)", 120, 76, 120, 120, 0, "5 6 10 12 15 20 24 30 40 60 120"),
    ("A5xC3", 180, 148, 60, 60, 0, "3 5 6 10 12 15 18 20 30 36 45 60 90 180"),
    ("A5xC4", 240, 269, 60, 60, 65, "2 4 5 6 10 12 15 20 24 30 40 48 60 80 120 240"),
    ("S5xC2", 240, 535, 60, 60, 65, "2 4 5 6 10 12 15 20 24 30 40 48 60 80 120 240"),
    ("A5xS3", 360, 628, 60, 60, 124, "2 3 5 6 10 12 15 18 20 24 30 36 40 45 60 72 90 120 180 360"),
    ("SL2(7)", 336, 224, 336, 336, 0, "7 8 14 16 21 24 28 42 48 56 84 112 168 336"),
    ("PSL2(7)xC2", 336, 547, 168, 168, 0, "2 7 8 14 16 21 24 28 42 48 56 84 112 168 336"),
    ("A5xC7", 420, 118, 60, 7, 0, "5 6 7 10 12 15 20 30 35 42 60 70 84 105 140 210 420"),
    ("8:7", 56, 25, 1, 56, 0, "7 8 14 28 56"),
    ("A5xC12", 720, 628, 60, 60, 6125,
     "2 3 4 5 6 10 12 15 18 20 24 30 36 40 45 48 60 72 80 90 120 144 180 240 360 720"),
    ("16:A5", 960, 1708, 960, 960, 0, "5 6 10 12 15 16 20 30 40 60 80 96 120 160 192 240 320 480 960"),
    ("A6xC2", 720, 1523, 360, 360, 146, "2 6 10 12 15 20 30 36 40 45 60 72 80 90 120 144 180 240 360 720"),
)


def examples():
    A = symmetric(5)
    B = symmetric(6)
    yield A
    yield B
    yield direct(A, cyclic(2))
    yield matrices(5)
    yield direct(A, cyclic(3))
    yield direct(A, cyclic(4))
    yield direct(symmetric(5, False), cyclic(2))
    yield direct(A, symmetric(3, False))
    yield matrices(7)
    yield direct(matrices(7, True), cyclic(2))
    yield direct(A, cyclic(7))
    yield affine(7)
    yield direct(A, cyclic(12))
    yield affine(5)
    yield direct(B, cyclic(2))


def group_tests():
    saved = {}
    assert len(CASES) == len(set(row[0] for row in CASES)) == 15
    for row, matrix in zip(CASES, examples(), strict=True):
        name, n, k, derived, f, num, spectrum = row
        L = FiniteGroup(matrix)
        L.lattice()
        assert (L.n, len(L.subgroups), L.spec) == (n, k, tuple(map(int, spectrum.split()))), name
        assert L.derived_size() == derived and L.local(name in ('8:7', 'A5xC7')) == f
        count, nodes = L.cover()
        assert count == num
        if name in ('A5', 'A6'):
            assert len(L.normal) == 2
            bound, count_ac = cost_bounds(L)
            assert bound == (R(8, 7) if n == 60 else R(6, 5))
            print(name, "antichains incl. empty", count_ac, "Bonferroni ratio", bound)
        else:
            assert len(L.normal) > 2
        if name in ('A5', 'A6', 'A5xC2', '8:7', 'A5xC7'):
            saved[name] = L
        print(name, k, "subgroups,", count, "arithmetic lists,", nodes, "cover nodes, no DICP")
    return saved



def support_mask(d, ps):
    return sum(1 << i for i, p in enumerate(ps) if d % p == 0)


def best_compatible(weights):
    # All weights are nonnegative. Collapse equal prime supports.
    @cache
    def best(D):
        if not D:
            return R()
        k = D[0]
        return max(best(D[1:]), weights[k]+best(tuple(t for t in D[1:] if t & k)))
    return best(tuple(sorted(weights)))


def mass_support(ds, ps):
    z = defaultdict(R)
    for d in set(ds):
        assert d > 1 and set(factors(d)) <= set(ps)
        z[support_mask(d, ps)] += R(1, d)
    return z


def products(saved):
    for name, other, expected in (
        ('A5', '8:7', R(733, 840)), ('A6', '8:7', R(4343, 5040)),
        ('A5', None, R(1178, 2265)), ('A6', None, R(418, 755))
    ):
        A = saved[name]
        extra = (151,) if other is None else saved[other].spec
        D = {x*y for x in (1,)+A.spec for y in (1,)+extra}-{1}
        n = A.n*max(extra)
        assert all(n % d == 0 for d in D)
        b = best_compatible(mass_support(D, tuple(factors(n))))
        assert b == expected < 1
        print(name, "x", other or "C151", len(D), "proper indices, maximum", b)


def controls(saved):
    a, b, aff, lift = (saved[name] for name in ('A5', 'A5xC2', '8:7', 'A5xC7'))
    triple = tuple(pack(U) for U in ((0, 3), (0, 19, 37), (3, 23, 29, 37, 57)))
    comparison = (30, 20, 12)
    union = 0
    pull = 0
    for C, d in zip(triple, comparison, strict=True):
        assert C in a.rows[d]
        U = pack(x*7+y for x in bits(C) for y in range(7))
        assert U in lift.rows[d]
        union |= C
        pull |= U
    assert union.bit_count() == 7 and pull.bit_count() == 49
    assert density(comparison)*a.n == 8 and density(comparison)*lift.n == 56
    assert 6 in a.spec and all(6 % q**order_mod(q, 5) for q in (2, 3))
    assert any(not x & y for x in aff.rows[8] for y in aff.rows[14])
    assert all(x & y for x in aff.rows[8] for y in aff.rows[7])
    # Genuine simultaneous 6,10,15 in A5.
    X = a.first[6][0]
    assert any(not X & Y and not (X | Y) & Z for Y in a.rows[10] for Z in a.rows[15])

    # Split four cosets over C2. Check both subgroups and pieces.
    A5 = pack(range(0, 120, 2))
    C2 = pack((0, 1))
    assert A5 in b.normal and C2 in b.normal
    cosets = sorted(a.cosets(a.first[5][0]), key=lambda C: -(C & 1))
    parts = [pack(2*x+t for x in bits(C) for t in parity)
             for i, C in enumerate(cosets)
             for parity in ([(0, 1)] if i == 0 else [(0,), (1,)])]
    seen = 0
    projections = []
    locals_ = []
    for i, C in enumerate(parts):
        assert C in b.rows[5 if not i else 10] and not seen & C
        seen |= C
        K = b.image(b.table[b.inv[next(bits(C))]], C)
        assert K in b.subgroups and ((K & C2) == C2) == (i == 0)
        projections.append(pack(x//2 for x in bits(C)))
        locals_.append(A5.bit_count()//(K & A5).bit_count())
    assert seen == b.full and locals_ == [5]*9
    assert projections == cosets[:1]+[x for x in cosets[1:] for _ in range(2)]
    assert (parts[0] & A5).bit_count() == (parts[1] & A5).bit_count() == 12

    # Fixed cosets on a nonabelian 7'-group. Each coset of H x W is a product.
    V, = [H for H in aff.normal if H.bit_count() == 8]
    s = aff.order.index(7)
    alpha = aff.conj[s]
    fixed = pack(x for x in bits(V) if alpha[x] == x)
    assert aff.image(alpha, V) == V and fixed == 1
    trials = 0
    for H in a.subgroups:
        for W in (1, V):
            cells = [(B, C) for B in a.cosets(H) for C in aff.cosets(W, V)]
            fixed_cells = [(B, C) for B, C in cells if aff.image(alpha, C) == C]
            assert all(C & fixed for _, C in fixed_cells)
            m, t = len(cells), len(fixed_cells)
            assert m == t*(8 if W == 1 else 1)
            for q in (2, 3, 5):
                u, v = primary(m, q), primary(t, q)
                assert u >= v and u % 7 == v % 7
            trials += 1
    assert trials == 118
    print("Lifts, mixed partition, action, disjoint pairs, negative controls passed")


def elementary_permutations():
    # Entire set of pairs, all 5! orderings on a labeled support (including
    # rotations), and all choices of the other points on eight labels.
    for pair in combinations(range(5), 2):
        bad = {k for k in range(5) if {(x+k) % 5 for x in pair} & set(pair)}
        u, v = pair
        assert bad == {0, (v-u) % 5, (u-v) % 5} and len(bad) == 3
        B = set(pair) | {5, 6, 7}
        for k in set(range(5))-bad:
            assert B & ({(x+k) % 5 for x in pair} | {5, 6, 7}) == {5, 6, 7}
    # Normalize the first support and cycle by conjugation. Exhaust all
    # second supports meeting it in three and every 5-cycle on them.
    A = set(range(5))
    a = cycle(8, tuple(range(5)))
    checked = 0
    for core in combinations(range(5), 3):
        for other in combinations((5, 6, 7), 2):
            B = core+other
            for tail in permutations(B[1:]):
                b = cycle(8, B[:1]+tail)
                seen = {core[0]}
                todo = list(seen)
                for x in todo:
                    for y in (a[x], b[x]):
                        if y not in seen:
                            seen.add(y)
                            todo.append(y)
                assert len(seen) == 7 and seen == A | set(B)
                checked += 1
    assert checked == 720 and R(25, 8) < 4
    for i, j, k in permutations(range(9), 3):
        stem = (i,)+tuple(x for x in range(9) if x not in (i, j, k))[:5]
        a = cycle(9, stem+(k,))
        b = cycle(9, tuple(reversed(stem+(j,))))
        assert compose(a, b) == cycle(9, (i, j, k))
    for i, j, k, h in permutations(range(9), 4):
        assert compose(cycle(9, (i, k, j)), cycle(9, (i, k, h))) == compose(
            cycle(9, (i, j)), cycle(9, (k, h)))
    assert set(factors(factorial(9)//2)) == {2, 3, 5, 7}
    assert all(9 % q**order_mod(q, 7) for q in (2, 3, 5))
    print("5-cycle shifts, 720 normalized support pairs and A9 identities passed")



def nesting():
    short = (1, 2, 3, 4, 6, 9, 12, 18, 24, 36)
    S = (1,)+tuple(map(int, CASES[0][-1].split()))
    for D, ps, count in [(S, (2, 3, 5), 7323), (short, (2, 3), 1636)]:
        T = list(antichains(D))
        assert set(T) == {X for X in subsets(D) if all(j % i for i, j in combinations(X, 2))}
        # Build from outer to inner and evaluate each exact arithmetic union.
        inside = {X:[Y for Y in T if subsumed(Y, X)] for X in T}

        def walk(A, j, vals=(), cap=R(), coeff=R(1)):
            if j == len(ps):
                assert density(vals+A) <= cap+coeff*density(A)
                return 1
            q = ps[j]
            B = tuple(q*x for x in A)
            return sum(walk(Y, j+1, vals+B, cap+coeff*density(A)/q, coeff*R(q-1, q))
                       for Y in inside[A])
        assert sum(walk(A, 0) for A in T) == count
        if D == short:
            for B in T:
                mix = [k*d for k in (12, 18) for d in B]
                assert density(mix) <= density(B)/9
                for E in inside[B]:
                    for k, q, bound in [(16, 3, R(1, 8)), (8, 3, R(1, 4)), (9, 2, R(1, 6))]:
                        assert 3*(R(1, k)-R(1, k*q)) == bound
                        pure = [k*d for d in E]
                        assert subsumed([q*t for t in pure], mix)
                        assert 3*(density(mix+pure)-density(mix)) <= bound*density(E)
    assert R(3, 6)+R(1, 2) == 1 and R(2, 16) < R(1, 6) == R(3, 18)
    assert R(2, 6)+R(2, 6)+R(1, 4) == R(5, 12)+R(1, 4)+R(1, 4) == R(11, 12)
    print("Nested sequences 7323, 1636 and pure/mixed overlaps passed")


def antichain_box():
    t = (R(71, 100), R(58, 100), R(45, 100))
    box = {2**(i+1)*3**(j+1)*5**(k+1):(i, j, k) for i, j, k in product(range(-1, 2), repeat=3)}
    wt = {d:prod(x**abs(y) for x, y in zip(t, z)) for d, z in box.items()}
    center = sum(wt[d] for d, z in box.items() if not sum(z))
    T = list(antichains(tuple(box)))
    assert len(set(T)) == len(T) == 980
    assert max(sum(wt[d] for d in D) for D in T) == center
    # Extra boundary tests of the common-quantile proof with asymmetric boxes.
    for lengths in [(0, 0), (0, 3), (2, 0), (1, 2, 3), (3, 2, 1)]:
        a = {0:R(1)}
        for m, r in zip(lengths, t):
            b = {i:r**abs(i) for i in range(-m, m+1)}
            c = defaultdict(R)
            for i, j in product(a, b):
                c[i+j] += a[i]*b[j]
            ranks = range(min(c), max(c)+1)
            assert all(c[s] == c[-s] for s in ranks)
            assert all(c[s]**2 >= c.get(s-1, 0)*c.get(s+1, 0) for s in ranks)
            def cdf(s, h):
                return sum(z*b.get(s-i, 0) for i, z in a.items() if i <= h)/c[s]
            for s in ranks[:-1]:
                for h in range(min(a)-2, max(a)+3):
                    assert cdf(s, h-1) <= cdf(s+1, h) <= cdf(s, h)
            a = dict(c)
    print("980 box antichains and endpoint CDF checks passed")


def sqrt_low(n, scale=10**4):
    k = isqrt(n*scale*scale)
    assert k*k <= n*scale*scale < (k+1)**2
    return R(k, scale)


def small_smooth(S, threshold):
    values = {1}
    for q in S:
        new = set()
        for v in values:
            while v < threshold:
                new.add(v)
                v *= q
        values = new
    return values


def tail(S, p):
    return geometric(S)*R(p, p-1)-sum(R(1, m) for m in small_smooth(S, p))


def block_tail(S, p):
    # Uniform for coordinatewise enlarged prime bases. Split at the first
    # suffix whose product reaches the threshold, including the empty suffix.
    total = geometric(S)/(p-1)
    for i in range(len(S)):
        total += geometric(S[:i+1])*len(small_smooth(S[i+1:], p))/p
    return total


def kernel3(S, scale=10**4):
    a, b, d = (1/(sqrt_low(q*r, scale)-1) for q, r in combinations(S, 2))
    return 1+2*(a+b+d+a*b+a*d+b*d)


def old_numeric():
    for S, cap, target, uniform in (
        ((2, 3, 5), 5442, R(237017, 1296000), False),
        ((2, 3, 7), 4760, R(2046277, 12700800), False),
        ((2, 3, 11), 4123, R(16811, 75500), True),
        ((2, 5, 7), 3736, R(9847, 54360), True)
    ):
        assert small_smooth(S, 151) == {i for i in range(1, 151) if set(factors(i)) <= set(S)}
        t = block_tail(S, 151) if uniform else tail(S, 151)
        assert t == target and kernel3(S) < R(cap, 1000) and R(cap, 1000)*t < 1

    assert [order_mod(q, 7) for q in (2, 3, 5)] == [3, 6, 6]
    P = geometric((2, 3, 5))
    values = []
    for k in range(4):
        x, t, a = [int(i < k) for i in range(3)]
        A = (R(1, 2)+R(x, 6)+R(t, 15)+R(4*a, 15))/6
        B = (R(1-a, 5)+R(4*(1-t), 15)+R(8*(1-x), 15))/8
        values.append(P*(A+B))
    assert values == [R(25, 32), R(61, 96), R(53, 96), R(5, 8)]
    assert R(6, 5)*(max(values)+P*(R(1, 3**6)+R(1, 5**6))) < 1
    ps = prime_list(999)
    assert len(ps) == 168
    vals = {}
    for i, p in enumerate(ps):
        if p >= 11:
            ds = [min(order_mod(q, p), 10) for q in ps[:i]]
            assert min(ds) >= 3
            vals[p] = geometric(ps[:i])*(R(1, p-1)+sum(R(1, q**e) for q, e in zip(ps, ds)))
    assert max(vals.values()) < R(3, 5) and max(vals, key=vals.get) == 13
    assert geometric(prime_list(99))**2 < 99
    assert R(11, 10)**2/2 == R(121, 200)
    assert (R(11, 10)+R(121, 200))**2 < 10*R(3, 5)**2
    assert R(8, 7)**3 < R(5, 3) and R(6, 5)**2 < R(5, 3)
    print("R1 kernel/tails, vertices", *values, "and 11..999 peak at 13 passed")



def degree_checks():
    degrees = (16, 18, 20)
    for n in degrees:
        assert (n-1)//7 == 2 and n//3 < 7
        for k in range(7, (n+1)//2):
            for lam, mu in product(range(k), range(1, k+1)):
                if (n-k-1)*mu == k*(k-lam-1):
                    D = (lam-mu)**2+4*(k-mu)
                    assert D > 0
                    a = 2*k+(n-1)*(lam-mu)
                    assert all(a*a != (2*f-n+1)**2*D for f in range(n))
    possible = []
    for n, m in permutations(degrees, 2):
        t = m//2
        assert all(n % comb(t, j) for j in range(1, t-7+1))
        g = gcd(n, m)
        for u in range(1, g//2+1):
            a, b = n*u//g, m*u//g
            if b*(a-1) % (n-1) == 0:
                possible.append((n, m, a, b))
    assert possible == [(16, 20, 4, 5)] and 5*(4-1) == 15
    for s, t in combinations((8, 9, 10), 2):
        assert s < t and t-7 >= 2 and 2*(14-s) > s
        assert all(s % r for r in range(14-s, s))
    for s in (8, 9):
        assert 25*(s-1) % (2*s-1) and 50 % s and gcd(2*s, 50) == 2
        assert [i for i in range(7, 51) if not 50 % i and not (2**s*factorial(s)) % i] == [10]
    print("Suborbits, incidences, matching matrices and 16/50 section degrees passed")


def tail_classes(ps, threshold, forbidden=()):
    weights = {k:R(1, prod(q-1 for j, q in enumerate(ps) if k >> j & 1))
               for k in range(1, 1 << len(ps))}
    H = (small_smooth(ps, threshold)-{1}) | set(forbidden)
    for d in H:
        assert d > 1 and set(factors(d)) <= set(ps)
        weights[support_mask(d, ps)] -= R(1, d)
    assert min(weights.values()) >= 0
    return weights


def seven():
    ps = (2, 3, 5, 7)
    P = geometric(ps[:-1])
    limit = R(25, 32)
    assert P/6 == R(5, 8)
    assert geometric(ps)*density((8, 14)) == limit
    assert geometric(ps)*density((9, 21)) == R(5, 8)
    assert geometric(ps)*density((10, 45, 14, 35)) == R(19, 24)
    assert R(19, 24)-R(1, 14) < limit
    assert geometric(ps)*density((10, 14, 35)) == R(3, 4)
    assert [m for m in range(7, 14) if set(factors(m)) <= set(ps)] == [7, 8, 9, 10, 12]
    assert 7 < 11 <= 12 < 14 and 11 in prime_list(12)
    assert [minimal(comb(n, k) for k in range(1, n-7+1)) for n in (8, 9, 10)] == [
        (8,), (9,), (10, 45)]
    assert [b for b in range(8, 12) if set(factors(b)) <= set(ps[:-1])] == [8, 9, 10]
    assert (P-1)/6+P/12 < limit
    assert (P-1)/6+(P-1)/9 < limit
    assert (P-1)/6+P/8-R(1, 4) < limit
    assert P/12+(P-1)/8 < limit
    results = []
    for omit, expected in [((16, 18), R(487, 630)), ((16, 20), R(109, 140)),
                           ((18, 20, 50), R(19291, 25200))]:
        W = tail_classes(ps, 15, omit)
        val = best_compatible(W)
        assert val == expected < limit
        # Independent scan of all 2^15 choices, including nonmaximal families.
        assert val == max(sum(W[k] for k in U) for U in subsets(tuple(W))
                          if all(i & j for i, j in combinations(U, 2)))
        results.append(val)
    assert best_compatible(tail_classes(ps, 7)) == R(61, 48)
    assert best_compatible(tail_classes(ps, 14)) == R(77, 80)
    print("Prime 7, three residual bounds", *results, "peak", limit)



def exponent(n, q):
    j = 0
    while n % q == 0:
        n //= q
        j += 1
    return j


def encode(n, changes):
    # A change (c,r) adds v_c to v_r, retaining the c coordinate of base c/r.
    return n*prod(r**exponent(n, c) for c, r in changes)


def value(m, changes):
    return R(m, prod(r**exponent(m, c) for c, r in changes))


@cache
def modified_density(encoded, changes):
    if not encoded:
        return R(0)
    d, rest = encoded[0], encoded[1:]
    return (1/value(d, changes)+modified_density(rest, changes)
            - modified_density(minimal(lcm(d, e) for e in rest), changes))


def delta(D, changes):
    return modified_density(minimal(encode(d, changes) for d in D), changes)


FOUR = (2, 3, 5, 7)
CHANGE_5 = ((5, 2),)


def seven_cost(D):
    return geometric(FOUR)*delta(D, CHANGE_5)


def support_maximal():
    # Directly enumerate all maximal intersecting classes rather than assume
    # their size. Each nonempty family extends to at least one of these.
    all_masks = tuple(range(1, 16))
    return [A for A in subsets(all_masks)
            if all(a & b for a, b in combinations(A, 2))
            and all(a in A or any(not a & b for b in A) for a in all_masks)]


@cache
def choices(floor, omissions=()):
    # Minimal values within each *exact* support class. A nonsquarefree
    # minimum is at most 7 times the largest deleted value.
    cap = max(prod(FOUR), 7*max((floor-1,)+omissions))
    D = {x for x in small_smooth(FOUR, cap+1) if x >= floor and x not in omissions}
    return tuple((d, support_mask(d, FOUR)) for d in sorted(D)
                 if all(d % (q*q) or d//q not in D for q in FOUR))


def marked_extra(allowed):
    # Return the worst extra cost minus 3/8 of the guaranteed marked mass.
    cutoff = 100
    tail = (geometric(FOUR)-sum(R(1, i) for i in small_smooth(FOUR, cutoff+1)))/14
    assert 0 < tail < R(29, 1000)
    best = (tail, 0)
    for t in sorted(small_smooth(FOUR, cutoff+1)):
        if support_mask(7*t, FOUR) not in allowed:
            continue
        H = [d for d, j in choices(7*t) if j in allowed and not d % 7]
        assert 7*t in H
        best = max(best, (seven_cost(H)/2 - R(3, 8*t), t))
    return best


def marked_fibers():
    P = geometric(FOUR[:-1])
    limit = R(3, 4)
    solutions = [a for a in product(range(14), repeat=4) if sum(a) == 13
                 and sum(i*x for i, x in enumerate(a)) == 24
                 and sum(comb(i, 2)*x for i, x in enumerate(a)) == 12]
    assert solutions == [(0, 3, 9, 1), (1, 0, 12, 0)]
    assert 7*3 % 8 != 0 and 7*comb(3, 2) == comb(7, 2)
    all_masks = tuple(range(1, 16))
    even_masks = tuple(j for j in all_masks if j & 1)
    all_bound, z = marked_extra(all_masks)
    even_bound, y = marked_extra(even_masks)
    assert (all_bound, z) == (R(263, 3360), 5)
    assert (even_bound, y) == (R(263, 6720), 10)
    assert seven_cost((8, 14)) == R(25, 32)
    assert seven_cost((14,)) == R(5, 16)
    assert seven_cost((8, 14))+seven_cost((14,))/2-R(3, 16) == limit
    assert seven_cost((8, 28, 42, 70, 98)) == R(155, 224)
    assert R(155, 224)+even_bound < limit
    assert seven_cost((9, 21)) == seven_cost((7,)) == R(5, 8)
    assert R(5, 8)+all_bound < limit
    assert (comb(10, 4), comb(10, 4)//5) == (210, 42)
    assert seven_cost((10, 45, 42)) == R(9, 16)
    assert R(9, 16)+all_bound < limit
    assert max((P-1)/8, P/16)+seven_cost((14, 35))+all_bound < limit
    assert max((P-1)/12, P/18)+seven_cost((14, 21, 35))+all_bound < limit
    sup = support_maximal()
    assert len(sup) == 12
    boosts = {X:marked_extra(X)[0] for X in sup}
    answers = []
    for omit, expected in [((16, 18), R(7247, 10080)), ((16, 20, 50), R(1003, 1344)),
                           ((18, 20), R(14683, 20160))]:
        val = max(seven_cost([d for d, j in choices(15, omit) if j in X])+boosts[X] for X in sup)
        assert val == expected < limit
        answers.append(val)
    # Negative control: omitting the 18/50 exclusion misses the target.
    assert max(seven_cost([d for d, j in choices(15, (16, 20)) if j in X])
               + boosts[X] for X in sup) == R(841, 1120) > limit
    print("Marked 7-fibers, residual maxima", *answers, "hard case equality", limit)


def larger_local(S, p):
    P = geometric(S)
    ps = S+(p,)
    nxt = min(q for q in prime_list(2*p) if q > p)
    # p, 2p if p' locals also present, and no small index.
    best = max(P/(p-1), (P-1)/(p-1)+max((P-1)/(p+1), P/(2*p+1)),
               best_compatible(tail_classes(ps, 2*p+1)))
    for m in small_smooth(S, nxt):
        if m > p:
            ds = [comb(m, i) for i in range(1, m-p+1)]
            feasible = [d for d in ds if set(factors(d)) <= set(S)]
            best = max(best, P*(density(feasible)+density(tuple(factors(m)))/(p-1)))
    return best


def larger_four():
    vals = []
    for p in prime_list(52):
        if p >= 11:
            z = max(larger_local(S, p) for S in combinations(prime_list(p-1), 3))
            assert z <= R(5, 8)
            vals.append((z, p))
    assert len(vals) == 11 and max(vals) == (R(2471, 3960), 11)
    assert block_tail((2, 3, 5), 53) == R(6775, 11024) < R(5, 8)
    print("Prime 11 and above, local bound 5/8 passed")



# Projective permutation models for the other six simple groups.
# Points in a permutation are bytes. Multiplication is function composition.
from array import array


def projective_line(q):
    if q == 8:
        # F2[x]/(x^3+x+1). The cubic has neither binary root.
        def mul(x, y):
            a = 0
            while x:
                if x & 1:
                    a ^= y
                x >>= 1
                y = (y << 1) ^ (11 if y & 4 else 0)
            return a

        def add(x, y):
            return x ^ y

        def det(a, b, c, d):
            return mul(a, d) ^ mul(b, c)
    elif q == 9:
        def mul(x, y):
            a, b = x % 3, x//3
            c, d = y % 3, y//3
            return (a*c-b*d) % 3+3*((a*d+b*c) % 3)

        def add(x, y):
            return (x+y) % 3+3*((x//3+y//3) % 3)

        def det(a, b, c, d):
            return add(mul(a, d), mul(2, mul(b, c)))
    else:
        assert q in (5, 7, 17)

        def mul(x, y):
            return x*y % q

        def add(x, y):
            return (x+y) % q

        def det(a, b, c, d):
            return (a*d-b*c) % q

    inv = [0]+[next(y for y in range(1, q) if mul(x, y) == 1) for x in range(1, q)]

    def point(a, b):
        return mul(a, inv[b]) if b else q

    L = []
    for a, b, c, d in product(range(q), repeat=4):
        if det(a, b, c, d) != 1:
            continue
        row = [point(add(mul(a, x), b), add(mul(c, x), d)) for x in range(q)]
        L.append(bytes(row+[point(a, c)]))
    assert len(L) == (q*q-1)*q and set(Counter(L).values()) == {gcd(2, q-1)}
    return sorted(set(L))


def projective_plane():
    V = list(product(range(3), repeat=3))[1:]

    def line(X):
        return min(X, tuple(-a % 3 for a in X))

    P = sorted({line(x) for x in V})
    index = {x:i for i, x in enumerate(P)}

    def det(X, Y, Z):
        a, b, c = X
        d, e, f = Y
        g, h, i = Z
        return (a*(e*i-h*f)-b*(d*i-g*f)+c*(d*h-g*e)) % 3

    L = []
    for A in product(V, repeat=3):
        if det(*A) == 1:
            L.append(bytes(index[line(tuple((a*x+b*y+c*z) % 3 for x, y, z in A))] for a, b, c in P))
    assert len(P) == 13 and len(L) == len(set(L)) == 5616
    return sorted(L)


def unitary3():
    # F9 as a+bi, i^2=-1, coded by a+3b.
    V = list(product(range(9), repeat=3))[1:]

    def add(x, y):
        return (x+y) % 3+3*((x//3+y//3) % 3)

    def mul(x, y):
        a, b = x % 3, x//3
        c, d = y % 3, y//3
        return (a*c-b*d) % 3+3*((a*d+b*c) % 3)

    M = [[mul(x, y) for y in range(9)] for x in range(9)]
    plus = [[add(x, y) for y in range(9)] for x in range(9)]
    bar = [M[M[x][x]][x] for x in range(9)]
    norm1 = [x for x in range(9) if M[bar[x]][x] == 1]

    def proj(v, scalars):
        return min(tuple(M[s][x] for x in v) for s in scalars)

    def dot(X, Y):
        a, b, c = X
        d, e, f = Y
        return plus[M[bar[a]][d]][plus[M[bar[b]][e]][M[bar[c]][f]]]

    units = [v for v in V if dot(v, v) == 1]
    pts = sorted({proj(v, range(1, 9)) for v in V if dot(v, v) == 0})
    rev = {tuple(M[s][x] for x in v):i for i, v in enumerate(pts) for s in range(1, 9)}
    assert len(pts) == 28 and len(norm1) == 4
    L = []
    for A in units:
        if proj(A, norm1) != A:
            continue
        perp = [B for B in units if not dot(A, B)]
        for B, C in product(perp, repeat=2):
            if dot(B, C):
                continue
            rows = tuple(zip(A, B, C))
            L.append(bytes(rev[tuple(plus[M[a][x]][plus[M[b][y]][M[c][z]]]
                                     for x, y, z in rows)] for a, b, c in pts))
    assert len(L) == len(set(L)) == 6048
    return sorted(L)


def unitary4():
    # F4 as a+bw, w^2=w+1, coded by a+2b. Pack four coordinates into a byte.
    mul = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))

    def mult(a, x):
        return sum(mul[a][(x >> j) & 3] << j for j in (0, 2, 4, 6))

    M = [[mult(a, x) for x in range(256)] for a in range(4)]

    def dot(x, y):
        z = 0
        for _ in range(4):
            z ^= mul[mul[x & 3][x & 3]][y & 3]
            x >>= 2
            y >>= 2
        return z

    D = [[dot(x, y) for y in range(256)] for x in range(256)]
    norm = [min(M[i][x] for i in (1, 2, 3)) for x in range(256)]
    units = [x for x in range(256) if D[x][x] == 1]
    pts = [x for x in range(1, 256) if norm[x] == x and not D[x][x]]
    assert len(pts) == 45
    idx = {x:i for i, x in enumerate(pts)}
    ids = [idx.get(norm[x]) for x in range(256)]
    vect = [(x & 3, (x >> 2) & 3, (x >> 4) & 3, x >> 6) for x in pts]
    perms = []
    cols = list(zip(*M))
    for a in units:
        if norm[a] != a:
            continue
        A = cols[a]
        L = [b for b in units if not D[a][b]]
        for b in L:
            B = cols[b]
            K = [x for x in L if not D[b][x]]
            for c in K:
                C = cols[c]
                for d in K:
                    if not D[c][d]:
                        F = cols[d]
                        perms.append(bytes(ids[A[i] ^ B[j] ^ C[k] ^ F[l]] for i, j, k, l in vect))
    assert len(perms) == len(set(perms)) == 25920
    return sorted(perms)



class PermutationModel:
    """Large model, checked by permutation composition instead of a square table."""
    def __init__(self, elems):
        self.E = E = elems
        self.n = n = len(E)
        degree = len(E[0])
        assert n < 65536 and degree <= 256
        assert E[0] == bytes(range(degree)) and all(sorted(x) == list(E[0]) for x in E)
        self.idx = idx = {x:i for i, x in enumerate(E)}
        assert len(idx) == n
        self.ext = X = [x+bytes(256-degree) for x in E]
        inv = []
        for x in elems:
            m = bytearray(degree)
            for i, j in enumerate(x):
                m[j] = i
            inv.append(idx[bytes(m)])
        self.inv = inv
        self.cj, self.lt = {}, {}
        gens, H = [], {0}
        while len(H) < n:
            x = next(i for i in range(n) if i not in H)
            gens.append(x)
            self.left(x)  # all left products must be in the model
            H = self.span(gens, H)
        self.gens = tuple(gens)
        self.conjgen = [self.conj(x) for x in gens]
        self.exps = []
        self.primes = tuple(factors(n))
        for x in range(n):
            t = E[x]
            j = 1
            while t != E[0]:
                t = t.translate(X[x])
                j += 1
                assert j <= n
            assert not n % j
            self.exps.append(j)
        self.check_simple()

    def mul(self, x, y):
        return self.idx[self.E[y].translate(self.ext[x])]

    def left(self, x):
        if x not in self.lt:
            a = self.ext[x]
            self.lt[x] = array('H', (self.idx[y.translate(a)] for y in self.E))
        return self.lt[x]

    def conj(self, x):
        if x not in self.cj:
            a, b = self.ext[x], self.E[self.inv[x]]
            self.cj[x] = array('H', (self.idx[b.translate(y).translate(a)] for y in self.ext))
        return self.cj[x]

    def span(self, gens, start=(0,), limit=None):
        E, X, idx = self.E, self.ext, self.idx
        H = set(start)
        L = list(H)
        rows = [X[g] for g in gens]
        for x in L:
            a = E[x]
            for b in rows:
                y = idx[a.translate(b)]
                if y not in H:
                    H.add(y)
                    L.append(y)
            if limit is not None and len(H) > limit:
                return None
        return frozenset(H)

    def check_simple(self):
        # The conjugates of *every* nonidentity element generate the full group.
        rest = set(range(1, self.n))
        while rest:
            cls = [rest.pop()]
            for x in cls:
                for r in self.conjgen:
                    y = r[x]
                    if y in rest:
                        cls.append(y)
                        rest.remove(y)
            H, letters = {0}, []
            for x in cls:
                if x not in H:
                    letters.append(x)
                    H = self.span(letters, H)
                    if len(H) == self.n:
                        break
            assert len(H) == self.n
        assert len(self.primes) == 3 or (self.n == 2520 and self.primes == FOUR)

    def conjugates(self, H):
        seen, queue = {H}, [H]
        for K in queue:
            for r in self.conjgen:
                Y = frozenset(map(r.__getitem__, K))
                if Y not in seen:
                    seen.add(Y)
                    queue.append(Y)
        return queue

    def normalizer(self, H, gens):
        if not gens:
            return range(self.n)
        E, X, idx, inv = self.E, self.ext, self.idx, self.inv
        gs = [X[g] for g in gens]
        return [i for i in range(self.n) if all(
            idx[E[inv[i]].translate(g).translate(X[i])] in H for g in gs)]

    def prime_extensions(self, H, normalizer, ps):
        todo = set(normalizer)-H
        mul = self.mul
        for x in normalizer:
            if x not in todo:
                continue
            todo.difference_update(mul(x, y) for y in H)
            y = x
            for j in range(2, max(ps)+1):
                y = mul(x, y)
                if y in H:
                    if j in ps:
                        U = set(H)
                        z = x
                        for _ in range(j-1):
                            U.update(mul(z, v) for v in H)
                            z = mul(z, x)
                        assert len(U) == j*len(H)
                        todo.difference_update(U)
                        yield frozenset(U), x
                    break
        assert not todo

    def lattice(self, p):
        # For A7 no proper subgroup has order divisible by both 5 and 7.
        specials = (p,) if isinstance(p,int) else p
        assert specials == self.primes[2:] and self.primes[:2] == (2,3)
        assert len(specials) == 1 or (self.n == 2520 and specials == (5,7))
        assert all(primary(self.n,u) == u for u in specials)
        self.by_size = defaultdict(list)
        self.representatives = defaultdict(list)
        keys = set()

        def register(H, gens):
            if H in keys:
                return False
            assert len(H) < self.n and H == self.span(gens)
            orbit = self.conjugates(H)
            self.representatives[len(H)].append(H)
            self.by_size[len(H)].extend(orbit)
            assert all(not self.n % a for a in (len(H), len(orbit)))
            assert keys.isdisjoint(orbit)
            keys.update(orbit)
            return True

        one = frozenset((0,))
        assert register(one, ())
        sol = [(one, ())]
        for H, gens in sol:
            N = self.normalizer(H, gens)
            for K, x in self.prime_extensions(H, N, (2, 3)):
                if register(K, gens+(x,)):
                    sol.append((K, gens+(x,)))

        # p-generated subgroups by adjoining Sylows up to N(H)-conjugacy.
        for p in specials:
            a = self.exps.index(p)
            P = self.span((a,))
            syl = self.conjugates(P)
            lookup = {x:i for i, T in enumerate(syl) for x in T if x}
            assert set(lookup) == {x for x, e in enumerate(self.exps) if e == p}
            cores = [(P, (a,))]
            assert register(P, (a,))
            m = 2
            while (factorial(m)//2) % self.n:
                m += 1
            limit = self.n//m
            for H, gens in cores:
                N = self.normalizer(H, gens)
                cand = set(range(len(syl)))
                while cand:
                    i = min(cand)
                    x = next(t for t in syl[i] if t)
                    for g in N:
                        cand.discard(lookup[self.mul(self.mul(g, x), self.inv[g])])
                    assert i not in cand
                    if x in H:
                        continue
                    K = self.span(gens+(x,), H, limit)
                    if K is not None and register(K, gens+(x,)):
                        cores.append((K, gens+(x,)))
            # Every remaining subgroup is a {2,3}-extension of its p-generated part.
            for H, gens in cores:
                normalizer = self.normalizer(H, gens)
                ext = [(H, gens)]
                for K, letters in ext:
                    if K == H:
                        N = normalizer
                    else:
                        N = [g for g in normalizer if all(
                             self.mul(self.mul(g, x), self.inv[g]) in K for x in letters)]
                    for L, x in self.prime_extensions(K, N, (2, 3)):
                        if register(L, letters+(x,)):
                            ext.append((L, letters+(x,)))
        self.sizes = tuple(sorted(self.by_size))
        assert len(keys) == sum(map(len, self.by_size.values()))
        self.counts = (len(keys), sum(map(len, self.representatives.values())))
        return self


def simple_models():
    for k in (5, 6):
        E = [bytes(x) for x in permutations(range(k)) if even(x)]
        yield 'A'+str(k), PermutationModel(E).lattice(5)
    for k, p in ((7, 7), (8, 7), (17, 17)):
        yield 'PSL2('+str(k)+')', PermutationModel(projective_line(k)).lattice(p)
    yield 'PSL3(3)', PermutationModel(projective_plane()).lattice(13)
    yield 'PSU3(3)', PermutationModel(unitary3()).lattice(7)
    yield 'PSU4(2)', PermutationModel(unitary4()).lattice(5)



# Arithmetic comparison for simple models. Work in subgroup *orders*.
# The special prime c has exponent one. Multiplying its coordinate by r
# in the integer representation implements the change of prime bases.
def charge(c):
    return 2 if c == 5 else 3


@cache
def order_volume(D, c):
    if not D:
        return 0
    x, tail = D[0], D[1:]
    return (x//(charge(c) if x % c == 0 else 1) + order_volume(tail, c)
            - order_volume(tuple(sorted({gcd(x, z) for z in tail})), c))


@cache
def comparison_size(S, c):
    return order_volume(tuple(sorted(x*(charge(c) if x % c == 0 else 1) for x in S)), c)


def order_families(group, c):
    labels = {a*(charge(c) if a % c == 0 else 1):a for a in group.sizes}
    assert len(labels) == len(group.sizes)
    return sorted((tuple(sorted(labels[d] for d in T)) for T in antichains(tuple(sorted(labels))) if T),
                  key=lambda S:(len(S), S))


@cache
def bonferroni(S):
    if not S:
        return 0
    return bonferroni(S[:-1])+S[-1]-sum(gcd(x, S[-1]) for x in S[:-1])


@cache
def best_bonferroni(S):
    return max([bonferroni(S)]+[best_bonferroni(S[:i]+S[i+1:]) for i in range(len(S))])


def pair_capacities(G):
    # Either one subgroup may be conjugated to a representative.
    caps = {}
    for a, b in combinations(G.sizes, 2):
        bound = gcd(a, b)
        if bound == 1 or b % a == 0:
            continue
        i, j = sorted((a, b), key=lambda x:len(G.by_size[x])//len(G.representatives[x]))
        v = 0
        for H in G.representatives[j]:
            for K in G.by_size[i]:
                v = max(v, len(H & K))
                if v == bound:
                    break
            if v == bound:
                break
        if v < bound:
            caps[a, b] = v
    return caps


def count_bitslices(rows):
    # Bit column k accumulates a binary count for subgroup k.
    acc = []
    for row in rows:
        j = 0
        while row and j < len(acc):
            old = acc[j]
            acc[j] = old ^ row
            row &= old
            j += 1
        if row:
            acc.append(row)
    return acc


def at_least(acc, value, full):
    if value.bit_length() > len(acc):
        return 0
    m = full
    for j, v in enumerate(acc):
        m = (m & v) if value >> j & 1 else (m | v)
    return m


def exact_columns(acc, value, full):
    if value.bit_length() > len(acc):
        return 0
    m = full
    for j, v in enumerate(acc):
        m &= v if value >> j & 1 else ~v
    return m


def column_check():
    for length in range(10):
        n = 1 << length
        masks = [pack(i for i in range(n) if (i >> j) & 1) for j in range(length)]
        acc = count_bitslices(masks)
        for t in range(length+2):
            assert at_least(acc, t, (1 << n)-1) == pack(i for i in range(n) if i.bit_count() >= t)
            assert exact_columns(acc, t, (1 << n)-1) == pack(i for i in range(n) if i.bit_count() == t)


class CosetIncidence:
    """Check exceptional intersection patterns using actual subgroup masks."""
    def __init__(self, G, c):
        self.G, self.c = G, c
        self.stats = Counter()
        self.ids = {}
        self.full = {}
        self.rev = {}
        for a, L in G.by_size.items():
            self.full[a] = (1 << len(L))-1
            r = {}
            for i, H in enumerate(L):
                self.ids[H] = i
                flag = 1 << i
                for x in H:
                    if x:
                        r[x] = r.get(x, 0) | flag
            self.rev[a] = r
        z = G.exps.index(c)
        Z = [0]
        for _ in range(c-1):
            Z.append(G.mul(z, Z[-1]))
        self.Z = Z
        self.P = frozenset(Z)
        self.row = [G.left(x) for x in Z]
        normalizer = G.normalizer(self.P, (z,))
        exponents = {Z.index(G.mul(G.mul(g, z), G.inv[g])) for g in normalizer}
        todo = set(range(1, c))
        self.steps = []
        while todo:
            d = min(todo)
            self.steps.append(d)
            todo -= {d*e % c for e in exponents}
        self.conjugation = G.conj(z)

    @cache
    def subgroup_mask(self, H, k, d):
        # If d is positive the underlying subgroups must intersect in size d.
        # A zero coset intersection imposes no such condition.
        if not d:
            return self.full[k]
        lookup = self.rev[k]
        if d == 1:
            w = 0
            for x in H:
                w |= lookup.get(x, 0)
            return self.full[k] ^ w
        acc = count_bitslices(lookup.get(x, 0) for x in H)
        return exact_columns(acc, d-1, self.full[k])  # excluded identity

    @cache
    def small_compatible(self, S, D):
        pairs = symmetric_table(S, D)
        for V in combinations(S, 3):
            E = tuple(pairs[x] for x in combinations(V, 2))
            if all(E) and not self.compatible(V, E):
                return False
        return True

    @cache
    def compatible(self, S, D):
        # Check existence of a tuple of subgroups, ignoring translations.
        if len(S) < 3:
            return True
        pairs = symmetric_table(S, D)
        if len(S) >= 4 and not self.small_compatible(S, D):
            return False
        use = tuple(a for a in S if any(pairs[a, b] for b in S if b != a))
        if not use:
            return True
        start = max(use, key=lambda a:(-len(self.G.representatives[a]),
                                      sum(pairs[a, b] for b in S if a != b)))

        def search(rows):
            if not rows:
                return True
            a = min(rows, key=lambda x:rows[x].bit_count())
            for i in bits(rows[a]):
                H = self.G.by_size[a][i]
                rem = {}
                for b in rows:
                    if a == b:
                        continue
                    rem[b] = rows[b] & self.subgroup_mask(H, b, pairs[a, b])
                    if not rem[b]:
                        break
                else:
                    if search(rem):
                        return True
            return False

        rows = {x:self.full[x] for x in use}
        rows[start] = pack(self.ids[H] for H in self.G.representatives[start])
        return search(rows)

    @cache
    def rotated(self, b, u):
        idx = self.rev[b]
        return tuple(idx.get(y, 0) for y in self.row[u])

    @cache
    def counts(self, H, b, u):
        v = self.rotated(b, u)
        return count_bitslices(filter(None, map(v.__getitem__, H)))

    @cache
    def shifted(self, a, b, u, d, exact):
        # Row i contains every j for which |z^u H_i intersect K_j| meets
        # the bound (equality or >= d). The identity cannot occur.
        assert 0 < u < self.c and a % self.c and b % self.c
        L, full = self.G.by_size[a], self.full[b]
        if not exact and not d:
            return [full]*len(L)
        test = exact_columns if exact else at_least

        class Row(dict):
            def __missing__(row, i):
                m = test(self.counts(L[i], b, u), d, full)
                row[i] = m
                return m

        return Row()

    @cache
    def nonempty(self, a, b, u, d, exact):
        shifted = self.shifted(a, b, u, d, exact)
        return any(shifted[i] for i in self.first_orbit(a))

    @cache
    def first_orbit(self, a):
        # Conjugation by z fixes every point of the normalized c-line.
        seen, reps = set(), []
        for i, H in enumerate(self.G.by_size[a]):
            if H in seen:
                continue
            reps.append(i)
            K = H
            while K not in seen:
                seen.add(K)
                K = frozenset(map(self.conjugation.__getitem__, K))
            assert K == H
        return tuple(reps)

    def triple_placements(self, a, b, f, x, y, z, exact):
        # The three cosets through prescribed points are H, z0^-d K, z0^-u L.
        # x,y,z are the desired AB, BF, AF intersections.
        for d in self.steps:
            left = self.shifted(a, b, d, x, exact)
            if not self.nonempty(a, b, d, x, exact):
                continue
            for u in range(1, self.c):
                if u == d:
                    continue
                if not self.nonempty(a, f, u, z, exact) or not self.nonempty(b, f, (u-d) % self.c, y, exact):
                    continue
                right = self.shifted(a, f, u, z, exact)
                cross = self.shifted(b, f, (u-d) % self.c, y, exact)
                for i in self.first_orbit(a):
                    v = left[i]
                    if v and (w := right[i]):
                        for j in bits(v):
                            for k in bits(w & cross[j]):
                                yield i, j, k, d, u

    @cache
    def possible(self, a, b, f, x, y, z):
        return next(self.triple_placements(a, b, f, x, y, z, False), None) is not None

    @cache
    def triples(self, a, b, f, x, y, z):
        return tuple(self.triple_placements(a, b, f, x, y, z, True))

    @cache
    def through(self, b):
        return tuple(H for H in self.G.by_size[b] if self.P <= H)

    @cache
    def piece(self, t, H):
        return frozenset(self.G.mul(t, x) for x in H)

    @cache
    def common_options(self, size, groups, constraints):
        m = self.full[size]
        for H, d in zip(groups, constraints, strict=True):
            m &= self.subgroup_mask(H, size, d)
            if not m:
                break
        return m

    def clear(self):
        for name in ('subgroup_mask', 'compatible', 'shifted', 'rotated', 'counts',
                     'first_orbit', 'nonempty', 'possible', 'triples', 'through', 'piece',
                     'common_options', 'anchored', 'available', 'small_compatible'):
            getattr(self, name).cache_clear()


    @cache
    def available(self, HB, x, domain, hits):
        m = 0
        for d in domain:
            if d or not hits:
                m |= self.subgroup_mask(HB, x, d)
        return m

    @cache
    def anchored(self, A, D, b, goal, contacts):
        """Rule out union < goal when a c-line in the b-coset meets three
        other cosets at distinct points. D gives all intersections inside A.
        contacts gives allowed intersections with the b-coset in A order.
        """
        self.stats['rooted'] += 1
        G, c = self.G, self.c
        ed = symmetric_table(A, D)
        assert len(contacts) == len(A)
        allowed = dict(zip(A, contacts, strict=True))
        B = {x:allowed[x][-1] for x in A}
        for x in A:
            if len(allowed[x]) == 1:
                ed[x, b] = ed[b, x] = B[x]
        # Additional weight forced by the rows still missing, by Bonferroni.
        def allowance(todo):
            if todo not in budgets:
                budgets[todo] = (goal - sum(todo) + sum(B[x] for x in todo) +
                                 sum(ed[i, j] for i, j in combinations(A, 2)
                                     if i in todo or j in todo))
            return budgets[todo]
        budgets = {}

        def solve(pos, rows):
            if len(frozenset().union(*pos.values())) >= allowance(tuple(rows)):
                return True
            if not rows:
                return False
            x = min(rows, key=lambda a:rows[a].bit_count())
            known = [a for a in pos if (x, a) in ed and ed[x, a]]
            if not known:
                return False  # no authorized restriction on this translation
            pivot = min(known, key=lambda a:a//ed[x, a])
            for j in bits(rows[x]):
                H = G.by_size[x][j]
                rem = {}
                for y in rows:
                    if x != y:
                        rem[y] = rows[y] & self.subgroup_mask(H, y, ed[x, y])
                        if not rem[y]:
                            break
                else:
                    seen = set()
                    for r in pos[pivot]:
                        if r in seen:
                            continue
                        X = self.piece(r, H)
                        seen.update(X)
                        if len(X & pos[b]) not in allowed[x]:
                            continue
                        if any(len(X & Y) != ed[x, y] for y, Y in pos.items() if y != b):
                            continue
                        pos[x] = X
                        if not solve(pos, rem):
                            return False
                        del pos[x]
            return True

        for triple in combinations(sorted(A, key=lambda k:len(G.by_size[k])), 3):
            i, j, k = triple
            if not B[i] or not B[j] or not B[k]:
                continue
            placements = self.triples(i, j, k, ed[i, j], ed[j, k], ed[i, k])
            if not placements:
                continue
            other = tuple(x for x in A if x not in triple)
            restrict = {x:tuple(ed[x, y] for y in triple) for x in other}
            for HB in self.through(b):
                available = {x:self.available(HB, x, allowed[x], x in triple) for x in A}
                if not all(available.values()):
                    continue
                for a1, a2, a3, d, u in placements:
                    if not (
                            available[i] >> a1 & available[j] >> a2 & available[k] >> a3 & 1):
                        continue
                    H1, H2, H3 = G.by_size[i][a1], G.by_size[j][a2], G.by_size[k][a3]
                    rows = {}
                    for x in other:
                        opts = self.common_options(x, (H1, H2, H3), restrict[x]) & available[x]
                        if not opts:
                            break
                        rows[x] = opts
                    else:
                        # All four cosets meet the c-line. Their positive
                        # intersection sizes with HB were tested on subgroups.
                        pos = {i:H1, j:self.piece(self.Z[-d], H2), k:self.piece(self.Z[-u], H3), b:HB}
                        if not solve(pos, rows):
                            return False
        return True


def symmetric_table(S, D):
    pairs = dict(zip(combinations(S, 2), D, strict=True))
    pairs.update({(a, b):v for (b, a), v in list(pairs.items())})
    return pairs


@cache
def possible_cardinalities(g, cap):
    return (0,)+tuple(i for i in range(1, cap+1) if g % i == 0)


class FamilyProof:
    """Proof by induction on the number of selected cosets.

    Work under the hypothesis that the union is smaller than the target.
    A return of True rules out that entire branch.
    """
    def __init__(self, group, c, target=None, forbid21=False):
        self.G, self.c = group, c
        self.nodes = 0
        self.forbid21 = forbid21
        if group is None:
            # General arithmetic version for the merged comparison.
            assert c is None and target is not None
            self.geo, self.caps, self.target = None, {}, target
        else:
            assert (target is None and not forbid21) or (group.n == 2520 and c in (5,7))
            self.geo = CosetIncidence(group, c)
            self.caps = pair_capacities(group)
            self.target = target or (lambda S:comparison_size(S, c))

    def prove(self, S):
        c, geo = self.c, self.geo
        goal = self.target(S)
        if best_bonferroni(S) >= goal:
            return True
        n = len(S)
        X = tuple(range(n))
        E = tuple(combinations(X, 2))
        idx = symmetric_table(X, range(len(E)))
        edges = tuple(range(len(E)))
        g = [gcd(S[i], S[j]) for i, j in E]
        caps = [self.caps.get((S[i], S[j]), z) for (i, j), z in zip(E, g)]
        if sum(S)-sum(caps) >= goal:
            return True
        domains = [possible_cardinalities(z, d) for z, d in zip(g, caps)]
        A = () if geo is None else tuple(i for i in X if S[i] % c)
        B = () if geo is None else tuple(i for i in X if S[i] % c == 0)
        sizes_A = tuple(S[i] for i in A)
        inner = tuple(idx[i, j] for i, j in combinations(A, 2))
        outer = tuple(idx[i, j] for i, j in combinations(B, 2))
        target_A = self.target(sizes_A)
        ordered = tuple(sorted(A, key=lambda i:len(self.G.by_size[S[i]])))
        regions = [J for J in subsets(ordered) if len(J) >= 3]
        regions.sort(key=len, reverse=True)
        line_sets = [(tuple(i for i in A if i not in J), tuple(combinations(J, 3))) for J in regions]
        cuts = []
        for m in range(1, 1 << (n-1)):
            I = tuple(i for i in X if (m >> i) & 1)
            J = tuple(i for i in X if not (m >> i) & 1)
            P = tuple(S[i] for i in I)
            Q = tuple(S[i] for i in J)
            es = tuple(idx[i, j] for i in I for j in J)
            left = tuple(idx[i, j] for i, j in combinations(I, 2))
            right = tuple(idx[i, j] for i, j in combinations(J, 2))
            lp, lq = self.target(P), self.target(Q)
            req = lp+lq-goal+1
            if sum(caps[e] for e in es) < req:
                return True
            cuts.append((es, set(es), req, left, right, sum(P)-lp, sum(Q)-lq))
        tri = []
        for i, j, k in combinations(X, 3):
            a, b, d = idx[j, k], idx[i, k], idx[i, j]
            tri.append(((a, b, d, S[i]), (b, a, d, S[j]), (d, a, b, S[k])))

        def line_bound(lo, hi, allowance):
            # For each b-coset, split into b/c lines. Use either pair bounds,
            # or at most two points per line from a subfamily.
            total = 0
            for b in B:
                cost = {i:hi[idx[i, b]] for i in A}
                z = sum(cost.values())
                limit = 2*(S[b]//c)
                if z > limit:
                    for omitted, triples in line_sets:
                        candidate = limit+sum(cost[i] for i in omitted)
                        if candidate < z and not any(
                            geo.possible(S[i], S[j], S[k], lo[idx[i, j]], lo[idx[j, k]], lo[idx[i, k]])
                            for i, j, k in triples
                        ):
                            z = candidate
                total += z
            return total <= allowance

        def visit(opts, depth):
            self.nodes += 1
            while True:
                hi = [w[-1] for w in opts]
                lo = [w[0] for w in opts]
                if sum(S)-sum(hi) >= goal:
                    return True
                need = lo.copy()
                common = []
                for tr in tri:
                    val = 0
                    for a, b, d, t in tr:
                        u, v = hi[b], hi[d]
                        if u and v and u == lo[b] and v == lo[d] and gcd(t//u, t//v) == 1:
                            y = u*v//t
                            if val and val != y:
                                return True
                            val = y
                        if lo[b] and lo[d] and lo[a] and lo[b]*lo[d] > hi[a]*t:
                            return True
                    three = tr[0][:3]
                    if (self.forbid21 and tuple(t for a, b, d, t in tr) == (6, 7, 9)
                            and all(lo[e] for e in three) and lo[three[1]] == 3):
                        # The common 3-subgroup forces one point on the 7-line.
                        val = 1
                    if val:
                        for a in three:
                            if hi[a] < val or (hi[a] == lo[a] and hi[a] % val):
                                return True
                            need[a] = max(need[a], val)
                        common.append((val, three))
                    elif all(hi[t] == lo[t] and lo[t] for t in three):
                        k = gcd(*(hi[i] for i in three))
                        if any(hi[b]*hi[d] > k*t for a, b, d, t in tr):
                            return True
                common.sort(reverse=True)
                for es, pool, req, inside, outside, di, dj in cuts:
                    req += (max(0, di-sum(hi[e] for e in inside)) +
                            max(0, dj-sum(hi[e] for e in outside)))
                    mx = sum(hi[e] for e in es)
                    if common:
                        # A forest on the crossing pair-intersections.
                        comp = list(edges)
                        for val, three in common:
                            js = [e for e in three if e in pool]
                            if not js:
                                continue
                            a, b = js
                            u, v = comp[a], comp[b]
                            if u != v:
                                mx -= val
                                comp = [u if j == v else j for j in comp]
                    if mx < req:
                        return True
                    slack = mx-req
                    for e in es:
                        if hi[e]-slack > need[e]:
                            need[e] = hi[e]-slack
                if need == lo:
                    break
                for e in edges:
                    if need[e] > lo[e]:
                        opts[e] = tuple(x for x in opts[e] if x >= need[e])
                        if not opts[e]:
                            return True

            if len(A) >= 3 and depth:
                partial = tuple(lo[e] if lo[e] == hi[e] else 0 for e in inner)
                if len(A) <= 4 and not geo.compatible(sizes_A,partial):
                    return True
                if len(A) >= 5 and not geo.small_compatible(sizes_A,partial):
                    return True
            remaining = [e for e in edges if lo[e] != hi[e]]
            if A and B:
                lb_A = max(target_A, sum(sizes_A)-sum(hi[e] for e in inner))
                lb_B = sum(S[i] for i in B)-sum(hi[e] for e in outer)
                allowance = lb_A+lb_B-goal
                if (depth or not remaining) and allowance > 0 and line_bound(lo, hi, allowance):
                    return True
                if len(B) == 1 and len(A) >= 3 and allowance >= 2*(lb_B//c):
                    b = B[0]
                    if all(lo[e] == hi[e] for e in inner):
                        contacts = tuple(opts[idx[i, b]] for i in A)
                        if geo.anchored(sizes_A, tuple(lo[e] for e in inner), lb_B, goal, contacts):
                            return True
            if remaining:
                k = max(remaining, key=lambda e:(e in inner, hi[e]-lo[e]))
                single = opts[:]
                single[k] = (hi[k],)
                if not visit(single, depth+1):
                    return False
                opts[k] = opts[k][:-1]
                return visit(opts, depth+1)

            return geo is not None and not geo.compatible(S, tuple(lo))

        return visit(domains, 0)



# Nonempty antichains here use proper subgroup orders including 1.
MODEL_ROWS = (
    ('A5', 60, 58, 8, 20, R(31, 60), '1 2 3 4 5 6 10 12'),
    ('A6', 360, 500, 21, 91, R(11, 20), '1 2 3 4 5 6 8 9 10 12 18 24 36 60'),
    ('PSL2(7)', 168, 178, 14, 34, R(5, 14), '1 2 3 4 6 7 8 12 21 24'),
    ('PSL2(8)', 504, 385, 11, 50, R(101, 504), '1 2 3 4 6 7 8 9 14 18 56'),
    ('PSL2(17)', 2448, 2419, 21, 127, R(179, 1224), '1 2 3 4 6 8 9 12 16 17 18 24 34 68 136'),
    ('PSL3(3)', 5616, 6373, 50, 350, R(155, 702),
     '1 2 3 4 6 8 9 12 13 16 18 24 27 36 39 48 54 72 108 144 216 432'),
    ('PSU3(3)', 6048, 5149, 35, 387, R(55, 378),
     '1 2 3 4 6 7 8 9 12 16 18 21 24 27 32 48 54 96 108 168 216'),
    ('PSU4(2)', 25920, 45648, 115, 5110, R(259, 1440),
     '1 2 3 4 5 6 8 9 10 12 16 18 20 24 27 32 36 48 54 60 64 72 80 81 96 108 '
     '120 160 162 192 216 288 324 360 576 648 720 960'),
)

# Witnesses that changing c to 2 instead of 3 can fail. The tuples give
# (order, translation, generators), in sorted permutation order.
BAD_CHANGES = {
    'PSL2(17)': (44, ((17, 0, (15,)), (9, 0, (310,)), (16, 15, (54, 857, 1104, 1282)),
                      (12, 118, (357, 635)))),
    'PSL3(3)': (66, ((13, 0, (543,)), (27, 0, (212, 468)), (16, 96, (146, 643)),
                     (24, 1597, (23, 146, 915)))),
    'PSU3(3)': (76, ((7, 0, (243,)), (27, 0, (334, 569)), (32, 240, (1, 228, 2552)),
                     (24, 724, (3, 70, 449))))
}


def check_negative(name, G):
    actual, rows = BAD_CHANGES[name]
    c = max(G.primes)
    union, D = set(), []
    for order, y, gens in rows:
        H = G.span(gens)
        assert len(H) == order and H in G.by_size[order]
        union.update(G.mul(y, x) for x in H)
        D.append(G.n//order)
    assert len(union) == actual
    assert G.n*delta(D, ((c, 2),)) == actual+1
    assert G.n*delta(D, ((c, 3),)) <= actual


def check_models():
    for row, (name, G) in zip(MODEL_ROWS, simple_models(), strict=True):
        title, order, count, classes, nsets, mass, spec = row
        c = max(G.primes)
        assert (name, G.n, *G.counts) == (title, order, count, classes)
        assert G.sizes == tuple(map(int, spec.split()))
        assert best_compatible(mass_support([G.n//k for k in G.sizes], G.primes)) == mass < 1
        if name in BAD_CHANGES:
            check_negative(name, G)
        if name == 'PSL2(17)':
            assert G.exps.count(17) == 288 and len(G.by_size[17]) == 18
            assert minimal(G.n//k for k in G.sizes) == (18, 102, 136, 153)
            assert sorted(G.n//k for k in G.sizes if not k % c) == [18, 36, 72, 144]
        if name == 'PSL3(3)':
            assert sorted(G.n//k for k in G.sizes if not k % c) == [144, 432]
        tests = order_families(G, c)
        assert len(tests) == len(set(tests)) == nsets
        # Cross-check enumeration by a different increasing-order recursion.
        labels = {s:encode(s, ((c, charge(c)),)) for s in G.sizes}
        def suffix(A):
            for i, x in enumerate(A):
                yield (x,)
                for T in suffix(tuple(y for y in A[i+1:] if labels[y] % labels[x] and labels[x] % labels[y])):
                    yield (x,)+T
        assert set(suffix(G.sizes)) == set(tests)
        case = FamilyProof(G, c)
        done = {()}
        for S in tests:
            assert all(S[:i]+S[i+1:] in done for i in range(len(S)))
            # Independent calculations on orders and on indices must agree.
            value0 = G.n * delta([G.n//s for s in S], ((c, charge(c)),))
            assert comparison_size(S, c) == value0
            assert case.prove(S), (name, S)
            done.add(S)
        print(name, count, "proper subgroups,", classes, "classes,", nsets, "modified antichains,",
              case.nodes, "branches,", case.geo.stats["rooted"], "rooted checks")
        case.geo.clear()



def changes_below(p):
    return tuple((q, charge(q)) for q in (5, 7, 13, 17) if q < p)


def penalty(changes):
    return prod((R(q-1, q-r) for q, r in changes), start=R(1))


def coprime_terms(S, p):
    # Uniformly upper bound each reciprocal with the first ten powers.
    return sum((R(1, q**next((j for j in range(1, 10) if pow(q, j, p) == 1), 10))
                for q in S), start=R(0))


def mixed_series():
    ps = prime_list(999)
    assert geometric(ps)**2 < R(999, 4)
    ceil = penalty(changes_below(19))
    assert ceil == R(96, 35)
    assert (ceil*R(341, 400))**2 < 10
    regular = []
    for i, p in enumerate(ps):
        if p < 11:
            continue
        S = tuple(ps[:i])
        D = changes_below(p)
        C = penalty(D)
        assert C <= ceil
        P, E = geometric(S), coprime_terms(S, p)
        V = P*C
        base = V*(R(1, p-1)+E)
        if p == 31 or p == 13:
            q, w = (2, 5) if p == 31 else (3, 3)
            assert order_mod(q, p) == w
            lead = R(1, 144) if p == 13 else R(0)
            missing = R(1, (q-1)*q**(w-1))
            branches = (V/(p-1), V*(E+lead+R(1, q*(p-1))),
                        base+V*lead-C*(R(1, p-1)+missing))
            assert base > 1 and max(branches) < (R(998, 1000) if p == 31 else R(973, 1000))
        elif p == 17:
            assert V == R(1001, 80)
            assert all(q**order_mod(q, p) >= 256 for q in S)
            assert [x for x in (18, 36, 72, 144) if 36 % x == 0] == [18, 36]
            assert 18**2 > 36 and primary(factorial(18), 17) == 17
            branches = [V/16, V*R(17, 16)*delta((18, 102, 136, 153), D)]
            assert branches[1] == R(43043, 46080)
            for k, members, top, lower, upper in (
                (2, S, (2, 9), R(23, 33), R(5, 9)),
                (3, (3, 4, 5, 7, 11, 13), (2, 3), R(20, 33), R(2, 3)),
                (4, (4, 5, 6, 7, 9, 11, 13), S, R(460, 819), R(23, 33))
            ):
                assert tuple(members) == minimal(x for x in small_smooth(S, (k-1)*max(S)+1) if x >= k)
                assert delta(members, D) == lower and delta(top, D) == upper
                branches.append(V*(E+lower/18+upper/16))
            assert all(x < R(y, 1000) for x, y in zip(branches, (783, 935, 969, 993, 986), strict=True))
            assert base+V/18 > 1
        else:
            regular.append((base, p))
    assert len(regular) == 161
    assert max(regular) == (R(23153990460008543, 25103171842560000), 11)
    assert max(regular)[0] < R(923, 1000)
    print("Eight-factor series, peak regular case at 11. Exceptional 13, 17 and 31 passed")



# Projective linear groups of degree two over arbitrary finite fields.
@cache
def divisors(n):
    D = [1]
    for r in factors(n):
        old = D[:]
        D.extend(t*r**a for a in range(1, exponent(n, r)+1) for t in old)
    assert len(D) == len(set(D)) and all(n % t == 0 for t in D)
    return tuple(sorted(D))


@cache
def phi(n):
    return prod((p-1)*p**(exponent(n, p)-1) for p in factors(n))


def order_covers(D, cost):
    """Prove cost * arithmetic union size <= actual union size for every
    antichain of distinct proper subgroup orders contained in D.
    """
    assert 0 < cost <= 1
    D = tuple(sorted(set(D), reverse=True))
    nodes = 0

    @cache
    def below(s):
        return frozenset(divisors(s))

    def search(selected, available, divs):
        nonlocal nodes
        nodes += 1
        # The largest possible arithmetic union after any completion.
        full = divs.union(*(below(x) for x in available))
        upper = sum(phi(t) for t in full)
        if cost*upper <= best_bonferroni(selected):
            return True
        if not available:
            return False
        x, rest = available[0], available[1:]
        return (search(selected, rest, divs) and
                search(selected+(x,), tuple(y for y in rest if x % y), divs | below(x)))

    for i, x in enumerate(D):
        assert sum(phi(t) for t in below(x)) == x
        assert search((x,), tuple(y for y in D[i+1:] if x % y), below(x)), (x, D, cost)
    return nodes


def possible_orders(q, r, f):
    assert q == r**f and q >= 4
    d = gcd(2, q-1)
    n = q*(q*q-1)//d
    D = set()
    for a in range(1, f+1):
        t = r**a
        for u in divisors(gcd(t-1, (q-1)//d)):
            D.add(t*u)
        if a < f and not f % a:
            h = t*(t*t-1)
            D.add(h)
            if t % 2:
                D.add(h//2)
    for k in (q-1, q+1):
        D.update(divisors(2*k//d))
    D.update((12, 24, 60))
    return sorted(s for s in D if s < n and n % s == 0)


def smooth_fields():
    # If all prime divisors are < 400, then 2f < 400. See the proof of
    # the primitive-divisor estimate. Test every such field by exact gcds.
    ps = prime_list(399)
    w = prod(ps)
    for r in ps:
        for f in range(1, 200):
            q = r**f
            if q < 4:
                continue
            m = q*q-1
            while m > 1:
                d = gcd(m, w)
                if d == 1:
                    break
                m //= d
            if m == 1:
                largest = max(p for p in ps if p == r or (q*q-1) % p == 0)
                yield q, r, f, largest


def psl2_bounds():
    # Floor for the analytic primitive-divisor estimate.
    assert 2**14 > 8*15**2 and 2*15**2 > 16**2
    assert prod(1-R(1, 2**j) for j in (1, 2, 3))*(1-R(1, 8)) > R(1, 4)
    # Second moment of the odd-prime totient ratio.
    k = prod(1+R(2*l-1, l*(l-1)**2) for l in prime_list(29) if l != 2)
    assert k/(1-R(2, 28)) < 2
    assert 1+R(9, 2)+17+2+R(4, 3) < 26
    ps = prime_list(2499)
    P = R(1)
    small = {}
    cutoff = prime_list(100)
    for i, p in enumerate(ps):
        if 11 <= p < 400:
            small[p] = P*(R(1, p-1)+coprime_terms(ps[:i], p))
        if p > 399:
            assert 26*P*(R(1, p-1)+coprime_terms(cutoff, p)+R(1, 20000)) < 1
        P *= R(p, p-1)
    assert len(small) == 74 and len(ps) == 367
    assert P*P < R(2499, 12)
    h50 = sum(R(1, i) for i in range(1, 51))
    assert h50 > R(50, 51)
    assert (R(26, 50)*(R(2500, 2499)+h50+R(51, 50)**2/2))**2 < 12

    fields = list(smooth_fields())
    assert sorted(q for q, r, f, p in fields if p <= 5) == [4, 5, 9]
    by_prime = {}
    for q, r, f, p in fields:
        cost = max([v for t, v in small.items() if t > p]+[R(1, 26)])
        if p <= 5:
            cost = max(cost, R(25, 32))
        D = possible_orders(q, r, f)
        by_prime[q] = order_covers(D, cost)
    assert len(by_prime) == len(fields)
    print("PSL2, larger external prime:", len(fields), "field sizes, largest", max(by_prime),
          "order-bound nodes", sum(by_prime.values()))

    # If the largest prime is in the simple factor, use a list of upper
    # divisors of subgroup orders instead of enumerating all subgroups.
    assert geometric(prime_list(99)) < 16
    assert R(3, 5)+R(1, 16)+R(16, 256*255)*4+R(2*168, 256**2*16)+R(32, 7*256) < 1
    local = []
    for r in prime_list(255):
        q, f = r, 1
        while q < 256:
            d = gcd(2, q-1)
            n = q*(q*q-1)//d
            p = max(factors(n))
            if p >= 11:
                sup = [q*(q-1)//d, 2*(q-1)//d, 2*(q+1)//d, 24, 60]
                sup.extend(r**a*(r**(2*a)-1) for a in range(1, f) if not f % a)
                assert all(x < n for x in sup)
                assert all(any(x % k == 0 for x in sup) for k in possible_orders(q, r, f))
                steps = minimal(n//gcd(n, x) for x in sup if n//gcd(n, x) % p)
                S = prime_list(p-1)
                cost = geometric(S)*(R(1, p-1)+coprime_terms(S, p)+density(steps))
                local.append((cost, q))
            q *= r
            f += 1
    assert max(local)[1] == 13 and max(local)[0] < R(936, 1000)
    print("PSL2, largest prime in the factor:", len(local), "small field sizes, peak at q=13")



def alternating_bounds():
    ps = prime_list(4096)
    assert all(any(k < p <= 2*k for p in ps) for k in range(2, 2048))
    assert 7*8 <= 64 and 3*(64+2) < 4*64
    # In a doubly transitive proper subgroup no 5-cycle is possible for
    # n>=11. The preceding 5-cycle support test treats intersection size 2.
    assert 1+R(3**2, 10) < 2 and 1+R(4**2, 10) < 3
    assert 7*6*5 % 2 == 0
    bounds = []
    for n in range(11, 101):
        p = max(x for x in ps if x <= n)
        k = max(5, 1+isqrt(n-1))
        assert k < p
        H = [comb(n, j) for j in range(1, n-p+1)] + [factorial(k)//2]
        assert all(t > 1 and t % p and factorial(n)//2 % t == 0 for t in H)
        S = prime_list(p-1)
        P = geometric(S)
        cost = P*(coprime_terms(S, p)+density(H)) + (P-1)/(p-1)
        assert P/(p-1) < 1 and cost < R(921, 1000)
        bounds.append((cost, n))
    assert max(bounds)[1] == 14
    assert factorial(10)//2 >= 10**2 and 10**2 >= 11
    assert R(3, 5)+R(3, 10) < 1
    print("Alternating factors, 90 small degrees and large-degree bounds, peak at n=14")


def perm_product(X, Y):
    assert len(X) == len(Y)
    return Y.translate(X+bytes(256-len(X)))


def perm_inverse(X):
    return bytes(X.index(k) for k in range(len(X)))


def permutation_closure(generators, expected, seven_only=False):
    n = len(generators[0])
    identity = bytes(range(n))
    rows = []
    for x in generators:
        assert len(x) == n and sorted(x) == list(identity)
        if seven_only:
            v = identity
            for _ in range(7):
                v = perm_product(x, v)
            assert x != identity == v
        rows.append(x+bytes(256-n))
    seen = {identity}
    queue = [identity]
    for x in queue:
        for y in rows:
            z = x.translate(y)
            if z not in seen:
                seen.add(z)
                queue.append(z)
        assert len(queue) <= expected
    assert len(seen) == expected
    return seen


def plane4_generators():
    # Projective SL(3,4), generated here by conjugates of an order-7 matrix.
    M = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
    def point(v):
        return min(tuple(M[x][i] for i in v) for x in (1, 2, 3))

    V = set(product(range(4), repeat=3)) - {(0, 0, 0)}
    P = sorted({point(v) for v in V})
    assert len(P) == 21
    ix = {v:P.index(point(v)) for v in V}
    z = bytes(ix[c, a ^ c, b] for a, b, c in P)
    gens = [z]
    for i, j in permutations(range(3), 2):
        for x in (1, 2, 3):
            u = bytes(ix[tuple(v[k] ^ (M[x][v[j]] if k == i else 0)
                               for k in range(3))] for v in P)
            assert u == perm_inverse(u)
            gens.append(perm_product(u, perm_product(z, u)))
    assert (64-1)*(64-4)*(64-16)//(3*3) == 20160
    return gens


def affine_7_generators():
    def lin(cols):
        def vector(i):
            v = 0
            for j in bits(i):
                v ^= cols[j]
            return v
        return bytes(vector(x) for x in range(16))
    a, b = lin((2, 4, 3, 8)), lin((1, 3, 9, 5))
    g = bytes(cycle(7, list(range(7))))
    h = bytes([0, 5, 2, 6, 4, 1, 3])
    assert even(g) and even(h)
    # Graph of an isomorphism: check both projections and the graph.
    permutation_closure([g, h], 2520)
    L = permutation_closure([a, b], 2520)
    permutation_closure([x+bytes(7+i for i in y) for x, y in ((g, a), (h, b))], 2520)
    assert all(v[i ^ j] == (v[i] ^ v[j]) for v in L for i, j in product(range(16), repeat=2))
    assert b == perm_inverse(b)
    v = bytes(i ^ 1 for i in range(16))
    return [a, perm_product(b, perm_product(a, b)), perm_product(v, perm_product(a, v))]


def concrete_seven():
    cases = []
    for n in (7, 8, 9):
        z = bytes(cycle(n, list(range(7))))
        t = bytes(cycle(n, (0, 1)))
        generators = [z, perm_product(t, perm_product(z, t))]
        for j in range(7, n):
            generators.append(bytes(cycle(n, (0, 1, 2, 3, 4, 5, j))))
        assert all(even(g) for g in generators)
        cases.append(('A'+str(n), generators, factorial(n)//2))
    cases.extend([('PSL3(4)', plane4_generators(), 20160), ('2^4:A7', affine_7_generators(), 40320)])
    for (name, gens, n), expected in zip(cases, (R(1313, 2520), R(29, 40), R(19, 24),
                                                 R(29, 40), R(311, 420)), strict=True):
        permutation_closure(gens, n, seven_only=True)
        assert tuple(factors(n)) == FOUR
        D = [k for k in divisors(n) if k >= 7 and k != 12]
        assert tuple(x for x in D if x < 14) == (7, 8, 9, 10)
        values = []
        for m in (7, 8, 9, 10, 14):
            choices0 = [v for v in D if v >= m and
                        (m == 14 or not v % 7 or any(not v % comb(m, j) for j in range(1, m-7+1)))]
            values.append(best_compatible(mass_support(choices0, FOUR)))
        assert max(values) == expected < 1
        if n == 181440:
            assert best_compatible(mass_support(D, FOUR)) == R(61, 60) > 1
        print(name, "order", n, "7-generated, relaxed index mass at most", expected)



# Finite bridge for solvable extensions of alternating groups.
@cache
def alternating_orders(n, even_only=True):
    # This is an upper set of possible subgroup ORDERS, not a purported
    # list of isomorphism types or a decision procedure for realizability.
    if n <= 2:
        return (1,) if even_only or n == 1 else (1, 2)
    order = factorial(n)//(2 if even_only else 1)
    possible = {n*v for v in alternating_orders(n-1, even_only)}
    for a in range(1, n//2+1):
        possible.update(x*y for x in alternating_orders(a, False)
                        for y in alternating_orders(n-a, even_only))
    large_primes = [p for p in prime_list(n) if p > n//2]
    choices0 = []
    for h in sorted(possible):
        if order % h:
            continue
        if n >= 5 and h*n > order and h not in (order, factorial(n)//2):
            continue
        for p in large_primes:
            if h % p:
                continue
            normalizer = p*(p-1)*factorial(n-p)
            if not any((h//m) % p == 1 for m in divisors(gcd(h, normalizer))):
                break
        else:
            choices0.append(h)
    assert choices0[0] == 1 and choices0[-1] == order
    return tuple(choices0)


def small_alternating():
    results = []
    for n, length in zip(range(7, 11), (27, 52, 90, 156), strict=True):
        D = alternating_orders(n)[:-1]
        assert len(D) == length
        results.append(order_covers(D, R(5, 11)))
    assert results == [103, 538, 3436, 118878]
    ps = prime_list(399)
    costs = []
    for i, p in enumerate(ps):
        if p >= 11:
            S = ps[:i]
            P = geometric(S)
            E = coprime_terms(S, p)
            cost = max(P/(p-1), P*E+(P-1)/(p-1))
            if p == 13:
                assert order_mod(3, p) == 3
                cost = max(P/12, P*(E+R(1, 36)), P*(E+R(1, 12))-R(1, 12)-R(1, 18))
            assert cost < R(5, 11)
            costs.append((cost, p))
    assert max(costs)[1] == 13
    print("A7 through A10 ordinary constant at most 11/5, order-bound nodes", *results)


def affine_test(n):
    v = factorial(n)//2
    total = R(0)
    for r in prime_list(1000):
        for a in range(2, 27):
            if prod(r**a-r**j for j in range(a)) % v == 0:
                break
        else:
            a = 27  # a lower bound, even if there is no representation
        total += R(1, r**a)
    if n == 11:
        assert total+R(1, 1000) < R(1, 400)
    else:
        assert n == 26 and 10**24 < v
        assert total+R(1, 2*1000**2)+R(1, 10**6) < R(1, 100000)


def alt_densities(n, exact):
    k = max(5, 1+isqrt(n-1))
    first = prod(p for p in prime_list(n) if 2*p > n)
    assert first > 1
    D = [first, factorial(k)//2] + [comb(n, j) for j in range(1, n//2+1)]
    affine = R(1, 400 if n < 26 else 100000)
    return affine + (density(D) if exact else sum(R(1, x) for x in D))


def ceil_div(x, y):
    return (x+y-1)//y


def alt_kernel(n, finite):
    # The first two primes use the central antichain estimate. In the
    # remaining coordinates use a middle row or the whole infinite row.
    scale = 10**7
    val = 24*scale//10
    assert 1+2/(sqrt_low(6)-1) < R(12, 5)
    order = factorial(n)//2 if finite else None
    for p in prime_list(n):
        if p < 5:
            continue
        x = 1/sqrt_low(p, 10**6)
        if finite:
            e = exponent(order, p)
            z = sum(x**abs(i-e//2) for i in range(e+1))
        else:
            z = (1+x)/(1-x)
        val = ceil_div(val*z.numerator, z.denominator)
    return R(val, scale)


def product_limit(k):
    return R(7*k, 5)+6


def external_limit(k):
    return product_limit(k+1)*(R(13, 5)+R(7*(k+1), 20))/(1 << k)


@cache
def external_table():
    # For p below 2^15 avoid huge common denominators in the prime
    # products. Every single operation is rounded upwards on this grid.
    grid = 10**10
    P = grid
    small = []
    ps = prime_list(2**15-1)
    cutoff = prime_list(199)
    for p in ps:
        prev = P
        P = ceil_div(P*p, p-1)
        if p < 11:
            continue
        E = ceil_div(grid, p-1)
        for q in cutoff:
            if q >= p:
                break
            b = next((i for i in range(1, 10) if pow(q, i, p) == 1), 10)
            E += ceil_div(grid, q**b)
        if p > 199:
            E += ceil_div(grid, 2*199**2)
        small.append((p, P, prev*E))
    return grid, tuple(small)


def alternating_bridge():
    affine_test(11)
    affine_test(26)
    # ln 2 < 7/10, the other analytic constants and the dyadic bound.
    assert sum(R(7, 10)**k/factorial(k) for k in range(5)) > 2
    assert R(8, 1000) < R(1, 100)
    assert 2*(R(7, 5)+R(1, 100)+R(7, 10)+R(1, 4)+R(1, 2)) < 6
    assert R(16384, 16383)+1+R(129, 128)**2/2 < R(13, 5)
    assert R(16, 15)**2 < 2
    grid, table = external_table()
    small = [row for row in table if row[0] < 2**14]
    assert len(small) == 1896
    counts = [0, 0]
    for n in range(11, 31):
        W = alt_densities(n, True)
        C = alt_kernel(n, True)
        assert C*external_limit(14) < 1
        for p, prod0, cost in small:
            if p <= n:
                continue
            if W.numerator*prod0 <= W.denominator*grid:
                counts[0] += 1
            else:
                assert C.numerator*cost <= C.denominator*grid**2, (p, n)
                counts[1] += 1
    # For each interval, both estimates use the same threshold 2^k.
    blocks = ((31, 35, 15), (36, 40, 16), (41, 50, 19), (51, 100, 23),
              (101, 511, 37), (512, 4095, 71))
    prev = 30
    for a, b, k in blocks:
        assert a == prev+1
        prev = b
        C = alt_kernel(b, b <= 40)
        assert C*external_limit(k) < 1
        if a >= 512:
            W = R(4, a)
        elif a >= 101:
            assert all(sum(2*p > n for p in prime_list(n)) >= 2 for n in range(a, b+1))
            W = R(1, a)+R(10, a*a)+R(2, factorial(10))+R(1, 100000)
        else:
            W = max(alt_densities(n, n <= 40) for n in range(a, b+1))
        assert product_limit(k)*W < 1, (a, b, k, C, W)
    assert prev == 4095
    # Infinite range. For t=floor(sqrt(n))>=64 use k=8(t+1).
    assert R(3, 512)+R(6, 512) < 1
    assert R(2*101, 100)+R(3*101**2, 100*99) < 6
    assert 2**9 >= 50*10 and 25*R(8, 9)-R(1, 9**2) > 16
    assert factorial(23) >= 2*23**4 and 24**3 < 23**4
    assert 2**(2*64-4) > 256*(64+1)**2
    assert 4*product_limit(8*65) < 64**2
    print("Alternating extension, small comparisons by method", *counts,
          "and all six dyadic threshold intervals passed")



def cone_constants():
    # Theorem 26. The split between earlier and later charges is strict.
    assert R(1, 48*10)*R(3, 2) < R(1, 100)
    assert R(1, 2)/(1-R(7, 1000)) < R(51, 100)
    assert R(51, 100)/(1-R(51, 100)**4) < R(11, 20)
    assert 2*R(41, 48)-1 == R(17, 24)
    assert R(186, 100) < R(3, 10)*10*R(2, 3)
    assert R(24, 17)*R(13, 10)/48 == R(13, 340)
    assert R(11, 20)+4*R(13, 327) < R(3, 4)
    # Check the arithmetic for both types of pair on finite examples.
    for S in ((2, 3, 5), (2, 3, 5, 7), (2, 3, 7, 11)):
        samples = sorted(x for x in small_smooth(S, 5000) if x >= 1000)
        U = []
        for i, d in enumerate(samples):
            U.append(min((t//gcd(t, d) for t in samples[:i]), default=None))
            selected = []
            for j, t in enumerate(samples[:i]):
                a, b = t//gcd(d, t), d//gcd(d, t)
                assert a < b
                if U[j] is None or U[j] > b**6:
                    if selected:
                        assert selected[-1] > a**5
                    selected.append(a)
                else:
                    assert U[j] <= b**6


def psl_small_isomorphisms():
    # PSL2(4) has its simple faithful action of degree 5. For 5 and 9
    # find subgroups of index 5 and 6 respectively, hence faithful actions.
    for q, g, h, m in ((5, 1, 26, 5), (9, 3, 41, 6)):
        G = PermutationModel(projective_line(q))
        H = G.span((g, h))
        assert len(H)*m == G.n == factorial(m)//2
        L = {frozenset(G.mul(x, t) for t in H) for x in range(G.n)}
        ids = {Z:i for i, Z in enumerate(sorted(L, key=min))}
        assert len(L) == m
        E = {bytes(ids[frozenset(G.mul(x, t) for t in Z)] for Z in ids) for x in range(G.n)}
        assert E == {bytes(p) for p in permutations(range(m)) if even(p)}
    assert 4*(4**2-1) == factorial(5)//2


def shifted_small(D, n, changes):
    labels = {encode(s, changes):s for s in D}
    assert len(labels) == len(D)
    count = 0
    for A in antichains(tuple(labels)):
        sizes = tuple(sorted(labels[t] for t in A))
        assert best_bonferroni(sizes) >= n*delta([n//s for s in sizes], changes)
        count += 1
    return count


@cache
def reciprocal_root(n, b):
    assert b in (2, 4)
    scale = 10**8
    u = scale**b//n
    lo = isqrt(u) if b == 2 else isqrt(isqrt(u))
    assert n*lo**b <= scale**b < n*(lo+1)**b
    return R(lo, scale), R(lo+1, scale)


def soft_small(D, S, b):
    # epsilon=1/b. The arithmetic contribution for a new smaller order
    # is bounded using just one earlier order. This avoids real numbers.
    def check(chosen, remaining, upper):
        assert upper <= best_bonferroni(chosen)
        count = 1
        for i, s in enumerate(remaining):
            extra = R(s)
            if chosen:
                y = min(s//gcd(s, a) for a in chosen)
                extra *= 1-reciprocal_root(y, b)[0]
            count += check(chosen+(s,), tuple(v for v in remaining[i+1:] if s % v), upper+extra)
        return count
    count = check((), tuple(reversed(D)), R(0))
    cost = prod((1-R(1, q))/(1-reciprocal_root(q, b)[1]) for q in S)
    return cost, count


def psl_size(q):
    return q*(q*q-1)//gcd(q-1, 2)


def affine_small_q(q):
    n = psl_size(q)
    total = R(1, q*q) + R(1, 2*1000**2)
    for r in prime_list(1000):
        v = (r-1)*r*(r*r-1)
        for a in range(3, 21):
            v *= r**(a-1)*(r**a-1)
            if v % n == 0:
                break
        else:
            a = 21
        total += R(1, r**a)
    return total


def all_small_fields():
    # q=4,5,7,8,9,17 are among the eight explicit isomorphism types.
    psl_small_isomorphisms()
    shifts = {11: ((5, 2), (11, 3)), 13: ((7, 2), (13, 4)), 16: ((5, 2), (17, 4)),
              25: ((5, 2), (13, 3)), 31: ((5, 2), (31, 4))}
    soft2 = (23, 27, 32, 37, 43, 47, 53, 67)
    soft4 = (19, 29, 41, 49, 59, 61, 64, 71, 79, 127)
    grid, table = external_table()
    stats = Counter()
    seen = set()
    for q in range(4, 256):
        ps = tuple(factors(q))
        if len(ps) != 1:
            continue
        seen.add(q)
        if q in (4, 5, 7, 8, 9, 17):
            stats["model"] += 1
            continue
        n = psl_size(q)
        S = tuple(factors(n))
        D = possible_orders(q, ps[0], exponent(q, ps[0]))
        if q in shifts:
            C = penalty(shifts[q])
            assert C <= R(5, 3)
            stats["shifted"] += 1
            stats["shifted_sets"] += shifted_small(D, n, shifts[q])
            continue

        W = density([n//s for s in D])+affine_small_q(q)
        if q in soft2 or q in soft4:
            b = 2 if q in soft2 else 4
            C, checks = soft_small(D, S, b)
            stats["soft"] += 1
            stats["soft_sets"] += checks
        else:
            # 49 log(1024)/log(s), rounded up using log base 2.
            C = prod(R(490, s.bit_length()-1) for s in S)
            stats["standard"] += 1

        k = 14
        while C*external_limit(k) >= 1:
            k += 1
        if product_limit(k)*W < 1:
            continue
        assert k <= 15, (q, W, C, k)
        stats["grid_fields"] += 1
        for p, prod0, cost in table:
            if max(S) < p < 2**k:
                assert W.numerator*prod0 <= W.denominator*grid or (
                    C.numerator*cost <= C.denominator*grid**2), (q, p)
    assert (set(shifts) | set(soft2) | set(soft4)) <= seen
    print("Repeated PSL2, small fields", len(seen), dict(stats))


def small_linear_orders():
    """For l^a<=2^21, enumerate all prime powers q with PSL2(q) order
    dividing |GL_a(l)|. The prime factors come from l and l^j - 1.
    """
    cap = 1 << 21
    for ell in prime_list(128):
        primes = {ell}
        a, t, v = 0, 1, 1
        while t*ell <= cap:
            a += 1
            t *= ell
            v *= t//ell*(t-1)
            primes.update(factors(t-1))
            if a < 3:
                continue
            assert v == prod(t-ell**j for j in range(a))
            best = 0
            for r in primes:
                q = primary(v, r)
                while q >= 4:
                    if v % psl_size(q) == 0:
                        best = max(best, q)
                    q //= r
            yield ell, a, best


def psl_interval_cost(low, high):
    q = 2**low
    # A monotone reciprocal envelope at the lower end of the range.
    W = (R(1, q+1)+R(4, q*q-1)+R(168, q*(q*q-1))
         + R(16*(isqrt(q)+1), 7*(q*q-1)))
    small = {}
    for ell, a, maximum in small_linear_orders():
        if maximum >= q:
            small[ell] = min(small.get(ell, a), a)
    W += sum(R(1, r**a) for r, a in small.items())
    W += R(3, 2*128**2)+R(1, q*q)
    prod0, C = 1, R(1)
    count = 0
    for p in prime_list(3000):
        prod0 *= p
        if prod0 >= 2**(3*(high+1)):
            break
        count += 1
        C *= R(49*max(high+1, 10), p.bit_length()-1)
    else:
        raise AssertionError("insufficient primes for the primorial bound")
    return W, C, count


def all_large_fields():
    for low, high, k, count in ((8, 12, 101, 11), (13, 19, 139, 15), (20, 1023, 4200, 327)):
        W, C, t = psl_interval_cost(low, high)
        assert count == t and C*external_limit(k) < 1 and W*product_limit(k) < 1
    # For m >= 1024 use k=m^2. The elementary large-m bounds in the text.
    assert 49*1025 < 2**(1024//8)
    assert R(1026, 1025)**8 < 2
    assert 3*1025 < 4*1024
    assert 4*1024**4 < 2**(1024**2//2)
    assert 6**5*33**20 < 2**(4*32) and R(34, 33)**20 < 2**4
    assert 3*1024-2 >= R(64, 25)*1024
    print("Repeated PSL2, large fields, three finite intervals and the infinite tail passed")



def repeated_alternating():
    # More efficient choice of the constants in the directional comparison.
    eps = R(3, 560)
    h = R(1, 2)/(1-R(7, 10)*eps)
    c = 1/(1-R(42, 10)*eps)
    assert 1-R(3, 2)*R(3, 28) == R(47, 56)
    assert 1-6*R(7, 10)*eps > R(47, 56)
    assert R(13, 10)*R(56, 47)/28 == R(13, 235)
    assert h/(1-h**6) + 4*c*R(13, 222) < R(3, 4)
    assert 3*(64+3) < 4*64  # two primes in (n/2,n] for n>=4096

    # Prime sieve for the finite log-cost calculation. Use integer powers
    # to certify each dyadic bound on the logarithm of a prime factor.
    size = 1 << 20
    sieve = bytearray(b'\1')*size
    sieve[:2] = b'\0\0'
    for i in range(2, isqrt(size-1)+1):
        if sieve[i]:
            start = i*i
            sieve[start::i] = bytes(1+(size-1-start)//i)
    assert sum(sieve) == 82025 and sum(sieve[:1025]) == 172
    assert [n for n in range(4096) if sieve[n]] == prime_list(4095)
    thresholds = []
    for h in range(12, 20):
        lo, hi = max(6144, 2**h), 2**(h+1)
        vals = [0]
        for j in range(1, h+1):
            t = (29*(h+1))**16
            b = j**16
            a = (ceil_div(t, b)-1).bit_length()
            assert (b << (a-1)) < t <= (b << a)
            vals.append(a)
        total = sum(sieve.count(1, 2**j, min(lo, 2**(j+1)))*vals[j] for j in range(1, h+1))
        for n in range(lo, hi):
            if sieve[n]:
                total += vals[h]
            assert 100*total < 69*16*n, n
        thresholds.append(total)
    # Large n, prime count and integration constants.
    assert sum(R(17, 5)**k/factorial(k) for k in range(12)) > 29
    logn = R(40, 3)
    assert (172*(R(17, 5)+14)/size + R(17, 5)*R(7, 5)/logn
            + (R(34, 5)+R(17, 7))/logn**2) < R(46, 100)
    assert 2*R(3, 20)+R(7, 5) == R(17, 10)
    n = 6144
    assert (R(49, 50)+R(6, n))*(1+R(13, n)) < 1
    assert 4*n*n < 2**(n//100-1) and R(n+1, n)**200 < 2
    print("Repeated alternating groups, log-cost intervals from 6144 passed")



# A quotient estimate for three-prime supports, independent of simple groups.
# Entries give (multiplicative weights in thousandths, slope in thousandths,
# claimed ordinary constant).
TRIPLE_CONSTANTS = {
    (2, 3, 5): ((1150, 1340, 1600), 160, R(29, 10)),
    (2, 3, 7): ((1160, 1365, 1920), 185, R(129, 50)),
    (2, 3, 11): ((1160, 1350, 2200), 200, R(12, 5)),
    (2, 3, 13): ((1160, 1350, 2200), 205, R(12, 5)),
    (2, 5, 7): ((1130, 1620, 1840), 215, R(9, 4))
}


@cache
def rank_cap(X, Y, Z, first):
    # Max_h X sum_{j>=0} X^j R_{h+j}, with R_i=sum Y^b Z^(i-b).
    assert 0 < X < 1 and 0 < Y < 1 and 0 < Z < 1
    R0 = R(1)
    v = X/((1-X*Y)*(1-X*Z))
    best = R(0)
    for h in range(100):
        if h >= first:
            best = max(best, v)
        R1 = Y*R0+Z**(h+1)
        if h >= first and R1 <= R0:
            return best
        v, R0 = v/X-R0, R1
    raise AssertionError("no certified decreasing rank tail")


def triple_constant(S):
    weights, slope0, target = TRIPLE_CONSTANTS[S]
    slope = R(slope0, 1000)
    x = [R(w, 1000*q) for w, q in zip(weights, S, strict=True)]
    y = [R(1000, w) for w in weights]
    grid = 10**7

    def floor_grid(a):
        return grid*a.numerator//a.denominator

    def ceil_grid(a):
        return ceil_div(grid*a.numerator, a.denominator)

    @cache
    def laws(i, options):
        q = S[i]
        j, k = [z for z in range(3) if z != i]
        T = rank_cap(x[i], y[j], y[k], 1)
        # tail starting at positive exponent h
        L = [None]+[T*x[i]**(h-1) for h in range(1, 10)]
        if len(options) < 2:
            L[1] = min(L[1], L[2]+x[i]*sum(y[r] for r in options))
        assert all(L[h] >= L[h+1] for h in range(1, 9))
        answers = []
        for h in range(1, 7):
            if h == 6:
                answers.append((ceil_grid(slope*L[6]), ((grid, 0),)))
                continue
            # Lower values and upper point masses for the reciprocal moment.
            rows = [(ceil_grid(1-R(1, q**h)), 0)]
            gain = R(0)
            for s in range(h, h+3):
                gain += q**s*(L[s]-L[s+1])
                prob = R(1, q**s) if s == h+2 else R(q-1, q**(s+1))
                rows.append((ceil_grid(prob), floor_grid(gain)))
            answers.append((ceil_grid(slope*L[h]), tuple(rows)))
        return tuple(answers)

    negative = []
    for i in range(3):
        j, k = [z for z in range(3) if z != i]
        negative.append(x[j]*x[k]*rank_cap(y[i], x[j], x[k], 0))

    top = 0
    count = 0
    for used in subsets((0, 1, 2)):
        base = ceil_grid(slope*(1+sum(v*(y[i] if i in used else 1)
                                      for i, v in enumerate(negative))))
        tuples = [laws(i, tuple(r for r in used if r != i)) for i in range(3)]
        for (c0, A), (c1, B), (c2, C) in product(*tuples):
            h = base+c0+c1+c2
            for a, va in A:
                for b, vb in B:
                    for c, vc in C:
                        h += ceil_div(a*b*c, grid*(grid+va+vb+vc))
            top = max(top, h)
            count += 1
    assert count == 8*6**3
    assert R(top, grid)**2 < 4*slope*target, (S, top)
    return top


def admission(S, p, bound):
    # Necessary primitive p'-degrees. For each admitted number also admit
    # every multiple as a possible subdegree, recursively.
    smooth = sorted(m for m in small_smooth(S, bound+1) if m > p)
    attainable = 1  # bit j means a sum j, including zero
    cutoff = (1 << (bound+1))-1
    def include(mask, b):
        while b <= bound:
            mask |= (mask << b) & cutoff
            b *= 2
        return mask
    attainable = include(attainable, p)
    answer = []
    for b in smooth:
        if b < 2*p and any(not set(factors(t)) <= set(S) for t in range(p+1, b)):
            continue
        if attainable >> (b-1) & 1:
            answer.append(b)
            attainable = include(attainable, b)
    # Independent unrestricted integer-sum recursion on the final list. Each
    # contributing degree must be strictly smaller than the degree tested.
    reachable = [True]
    for v in range(1, bound+1):
        reachable.append(any(reachable[v-t] for t in (p, *answer) if t <= v))
    for b in smooth:
        assert (b in answer) == (reachable[b-1] and
               (b >= 2*p or all(t in smooth for t in range(p+1, b))))
    return answer


def recursive_local(S, p, cap=300):
    assert cap >= 2*p
    P = geometric(S)
    ds = admission(S, p, cap)
    excluded = tuple(m for m in small_smooth(S, cap+1)
                     if m > 2*p and all(m % d for d in ds))
    # With index 2p, all p' members are even and share an admitted divisor.
    # For larger divisors the entire multiples tail is small enough.
    mult = [lcm(2, d) for d in ds]
    extra = max([P/(cap+1)]+[(P-int(v < 2*p))/v for v in mult])
    answer = max(P/(p-1), (P-1)/(p-1)+extra,
                 best_compatible(tail_classes(S+(p,), 2*p+1, excluded)))
    for m in ds:
        if m >= 2*p:
            break
        D = [comb(m, i) for i in range(1, m-p+1)]
        small = P*(density([v for v in D if set(factors(v)) <= set(S)])+density(factors(m))/(p-1))
        if m == p+1 and p in (13, 17):
            small -= R(1, 2*p)
        answer = max(answer, small)
    return answer


def exceptional_halves():
    for p, h in ((13, 7), (17, 9)):
        m = p+1
        assert m == 2*h and gcd(m, 2*p) == 2
        assert (2*p*comb(h, 3)) % comb(m, 3) != 0
        assert m % 4 == 2
        for t in divisors((p-1)//2):
            assert (h*t) % h == 0
            assert h*(t-1)+h-1 == h*t-1
            if p == 13:
                assert t <= 6 and [v for v in divisors(26) if v % 7 == 1] == [1]
            else:
                assert t in (1, 2, 4, 8)
                assert [v for v in divisors(34) if v % 3 == 1] == [1, 34]
                assert all((16//u+1) % 2 for u in (4, 8))
                assert primary(306*t, 2) <= 16
                assert 1+18*16+comb(18, 2)*(t-1)+34*8 != 306*t


def improved_four():
    exceptional_halves()
    upper = [triple_constant(S) for S in TRIPLE_CONSTANTS]
    assert upper == [13583066, 13804538, 13585131, 13546791, 13693236]
    print("Three-prime comparison, linear form ceilings in units of 1e-7", *upper)
    exceptions = []
    for S, (_, _, C) in TRIPLE_CONSTANTS.items():
        assert C*tail(S, 101) < 1
    for S in ((2, 3, 17), (2, 5, 11), (3, 5, 7)):
        assert kernel3(S)*block_tail(S, 101) < 1
    for p in prime_list(100):
        if p < 11:
            continue
        for S in combinations(prime_list(p-1), 3):
            # For large p, use the direct threshold criterion without
            # recomputing a disjoint-family optimization when possible.
            test = kernel3(S)
            if p >= 53 and test*block_tail(S, p) < 1:
                continue
            if test*larger_local(S, p) <= 1:
                continue
            bound = recursive_local(S, p)
            C = TRIPLE_CONSTANTS[S][2] if S in TRIPLE_CONSTANTS else test
            if C*bound > 1:
                exceptions.append((p, S, bound))
    assert exceptions == [(11, (2, 3, 5), R(9, 16)), (11, (2, 3, 7), R(21, 40))]
    print("Classification-free test passed from 13. Residual triples at 11:", exceptions)


# Four-coordinate constants. True means the last prime may increase arbitrarily.
# (support, variable last, lambda * 1000, s * 10^5, allowed ordinary constant)
QUAD_CONSTANTS = (
    ((2, 3, 5, 7), False, (1190, 1410, 1730, 2000), 8365, R(657, 100)),
    ((2, 3, 5, 11), True, (1205, 1422, 1732, 2324), 10964, R(127, 20)),
    ((2, 3, 5, 17), True, (1198, 1411, 1729, 2777), 11709, R(11, 2)),
    ((2, 3, 7, 11), True, (1221, 1420, 1983, 2341), 12106, R(111, 20)),
    ((2, 3, 13, 19), True, (1240, 1420, 2400, 2800), 14982, R(4))
)


@cache
def rank_expansion(L, lower):
    """Coefficients of the complete homogeneous sums and a rank cutoff."""
    assert len(set(L)) == len(L) > 0 and all(0 < x < 1 for x in L)
    a = tuple((x, x**(len(L)-1)/prod(x-y for y in L if y != x)) for x in L)
    coeff = [R(1)]+[R(0)]*32
    for x in L:
        for i in range(1, len(coeff)):
            coeff[i] += x*coeff[i-1]
    peak = next(h for h in range(lower, 32) if coeff[h+1] <= coeff[h])
    for h in range(peak+3):
        assert coeff[h] == sum(w*x**h for x, w in a)
    return a, peak


def matched_ranks(X, Y):
    A, u = rank_expansion(X, 0)
    B, v = rank_expansion(Y, 1)
    return prod(X)*max(sum(a*b*x**i*y**j/(1-x*y) for x, a in A for y, b in B)
                       for i in range(u+1) for j in range(1, v+1) if i == 0 or j == 1)


def quad_constant(S, variable, weights, slope0, target):
    slope = R(slope0, 10**5)
    x = [R(w, q*1000) for w, q in zip(weights, S, strict=True)]
    y = [R(1000, w) for w in weights]
    gridsize = 10**8
    floor = lambda v: (gridsize*v.numerator)//v.denominator
    ceil = lambda v: ceil_div(gridsize*v.numerator, v.denominator)
    base = R(1)
    ones = []
    for A in subsets(range(4)):
        if len(A) in (0, 4):
            continue
        V = matched_ranks(tuple(x[i] for i in A), tuple(y[i] for i in range(4) if i not in A))
        if len(A) == 1:
            assert A == (len(ones),)
            ones.append(V)
        else:
            base += V

    def choices(i):
        if variable and i == 3:
            return [(ceil(slope*ones[i]), ((gridsize, 0),))]
        m, dep = (9, 6, 5, 4)[i], (3, 3, 2, 2)[i]
        q = S[i]
        L = [None]+[ones[i]*x[i]**(t-1) for t in range(1, m+dep+2)]
        answers = []
        for h in range(1, m+1):
            if h == m:
                answers.append((ceil(slope*L[h]), ((gridsize, 0),)))
                continue
            gain = R(0)
            rows = [(ceil(1-R(1, q**h)), 0)]
            for j in range(h, h+dep):
                gain += q**j*(L[j]-L[j+1])
                prob = R(1, q**j) if j+1 == h+dep else R(q-1, q**(j+1))
                rows.append((ceil(prob), floor(gain)))
            answers.append((ceil(slope*L[h]), tuple(rows)))
        return answers

    top = 0
    basepoint = ceil(slope*base)
    gg = gridsize**2
    for (p0, A), (p1, B), (p2, C), (p3, D) in product(*(choices(i) for i in range(4))):
        score = basepoint+p0+p1+p2+p3
        for a, va in A:
            for b, vb in B:
                for c, vc in C:
                    u, w = a*b*c, gridsize+va+vb+vc
                    for d, vd in D:
                        score += ceil_div(u*d, gg*(w+vd))
        top = max(score, top)
    assert R(top, gridsize)**2 <= 4*slope*target, (S, top)
    return top


@cache
def kernel4(S):
    scale = 10**5
    def A(q, r):
        return 1/(sqrt_low(q*r, scale)-1)
    total = R(1)
    for q in S:
        a, b, d = (A(q, r) for r in S if r != q)
        total += a+b+d+2*(a*b+b*d+d*a+a*b*d)
    t = 1/sqrt_low(prod(S), scale)
    assert 0 < t < R(1, 2)
    a = S[0]
    for b in S[1:]:
        c, d = (q for q in S if q not in (a, b))
        total += 2*t*(1-t)*prod(1+A(q, r) for q in (a, b) for r in (c, d))
    # A shorter upward-rounded number can be used in the many later tests.
    return R(ceil_div(total.numerator*10**5, total.denominator), 10**5)


def four_check():
    ceilings = [quad_constant(*args) for args in QUAD_CONSTANTS]
    assert ceilings == [148139095, 165623310, 159314633, 162710925, 152852396]
    print("Four-prime comparison, linear form ceilings in units of 1e-8", *ceilings)
    S = (2, 3, 5, 7)
    assert kernel4(S) == R(1123674, 10**5)
    assert R(11) < kernel4(S)
    # Independent check of the two-pair generating function at rational inputs.
    for x, y, z, t in ((R(1, 2), R(1, 3), R(1, 5), R(1, 7)),
                       (R(3, 5), R(1, 2), R(1, 7), R(1, 8))):
        a, _ = rank_expansion((x, y), 0)
        b, _ = rank_expansion((z, t), 0)
        assert sum(u*v/(1-q*r) for q, u in a for r, v in b) == (
            (1-x*y*z*t)/((1-x*z)*(1-x*t)*(1-y*z)*(1-y*t)))



def small_degree_exclusions():
    for p in (43, 47, 53):
        assert (p+1) & p  # not a power of two
    # Degree 44, t=1,3,7. No nonnormal Sylow 11-count of possible size.
    assert divisors(21) == (1, 3, 7, 21)
    for t in (1, 3, 7):
        assert all(j < 43 or j % 11 != 1 for j in divisors(4*43*t))
    assert divisors(23) == (1, 23)
    # Degree 54, t=2.
    n = 54*53*2
    assert primary(n, 3) == 27 and divisors(26) == (1, 2, 13, 26)
    assert [j for j in divisors(n//27) if j >= 53 and j % 3 == 1] == [106]
    assert n//106 == 2*27
    assert n-(1+54*52+comb(54, 2)) == 1484 < 106*26

    # Degree 42. A Sylow 7-normalizer divides 21*6.
    p, m = 41, 42
    rejected = (2, 3, 6, 9, 10, 18)
    for k in rejected:
        for i in divisors(k):
            g = gcd(i, m)
            assert all((m*(m-1)*(m-2)) > 0 and
                       (i*p*(m*r//g)*(m*r//g-1)*(m*r//g-2)) % (m*(m-1)*(m-2))
                       for r in range(1, g//2+1))
    nn = {}
    for t in divisors(20):
        n = m*p*t
        nn[t] = [v for v in divisors(gcd(n, 21*6)) if n//v >= p and n//v % 7 == 1]
        free = n-(1+m*(p-1)+comb(m, 2)*(t-1))
        for v in nn[t]:
            if 6*(n//v) > free:
                continue
            assert t in (10, 20)
            for k in rejected:
                for i in divisors(k):
                    if gcd(i, m) == 1 or (m*t) % i:
                        continue
                    h = m*t//i
                    assert h % 7 == 0
                    assert all((h//l) % 7 != 1 for l in divisors(gcd(v, h)))
    assert nn == {1:[7], 2:[14], 4:[], 5:[], 10:[21], 20:[42]}
    # The four degrees just above 82 use only subdegrees based on 41 or 42.
    for n in (84, 125, 126, 168):
        ways = [(a, b) for a in range(5) for b in range(5) if 41*a+42*b == n-1]
        assert ways == [(2, 1) if n == 125 else (1, n//42-1)]
    assert 83 in prime_list(83)
    assert [(a, b) for a in range(42) for b in range(1, 43)
            if 42*(41-a) == 82*b] == [(0, 21)]
    assert isqrt(525)**2 < 525 and 84-124*21 != 0
    assert all(41*(40-x) % 42 for x in range(40))


def no_near(S, p):
    # Excluding p+1 also excludes every degree strictly between p and 2p.
    return ((p == 43 and (3 not in S or 7 not in S)) or
            (p == 47 and 23 not in S) or
            (p == 53 and 13 not in S))


@cache
def smooth_list(S, limit):
    return tuple(sorted(small_smooth(S, limit+1)))


def filter_degrees(S, p, bound):
    # The admitted set is closed under multiples within the bound:
    # rb-1 = (b-1)+(r-1)b. No small exclusion can suppress a proper multiple.
    cutoff = (1 << (bound+1))-1
    def add(mask, d):
        while d <= bound:
            mask |= (mask << d) & cutoff
            d *= 2
        return mask
    reachable = add(1, p)
    out = []
    first = 2*p if no_near(S, p) else p+1
    for b in smooth_list(S, bound):
        if b >= first and reachable >> (b-1) & 1:
            out.append(b)
            reachable = add(reachable, b)
    return out


def five_budget(S, p, admitted, cap, first, multiplier):
    # All p'-indices <= cap must be in admitted and >= first.
    # All p-multiples start at p*multiplier.
    assert p > multiplier > 0 and first <= cap
    lost = set(smooth_list(S, cap))-set(admitted)-{1}
    lost.update(n for n in admitted if n < first)
    lost.update(p*u for u in small_smooth(S, multiplier))
    return best_compatible(tail_classes(S+(p,), 2, lost))


def degree_41():
    S, p, cap = (2, 3, 5, 7), 41, 30000
    P, C = geometric(S), QUAD_CONSTANTS[0][-1]
    near = P/42+P*density((2, 3, 7))/40
    assert near == R(35, 192) and near*C > 1
    assert all(k % 42 and gcd(k, 42) > 1 for k in (2, 3, 6, 9, 10, 18))
    small = near-sum(R(1, 41*k) for k in (2, 3, 6, 9, 10, 18))
    assert C*small < 1 and C*((P-1)/40+P/84) < 1 and C*P/40 < 1
    A = filter_degrees(S, p, cap)
    assert [b for b in A if b <= 168] == [42, 84, 125, 126, 168]
    A.remove(125)
    assert cap < 2**42
    results = []
    for a in (2, 3, 4):
        # A fixed block has a points. Every fixed selection chooses j.
        degrees = [42]
        for j in range(1, a//2+1):
            assert comb(a, j) < p
            degrees.extend(d for d in A if 1 <= d % p <= comb(a, j)
                           and j*(d % p) % a == 0 and j*d % a == 0)
        U = minimal(degrees)
        choices = [d for d in A if any(d % v == 0 for v in U)]
        results.append(five_budget(S, p, choices, cap, 42*a, 3))
    for k in (3, 4, 5, 6):
        assert comb(k, k//2) < p
        U = minimal(d for d in A if any(1 <= d % p <= comb(k, j) and d*j % k == 0
                    for j in range(1, k//2+1)))
        choices = [d for d in A if any(d % v == 0 for v in U)]
        results.append(five_budget(S, p, choices, cap, 169, k))
    results.append(five_budget(S, p, A, cap, 169, 7))
    assert C*max(results) < 1
    ceilings = [ceil_div(v.numerator*10**6, v.denominator) for v in results]
    assert ceilings == [149246, 135383, 133858, 130563, 138588, 101034, 148933, 149351]
    print("Degree 41, eight residual upper bounds in millionths", *ceilings)


def five_local(S, p, cap, D):
    # The analogues of the four cases in Theorem 9.
    P = geometric(S)
    worst = max(P/(p-1), five_budget(S, p, D, cap, 2*p+1, 3))
    if 2 in S:
        vals = [lcm(2, d) for d in D]
        pp = max([P/(cap+1)]+[(P-int(v < 2*p))/v for v in vals])
        worst = max(worst, (P-1)/(p-1)+pp)
    for m in D:
        if m >= 2*p:
            break
        ds = [comb(m, i) for i in range(1, m-p+1)]
        feasible = [d for d in ds if set(factors(d)) <= set(S)]
        cost = P*(density(feasible)+density(factors(m))/(p-1))
        worst = max(worst, cost)
    return worst


@cache
def five_constant(M, prefix):
    test = kernel4(M)
    for S, variable, _, _, C in QUAD_CONSTANTS:
        if prefix == 4 and M == S:
            test = min(test, C)
        if variable and prefix >= 3 and M[:3] == S[:3] and M[-1] >= S[-1]:
            test = min(test, C)
    return test


def five_prime_scan(bottom=37):
    seed = (2, 3, 5, 7)
    assert kernel4(seed)*block_tail(seed, 2048) < 1
    primes = prime_list(2047)
    grid = 10**9
    stats = Counter()
    residual = []
    def walk(A, i):
        if len(A) < 4 and i+4-len(A) > n:
            return
        stats['branches'] += 1
        M = A+tuple(primes[i:i+4-len(A)])
        C = five_constant(M, len(A))
        P = geometric(M)*R(p, p-1)
        if C*block_tail(M, p) <= 1:
            return
        if A and C*(P-R(sum(grid//m for m in smooth_list(A, p-1)), grid)) <= 1:
            return
        if len(A) < 4:
            walk(A+(primes[i],), i+1)
            walk(A, i+1)
            return
        stats['leaves'] += 1
        if A == seed and p == 41:
            stats['41'] += 1
            degree_41()
            return
        for cap in (max(2*p+1, 512), 4096, 30000):
            D = filter_degrees(A, p, cap)
            stats[cap] += 1
            saved = sum(grid//m for m in smooth_list(A, cap))-sum(grid//m for m in D)
            if C*(P-R(saved, grid)) <= 1:
                return
        stats['refined'] += 1
        cost = five_local(A, p, cap, D)
        if C*cost > 1:
            residual.append((p, A, cost, C))
    for n, p in enumerate(primes):
        if p >= bottom:
            walk((), 0)
    if bottom == 37:
        assert (stats['branches'], stats['leaves'], stats[4096], stats[30000],
                stats['refined'], stats['41'], len(residual)) == (16665, 3455, 192, 49, 49, 1, 0)
    print("Five-prime finite scan", bottom, stats['branches'], stats['leaves'],
          stats[4096], stats[30000], stats['refined'], stats['41'], len(residual))
    return residual



# Sparse support and projective groups of general dimension.
@cache
def sieve(limit):
    bits0 = bytearray(b'\1')*(limit+1)
    bits0[:2] = b'\0\0'
    for k in range(2, isqrt(limit)+1):
        if bits0[k]:
            bits0[k*k::k] = bytes(1+(limit-k*k)//k)
    return tuple(i for i, t in enumerate(bits0) if t)


def gl_order(n, q):
    return q**(n*(n-1)//2)*prod(q**i-1 for i in range(1, n+1))


@cache
def bounded_factors(x):
    # All arguments here are below 2^38.
    assert 0 < x < 2**38
    L = []
    for p in sieve(2**19):
        if p*p > x:
            break
        if not x % p:
            L.append(p)
            while not x % p:
                x //= p
    if x > 1:
        L.append(x)
    return tuple(L)


@cache
def large_psl(n, q, r):
    # r the characteristic. M elementary abelian, V projective points.
    M = q**(n-1)
    V = (M*q-1)//(q-1)
    D = M*(M-1)*V
    N = gl_order(n, q)//((q-1)*gcd(n, q-1))
    primes = {r, *bounded_factors(q-1)}
    for j in range(2, n+1):
        primes.update(bounded_factors((q**j-1)//(q-1)))
    S = tuple(sorted(primes))
    assert prod(primary(N, p) for p in S) == N
    assert all(not N % p and p <= V for p in S)
    assert prod(primary(D, p) for p in S) == D
    return N, M, V, D, S


@cache
def threshold(C, lo=14):
    assert C >= 1 and lo >= 14
    k = max(lo, C.numerator.bit_length()-C.denominator.bit_length())
    # R(j) = (7(j+1)+30)(52+7(j+1))/(100*2^j).
    def ok(j):
        return C.numerator*(7*(j+1)+30)*(52+7*(j+1)) < (100*C.denominator << j)
    while not ok(k):
        k += 1
    assert ok(k)
    if k <= 600:
        assert C*external_limit(k) < 1
    return k


def rankin_product(primes):
    # Half-moment. Upward rounding both at individual factors and after products.
    grid = 10**8
    value0 = grid
    for p in primes:
        t = isqrt(p*grid**2)
        value0 += ceil_div(value0*grid, t)
    return R(value0, grid)


@cache
def primorial_table():
    h = 1
    counts = [0]
    for i, p in enumerate(sieve(2**19)):
        h *= p
        counts.extend([i]*(h.bit_length()-len(counts)))
        if len(counts) > 67000:
            return tuple(counts)
    raise AssertionError("primorial beyond finite sieve")


def max_primes(b):
    return primorial_table()[b]


@cache
def projective_generic(B, n):
    # 2^B <= M < 2^(B+1), n an upper bound on the matrix dimension.
    k = max_primes((B+1)*(n+1))
    s = max_primes(3*B+4)
    H = rankin_product(sieve(2**19)[:s])
    W = H/isqrt(2**B)+R(B+4, 2**B)
    C = R((29*max(10, B+2))**k)
    t = threshold(C, max(14, B+2))
    return W*product_limit(t) < 1


def all_projective_ranges():
    # Analytic tail from 256, uniform exact range below it.
    assert 9*(3*256+4)*9 <= 256**2 and 29*258 < 2**256
    assert 12*256**3 < 2**(256//6) and R(257, 256)**18 < 2
    assert (257*258) < 2*256**2 and 256+4 < 2**(256//2)
    assert 4*(4*256**3)**2 < 2**(2*256**2)
    assert R(257, 256)**6 < 2
    assert all(projective_generic(B, B+1) for B in range(36, 256))
    assert tuple(p for p in sieve(2**19) if p < 8192) == tuple(prime_list(8191))
    remaining = set()
    for B in range(2, 36):
        for n in range(3, B+2):
            if not projective_generic(B, n):
                remaining.add((B, n))
    assert all((32769**(n-1)) >= 2**(B+1) for B, n in remaining)
    return remaining


def projective_candidates():
    remaining = all_projective_ranges()
    for r in sieve(32768):
        q = r
        while q <= 32768:
            M, n = q*q, 3
            while M < 2**36:
                B = M.bit_length()-1
                if (B, n) in remaining:
                    yield n, q, r
                M *= q
                n += 1
            q *= r


def residue_counts(N, S):
    # Number of residues with gcd equal to each divisor of N.
    rows = {1:1}
    for p in S:
        w = primary(N, p)
        if w == 1:
            continue
        vals = [(w, 1)]
        x = w
        while x > 1:
            x //= p
            vals.append((x, w//x-w//(p*x)))
        rows = {a*b:u*v for a, u in rows.items() for b, v in vals}
    assert max(rows) == N and sum(rows.values()) == N
    return rows


def affine_projective(N, M, U):
    # U is the current upward-closed list of allowed divisibility generators.
    cost = R(1, max(1000, M-2))+R(1, 2*1000**2)
    for p in sieve(1000):
        v = p-1
        for a in range(2, 33):
            v *= p**(a-1)*(p**a-1)
            if v % N == 0 and (p**a-1)//(p-1) >= M:
                break
        else:
            a = 33
        if all(p**a % u for u in U):
            cost += R(1, p**a)
    return cost


def gaussian(n, q, j):
    num = prod(q**n-q**i for i in range(j))
    den = gl_order(j, q)
    assert not num % den
    return num//den


def simple_torus(n, q, S, r):
    # Primes in a single large irreducible block.
    tor = []
    for p in S:
        if p in (2, r):
            continue
        j = next(i for i in range(1, n+1) if pow(q, i, p) == 1)
        if 2*j > n:
            div = (q-1)*gcd(q-1, n)
            num = (q**j-1)*j*gl_order(n-j, q)
            assert num % div == 0
            tor.append((p, num//div))
    return tor


def projective_indices(n, q, r, total=False, compressed=False):
    N, M, V, D, S = large_psl(n, q, r)
    pars = [gaussian(n, q, i) for i in range(1, n//2+1)]
    assert all(N % g == 0 for g in pars)
    tor = simple_torus(n, q, S, r)
    assert all(not N % w for p, w in tor)
    powers = []
    h = M
    while h > 1:
        h //= r
        powers.append(h)
    assert all(u*r <= M for u in powers)
    assert not D % (V*(V-1))

    regular_bound = 1 if (n, q) == (4, 2) else (q**(n-2) if n >= 4 else max(1, (q-1)//2))
    E = M-q if n >= 4 else q
    mparts = [max(ceil_div(E, y-1), ceil_div(y-1, M//y-1)) for y in powers if y >= r*r]
    def checktrans(b):
        if not b%M and b//M >= regular_bound:
            return True
        if not mparts:
            return False
        return b//M >= min(mparts)

    @cache
    def irreducible(g):
        if g < M or g % r:
            return False
        if (g//M)*M*(M-1) < g*(M-M//r):
            return False
        if any(g*(M-y) % (M*(M-1)) == 0 for y in powers):
            return True
        k = gcd(g, V)
        # One of the point orbits has at most V/2 points.
        return any(g*(V*i//k)*(V*i//k-1) % (V*(V-1)) == 0 for i in range(1, k//2+1))

    @cache
    def sylow_min(h, p, w):
        options = [h//u for u in divisors(gcd(h, w)) if h//u % p == 1]
        if not options:
            return h+1
        return min(options)*(primary(h, p)-1)

    def ok(b):
        if b < M:
            return False
        if any(b % x == 0 for x in pars):
            return True
        if not compressed and not checktrans(b):
            return False
        if not irreducible(gcd(b, D)):
            return False
        if compressed:
            return True
        h = N//b
        return 1+sum(sylow_min(h, p, w) for p, w in tor if h % p == 0) <= h

    mod = gcd(N, D) if compressed else N
    A = residue_counts(mod, S)
    X = []
    for b in sorted(A):
        if not total and any(b % u == 0 for u in X):
            continue
        if ok(b):
            X.append(b)
    U = minimal(X) if total else tuple(X)
    W = R(sum(v for d, v in A.items() if any(d % u == 0 for u in U)), mod)
    if compressed:
        W += sum(R(1, g) for g in pars if not subsumed([g], U))
        U = minimal(U+tuple(pars))
    assert subsumed(pars, U)
    return W, U, tuple(X)


def psl_repeated_constant(M, S):
    b = max(10, M.bit_length()+1)
    return prod(R(29*b, p.bit_length()-1) for p in S)


def projective_stage(n, q, r):
    N, M, V, D, S = large_psl(n, q, r)
    B = M.bit_length()-1
    C = psl_repeated_constant(M, S)
    t = threshold(C, max(14, B+2))
    P = product_limit(t)
    affine = R(B+4, M)
    A = rankin_product(tuple(p for p in S if D % p == 0))/isqrt(M)
    if (A+affine)*P <= 1:
        return 1, None
    h = gcd(N, D)
    vals = residue_counts(h, S)
    m0 = R(sum(v for k, v in vals.items() if k >= M), h)
    if (m0+affine)*P <= 1:
        return 2, None
    U = minimal(k for k in vals if k >= M)
    m1 = m0+affine_projective(N, M, U)
    if m1*P <= 1:
        return 3, None
    W1, U1, _ = projective_indices(n, q, r, compressed=True)
    if (W1+affine_projective(N, M, U1))*P <= 1:
        return 4, None
    assert n < 10
    W, U, _ = projective_indices(n, q, r)
    W += affine_projective(N, M, U)
    if W*P <= 1:
        return 4, None
    return 5, (W, C, t)


def higher_scan():
    stats = Counter()
    residual = {}
    seen = set()
    for n, q, r in projective_candidates():
        assert (n, q) not in seen
        seen.add((n, q))
        stage, data = projective_stage(n, q, r)
        stats[stage] += 1
        if data:
            residual[n, q] = data
    print("Projective finite ranges", len(seen), stats)
    assert stats == {1:3775, 2:200, 3:13, 4:21, 5:14} and len(seen) == 4023
    return residual



def merged_cost(P, roots):
    return prod((R(q-1, 1)/(q-b) for q, b in zip(P, roots) if q > 2), start=R(1))


def merged_order_check(D, P, bases, arithmetic=False, forbid21=False):
    """Certify the merged comparison, with the prime 2 entirely in the shared coordinate."""
    assert P[0] == 2 and bases[0] == 2
    assert all(1 <= b < p for p, b in zip(P[1:], bases[1:], strict=True))
    assert all(s == prod(primary(s, p) for p in P) for s in D)
    H = dict(zip(P, bases, strict=True))
    def base(x):
        return prod((H[p]**exponent(x, p) for p in P), start=R(1))
    odd = {s:s//primary(s, 2) for s in D}
    G = {s:base(s) for s in D}
    V = sorted(D, key=lambda x:(-G[x], -odd[x]))
    coords = sorted(set(d for y in odd.values() for d in divisors(y)))
    phi_r = {d:R(d)/base(d)*prod(1-R(H[p])/p for p in P if p != 2 and d % p == 0) for d in coords}
    A = lcm(*(x.denominator for x in G.values()))
    B = lcm(*(x.denominator for x in phi_r.values()))
    m = A*B
    rows = {s:{d:int(B*phi_r[d])*int(A*G[s]) for d in divisors(odd[s])} for s in V}
    assert all(sum(v.values()) == m*s for s, v in rows.items())
    suffix = [None]*len(V)
    rem = {}
    for i in reversed(range(len(V))):
        rem.update(rows[V[i]])
        suffix[i] = tuple(rem.items())
    def target(S):
        seen = {}
        for s in S:
            for d, v in rows[s].items():
                seen[d] = max(v, seen.get(d, 0))
        return ceil_div(sum(seen.values()), m)
    count = 0
    more = []
    def visit(S, i, w, F, lb, sub):
        nonlocal count
        count += 1
        t = lb*m
        if t < w:
            t = best_bonferroni(S)*m
            if t < w:
                more.append(tuple(sorted(S)))
                assert arithmetic, (S, w, t, m)
                t = ceil_div(w, m)*m
        for j in range(i, len(V)):
            s = V[j]
            if odd[s] in F:
                continue
            if w < t and w+sum(v for d, v in suffix[j] if d not in F) <= t:
                break
            extra = s-sum(gcd(s, v) for v in sub)
            sub2 = sub+(s,) if extra > 0 else sub
            visit(S+(s,), j+1, w+sum(v for d, v in rows[s].items() if d not in F),
                  F|rows[s].keys(), lb+max(extra, 0), sub2)
    visit((), 0, 0, set(), 0, ())
    case = FamilyProof(None, None, target, forbid21)
    for S in sorted(more, key=lambda U:(len(U), U)):
        assert case.prove(S), (S, target(S))
    return count, len(more), case.nodes



def sparse_support():
    # The displayed estimates are proved for every k. Check base cases,
    # monotonicity ratios, and finite cross-checks of the formula.
    assert 29*11 < 2**10 and R(12, 11) < 2
    assert 8*160**2 < 2**(160//4) and R(161, 160)**8 < 2
    assert 2**18 == 512**2 and 28+2 < 512
    assert R(7, 5)*40+R(6, 4) < 65
    for k in range(1, 21):
        t = 40*(k+1)**2
        B = 6*(isqrt(k-1)+1)+4*k.bit_length()+18
        assert B >= 28 and product_limit(t) < 65*(k+1)**2
        assert (29*(k+10))**k <= 2**(10*k*k)
        assert 4*k*(k+10) > k
        assert 10*k*k+3*k <= t//4
        assert (4*t**2+2*t*2**(3*k+t//2))*2**(10*k*k) < 2**t


def full_projective_orders(n, q):
    r = next(factors(q))
    assert primary(q, r) == q
    N, M, V, D, P = large_psl(n, q, r)
    W, U, X = projective_indices(n, q, r, total=True)
    T = simple_torus(n, q, P, r)
    # Impose Sylow congruences also on the possibly reducible orders.
    def keep(h):
        return all(h % p or any(h//u % p == 1 for u in divisors(gcd(h, w))) for p, w in T)
    orders = tuple(N//x for x in X if keep(N//x))
    assert len(set(orders)) == len(orders) and all(0 < s < N and N % s == 0 for s in orders)
    return orders, P, W+affine_projective(N, M, U)


def mixed_seven_groups():
    # A7, A8 and three linear groups. No centralizer of a 7-element
    # contains an element of order 3. Check all allowed orders together.
    orders = set()
    for n in (7, 8):
        for h in alternating_orders(n)[:-1]:
            if all(h % p or any(h//u % p == 1 for u in divisors(gcd(h, w)))
                   for p, w in ((5, 5*4*factorial(n-5)//2), (7, 7*6*factorial(n-7)//2))):
                orders.add(h)
    for n, q in ((3, 2), (4, 2), (3, 4)):
        D, S, W = full_projective_orders(n, q)
        assert (7, 21) in simple_torus(n, q, S, 2)
        orders.update(D)
    P = (2, 3, 5, 7)
    b = (2, R(7, 5), 2, R(13, 5))
    C = merged_cost(P, b)
    assert C == R(25, 11) and 40 not in orders
    trials = [merged_order_check(tuple(sorted(orders)), P, b, True, True)]
    for name, N, *_, index_list in MODEL_ROWS:
        if max(factors(N)) <= 7:
            trials.append(merged_order_check(tuple(map(int, index_list.split())), P, b, True))
    assert len(trials) == 7
    print("Mixed 2357 comparison", len(orders), "orders, family/branch counts", trials)
    # Adversarial case for the triple argument. A pair-intersection
    # pattern survives arithmetic without the normalizer information.
    assert {4, 5, 6, 7, 9} <= orders
    try:
        merged_order_check((4, 5, 6, 7, 9), P, b, True, False)
    except AssertionError as e:
        assert e.args[0][0] == (4, 5, 6, 7, 9)
    else:
        raise AssertionError("Expected the special triple to be necessary for this bound")
    costs = []
    for p in prime_list(399):
        if p < 11:
            continue
        S = prime_list(p-1)
        P0, E = geometric(S), coprime_terms(S, p)
        cost = max(P0/(p-1), P0*E+(P0-1)/(p-1))
        if p == 13:
            assert order_mod(3, p) == 3
            # One zero-layer member and no pure 3-power. If 2p and 3p
            # occur, all zero-layer members are multiples of 6.
            missing = P0*(E+R(1, 12))-R(1, 12)-R(1, 18)-R(1, 3*p)
            both = P0*(E-R(1, 54))+(P0-1)/12
            cost = max(P0/12, P0*(E+R(1, 36)), missing, both)
        costs.append((cost, p))
    assert max(costs) == (R(7, 16), 11) and C*max(costs)[0] < 1 and C < 26


@cache
def external_sparse():
    # q^j <= 2^30, q<=499. For a fixed q list only prime divisors
    # of q^j-1 and charge each (p,q) at its first occurrence.
    grid = 10**13
    cutoff = 2**30
    top = 2**19
    extras = defaultdict(int)
    baseline = ceil_div(grid, 2*499**2)
    for q in sieve(499):
        baseline += ceil_div(grid, cutoff)
        z = q**3
        seen = set()
        while z <= cutoff:
            for p in bounded_factors(z-1):
                if q < p < top and p >= 11 and p not in seen:
                    extras[p] += ceil_div(grid, z)
                    seen.add(p)
            z *= q
    P = grid
    rows = []
    for p in sieve(top):
        prev = P
        P = ceil_div(P*p, p-1)
        if p >= 11:
            E = baseline+extras.get(p, 0)+ceil_div(grid, p-1)
            rows.append((p, P, prev*E))
            if p < 200:
                assert R(P, grid) >= geometric(prime_list(p))
                assert R(E, grid) >= R(1, p-1)+sum(R(1, q**order_mod(q, p)) for q in prime_list(p-1))
    return grid, tuple(rows)


def higher_finite():
    sparse_support()
    residual = higher_scan()
    mixed_seven_groups()
    done = {(3, 2), (4, 2), (3, 3), (3, 4)}
    table = (
        (3, 5, 6, 5, 50, 478, 15),
        (3, 7, 6, 5, 64, 967, 15),
        (3, 8, 6, 5, 93, 1834, 15),
        (3, 9, 23, 20, 145, 5846, 19),
        (4, 3, 5, 4, 104, 3699, 14),
        (4, 4, 23, 20, 342, 57193, 19),
        (5, 2, 4, 3, 111, 6057, 15),
        (6, 2, 23, 20, 485, 143976, 19),
        (7, 2, 26, 25, 810, 205477, 32),
        (5, 3, 26, 25, 433, 48887, 27),
    )
    grid, rows = external_sparse()
    for n, q, a, b, length, nodes, t in table:
        D, S, W = full_projective_orders(n, q)
        assert len(D) == length and W == residual[n, q][0]
        bases = (2,)+tuple(R(p*b, a) for p in S[1:])
        assert merged_order_check(D, S, bases) == (nodes, 0, 0)
        C = merged_cost(S, bases)
        assert t == threshold(C) and C*external_limit(t) < 1 and max(S) < 2**t
        if W*product_limit(t) > 1:
            assert t <= 19
            for p, P, c in rows:
                if p >= 2**t:
                    break
                assert (W.numerator*P <= grid*W.denominator or
                        (p > max(S) and C.numerator*c <= grid**2*C.denominator)), (n, q, p)
        assert (n, q) not in done
        done.add((n, q))
    assert set(residual) == done
    print("All 14 residual projective cases passed,", sum(t[-2] for t in table), "merged nodes")


# The classification-free four-prime proof.
def double_fives(n):
    """Pairs of cyclic subgroups with nonidentity type (5,5) up to conjugacy."""
    assert n in (10, 12)
    x = bytes((1, 2, 3, 4, 0, 6, 7, 8, 9, 5, *range(10, n)))
    pad = bytes(256-n)
    one = bytes(range(n))

    def power(u, i):
        v = one
        for _ in range(i):
            v = v.translate(u+pad)
        return v

    def canon(v):
        return min(power(v, i) for i in range(1, 5))

    def maps(a):
        return a+pad, perm_inverse(a)

    def conjugate(f, h):
        return f[1].translate(h+pad).translate(f[0])

    def image(a, blocks):
        u, v = (tuple(sorted(a[t] for t in z)) for z in blocks)
        return (u, v) if u < v else (v, u)

    normalizer = []
    for i, j, flip, k, tail in product(range(5), range(5), range(2), range(1, 5),
                                       permutations(range(10, n))):
        y = bytes([(k*t+i) % 5+5*flip for t in range(5)] +
                  [(k*t+j) % 5+5*(1-flip) for t in range(5)]+list(tail))
        assert sorted(y) == list(one) and canon(conjugate(maps(y), x)) == x
        normalizer.append(y)
    assert len(set(normalizer)) == len(normalizer) == 200*factorial(n-10)

    def forbidden(t):
        v = 0
        for a in range(n):
            if (v >> a) & 1:
                continue
            u, k = a, 0
            while not (v >> u) & 1:
                v |= 1 << u
                k += 1
                u = t[u]
            if k in (7, 11):
                return True
        return sum(i != z for i, z in enumerate(t)) in (3, 5) and power(t, 15) == one

    def pair_group(y):
        seen = {one}
        seq = [one]
        gs = (x+pad, y+pad)
        for h in seq:
            for a in gs:
                b = h.translate(a)
                if b not in seen:
                    if forbidden(b):
                        return None
                    seen.add(b)
                    seq.append(b)
        return frozenset(seen)

    done, allowed = set(), set()
    sizes, raw = Counter(), Counter()
    reps, lengths = [], {}
    for block in combinations(range(n), 10):
        for A0 in combinations(block[1:], 4):
            A = (block[0],)+A0
            B = tuple(t for t in block if t not in A)
            if (A, B) in done:
                continue
            orbit = {image(a, (A, B)) for a in normalizer}
            assert not done & orbit
            done.update(orbit)
            fix = [maps(a) for a in normalizer if image(a, (A, B)) == (A, B)]
            assert len(orbit)*len(fix) == len(normalizer)
            seen = set()
            for u, v in product(permutations(A[2:]), permutations(B[1:])):
                y = perm_product(bytes(cycle(n, [*A[:2], *u])), bytes(cycle(n, [B[0], *v])))
                assert canon(y) == y
                if y in seen:
                    continue
                Y = {canon(conjugate(f, y)) for f in fix}
                assert not seen & Y
                seen.update(Y)
                H = pair_group(y)
                order = len(H) if H else 0
                raw[order] += len(orbit)*len(Y)
                sizes[order] += 1
                if H:
                    U = {canon(conjugate(maps(a), y)) for a in normalizer}
                    assert len(U) == len(orbit)*len(Y) and not U & allowed
                    allowed.update(U)
                    for w in U:
                        for i in range(1, 5):
                            lengths[power(w, i)] = order
                    reps.append((y, H))
            assert len(seen) == 144
    assert len(done) == comb(n, 10)*126 and sum(raw.values()) == 144*len(done)
    assert len(allowed)+raw[0] == sum(raw.values()) and len(lengths) == 4*len(allowed)
    if n == 10:
        assert sizes == {0:110, 5:1, 60:2, 80:2, 360:2, 960:5}
        assert raw == {0:17493, 5:1, 60:75, 80:75, 360:125, 960:375}
    else:
        assert sizes == {0:3167, 5:1, 60:5, 80:2, 360:6, 960:5, 1920:2, 11520:10}
        assert raw == {0:1194103, 5:1, 60:275, 80:75, 360:625, 960:375, 1920:300, 11520:1750}

    def send_to_x(y):
        pts = []
        for i in range(n):
            if i in pts or y[i] == i:
                continue
            for _ in range(5):
                pts.append(i)
                i = y[i]
        pts.extend(t for t in range(n) if t not in pts)
        assert sorted(pts) == list(one)
        f = maps(perm_inverse(bytes(pts)))
        assert conjugate(f, y) == x
        return f

    def imprimitive(H):
        # Connected components of the orbital graph of the pair {0,i}.
        for i in range(1, n):
            classes = [{u} for u in range(n)]
            for h in H:
                a, b = h[0], h[i]
                if classes[a] != classes[b]:
                    joined = classes[a] | classes[b]
                    for z in joined:
                        classes[z] = joined
                    if len(joined) == n:
                        break
            else:
                assert 1 < len(classes[0]) < n
                return True
        return False

    types = Counter()
    for y, H in reps:
        if y == x:
            continue
        inner = allowed & H
        # The chosen pair generates the largest subgroup among all pairs
        # of order-5 groups inside the putative simple group.
        extra = [z for z in allowed-H if lengths[z] <= len(H)]
        for a in sorted(inner):
            f = send_to_x(a)
            extra = [z for z in extra if lengths.get(conjugate(f, z), len(H)+1) <= len(H)]
            if not extra:
                break
        assert not extra
        if len({t[0] for t in H}) != n:
            types['intransitive'] += 1
        elif imprimitive(H):
            types['imprimitive'] += 1
        else:
            assert len(H) in (60, 360)
            if len(H) == 360:
                assert any(lengths[z] == 60 for z in inner)
            types[len(H)] += 1
    assert types == ({'intransitive':1, 'imprimitive':7, 60:1, 360:2} if n == 10
                     else {'intransitive':17, 'imprimitive':13})
    print("Double 5-cycles, degree", n, "raw", sum(raw.values()), "classes", sum(sizes.values()),
          "surviving distinct pair classes", len(reps)-1)


def residual_four():
    double_fives(10)
    double_fives(12)
    assert [v for v in divisors(12) if v % 5 == 1] == [1, 6]
    assert [v for v in range(7, 13) if set(factors(v)) <= {2, 3, 5}] == [8, 9, 10, 12]
    assert all(7 <= m < 2*5 for m in (7, 8, 9))
    for S, banned, want in (
        ((3, 5, 7, 11), (), R(77, 96)),
        ((2, 5, 7, 11), (2, 4), R(41, 48)),
        ((2, 3, 7, 11), (2, 3, 4, 6, 8), R(53, 60)),
    ):
        assert best_compatible(tail_classes(S, 2, banned)) == want < 1
    assert geometric((2, 3, 7, 11))*density([8, 14]) == R(11, 16)
    assert geometric((2, 3, 11))/6 == R(11, 20)
    assert geometric((2, 3, 5))/10 == R(3, 8)
    assert geometric((2, 3, 5))*(R(1, 12)+density((2, 3))/10) == R(9, 16)
    assert best_compatible(tail_classes((2, 3, 5, 11), 22)) == R(241, 360) < R(3, 4)

    # A local action killing the largest prime forces the indicated
    # lower bound on the prime-to-p part of EVERY index in the fiber.
    lists = support_maximal()
    boosts = {X:marked_extra(X)[0] for X in lists}
    for p, expected in ((7, R(1783, 2520)), (11, R(121, 192))):
        P = (2, 3, 5, p)
        cap = p*max(30, 5*12)
        D = [d for d in small_smooth(P, cap+1) if d//primary(d, p) >= 13]
        # Check the enumeration within each exact prime support also by
        # factoring off the p-coordinate before forming the supports.
        by_support = defaultdict(list)
        for d in D:
            by_support[support_mask(d, P)].append(d)
        for k in range(1, 16):
            core = [d for d in small_smooth(P[:-1], 61)
                    if d >= 13 and support_mask(d, P) == k % 8]
            assert minimal(by_support[k]) == tuple(t*(p if k >= 8 else 1) for t in minimal(core))
        bounds = []
        for A in lists:
            U = [d for d in D if support_mask(d, P) in A]
            bounds.append(geometric(P)*delta(U, CHANGE_5)+(boosts[A] if p == 7 else 0))
        assert max(bounds) == expected < R(3, 4)
    # For p>=13 replace p by 13, using the threshold 13 on the entire index.
    S = (2, 3, 5, 13)
    U = [d for d in small_smooth(S, max(prod(S), 12*13)+1) if d >= 13]
    v = max(geometric(S)*delta((d for d in U if support_mask(d, S) in X), CHANGE_5)
            for X in lists)
    assert v == R(35, 48) < R(3, 4)
    print("Four primes without classification passed independently of the three-prime kernel bounds")


@cache
def maximal_supports(k):
    # A maximal intersecting family of nonempty supports is upward closed
    # and picks exactly one from each complementary pair.
    full = (1 << k)-1
    def visit(chosen, remaining):
        if not remaining:
            yield tuple(sorted(chosen))
            return
        i = min(remaining, key=lambda a:(a.bit_count(), a))
        for j in (i, full ^ i):
            if all(j & v for v in chosen):
                more = {v for v in remaining if v & j == j}
                opposite = {v ^ full for v in more}
                assert j in more and opposite <= remaining and not more & opposite
                yield from visit(chosen | more, remaining-more-opposite)

    out = tuple(visit({full}, set(range(1, full))))
    assert len(set(out)) == len(out)
    assert all(len(A) == 1 << (k-1) and all(a & b for a, b in combinations(A, 2)) for A in out)
    return out


def supported_generators(S, threshold, absent=(), ignored=()):
    # Use the threshold on the part away from the ignored primes.
    rest = tuple(q for q in S if q not in ignored)
    limit = max(prod(rest), max(rest)*max((threshold-1, *absent)))*prod(ignored)
    D = {x for x in small_smooth(S, limit+1)
         if x//prod(primary(x, q) for q in ignored) >= threshold and x not in absent}
    return tuple((d, support_mask(d, S)) for d in sorted(D)
                 if all(d % (q*q) or d//q not in D for q in S))


def five_threshold(S, threshold, absent=(), ignored=()):
    rows = supported_generators(S, threshold, absent, ignored)
    return geometric(S)*max(delta((d for d, j in rows if j in X), CHANGE_5)
                             for X in maximal_supports(5))


def five_without_core():
    assert set(maximal_supports(4)) == set(support_maximal())
    all5 = maximal_supports(5)
    assert len(all5) == 81
    for S, banned, want in (
        ((3, 5, 7, 11, 13), (), R(1001, 1152)),
        ((2, 5, 7, 11, 13), (2, 4), R(569, 576)),
        ((2, 3, 7, 11, 13), (2, 3, 4, 6, 8, 12), R(461, 480)),
        ((2, 3, 11, 13, 17), (2, 3, 4, 6, 8), R(3293, 3840)),
    ):
        W = tail_classes(S, 2, banned)
        assert max(sum(W[k] for k in X) for X in all5) == want < 1

    assert geometric((2, 3, 7, 11, 13))*density((8, 14)) == R(143, 192)
    assert geometric((2, 3, 11, 13))/6 == R(143, 240)
    # No index 12 without 5 in this case.
    assert (11-1)//2 == 5 and 12*11-1-12*10 == 11
    assert [i for i in divisors(44) if i % 3 == 1 and 2*i+3 <= 11] == [1, 4]
    assert 2*4+3 == 11
    S = (2, 3, 5, 11, 13)
    assert five_threshold(S, 13, ignored=S[-2:]) == R(1573, 2304) < R(3, 4)
    assert five_threshold(S, 23) == R(11431, 15840) < R(3, 4)
    assert five_threshold((2, 3, 5, 13, 17), 23) == R(16181, 23040) < R(3, 4)
    # In a degree m<=21, only consider the largest prime r>=11 in the image.
    seen = []
    for m in range(11, 22):
        if 7 in factors(m):
            continue
        r = max(prime_list(m))
        assert m < 2*r
        if m == r:
            assert geometric((2, 3, 5, 13))/10 == R(13, 32)
            continue
        assert m % r
        P = geometric((2, 3, 5, 13 if r == 11 else 11))
        bound = P*(density(comb(m, i) for i in range(1, m-r+1))+density(factors(m))/(r-1))
        seen.append((m, r, bound))
    assert seen == [(12, 11, R(39, 64)), (15, 13, R(209, 480)), (16, 13, R(143, 320)),
                    (18, 17, R(77, 192)), (20, 19, R(11, 32))]
    P = geometric((2, 3, 5, 13))
    assert max(v for _, _, v in seen) < R(3, 4)
    assert max(P/10, (P-1)/10+max((P-1)/12, P/23)) == R(539, 960) < R(3, 4)
    print("Five-prime residual descent, 81 support families, all sets without 2357 passed")


def bad_seven_merge():
    # An actual A7 obstruction to sending both 5 and 7 into the 2-coordinate.
    z = (1, 2, 3, 4, 5, 6, 0)
    one = tuple(range(7))
    Z = [one]
    for _ in range(6):
        Z.append(compose(z, Z[-1]))
    assert len(set(Z)) == 7 and compose(z, Z[-1]) == one
    union = set()
    for size, w, generators in (
        (4, 0, [(0, 1, 3, 2, 4, 6, 5), (0, 4, 5, 6, 1, 3, 2)]),
        (5, -1, [(1, 2, 4, 3, 5, 0, 6)]),
        (7, 0, [z]),
        (9, -4, [(0, 1, 3, 6, 4, 5, 2), (4, 1, 2, 3, 5, 0, 6)]),
    ):
        assert all(sorted(g) == list(one) and even(g) for g in generators)
        H = [one]
        for x in H:
            for g in generators:
                y = compose(g, x)
                if y not in H:
                    H.append(y)
        assert len(H) == size and all(compose(x, y) in H for x in H for y in H)
        union.update(compose(Z[w], x) for x in H)
    n = factorial(7)//2
    assert len(union) == 19 < n*delta([n//s for s in (4, 5, 7, 9)], ((5, 2), (7, 2))) == 20
    print("A7 negative control, actual union 19 versus 20 for the cheaper simultaneous change")


def affine_eight():
    # All affine structures on eight points, by sending the first
    # affine basis to the first four letters in a labeling.
    m = 8
    one = bytes(range(m))
    x = bytes(cycle(8, list(range(7))))
    pad = bytes(256-m)

    def structure(a):
        return frozenset(pack((a[i], a[j], a[k], a[l]))
                         for i, j, k, l in combinations(range(m), 4) if not i ^ j ^ k ^ l)

    def preserves(g, S):
        return all(pack(g[i] for i in bits(h)) in S for h in S)

    # Any ordered triple of distinct points may be prescribed since
    # its two differences are independent. Of the five other points
    # four may serve as the final basis point.
    structures = Counter(structure((0, 1, 2)+a) for a in permutations(range(3, 8)))
    assert len(structures) == 30 and set(structures.values()) == {4}
    family = tuple(S for S in structures if preserves(x, S))
    assert len(family) == 2

    def canon(g):
        v = [g]
        for _ in range(5):
            v.append(v[-1].translate(g+pad))
        assert v[-1].translate(g+pad) == one
        return min(v)

    all7 = {bytes(cycle(m, A[:2]+w)) for A in combinations(range(m), 7)
            for w in permutations(A[2:])}
    assert len(all7) == 960 and all(canon(g) == g for g in all7)
    normalizer = [bytes((*((a*i+b) % 7 for i in range(7)), 7)) for a in range(1, 7)
                  for b in range(7)]
    assert len(set(normalizer)) == 42
    def conjugate(g, z):
        return perm_inverse(g).translate(z+pad).translate(g+pad)
    assert all(canon(conjugate(g, x)) == x for g in normalizer)
    results = Counter()
    while all7:
        y = min(all7)
        orbit = {canon(conjugate(g, y)) for g in normalizer}
        assert orbit <= all7 and len(orbit)*sum(canon(conjugate(g, y)) == y
                                               for g in normalizer) == len(normalizer)
        all7 -= orbit
        common = sum(preserves(y, S) for S in family)
        results[common] += 1
        if common:
            continue
        # Find a forbidden word, not just a failure of a guessed model.
        H = {one}
        seq = [one]
        for z in seq:
            if sum(i != v for i, v in enumerate(z)) == 5:
                z2 = z.translate(z+pad)
                if z2.translate(z2+pad).translate(z+pad) == one:
                    break
            for g in (x, y):
                t = z.translate(g+pad)
                if t not in H:
                    seq.append(t)
                    H.add(t)
        else:
            raise AssertionError("an unaccounted pair of 7-cycles")
    assert results == {0:25, 1:4, 2:2}
    print("Pairs of 7-subgroups on eight letters by number of common structures", results)



def five_structure():
    bad_seven_merge()
    affine_eight()
    # Enumerate subdegrees in the primitive cases, including all those
    # not excluded until the coprime-neighbor test.
    def sequences(n, q, V):
        ps = (2, 3, 5) if q == 5 else FOUR
        candidates = [i for i in range(q, n) if set(factors(i)) <= set(ps) and i not in V]
        def extend(s, start):
            if s == 0:
                yield ()
            for j in range(start, len(candidates)):
                k = candidates[j]
                if k > s:
                    break
                for W in extend(s-k, j):
                    yield (k,)+W
        return tuple(extend(n-1, 0))

    def survive(X):
        return len(X) < 2 or not any(all(k == j or gcd(v, u) == 1 for k, v in enumerate(X))
                                     for j, u in enumerate(X))
    data = (
        (15, 5, (), ()),
        (18, 5, ((5, 6, 6), (5, 12)), ()),
        (15, 7, ((7, 7), (14,)), ((7, 7), (14,))),
        (24, 7, ((7, 7, 9), (7, 8, 8), (7, 16), (8, 15), (9, 14)), ()),
        (30, 7, ((7, 7, 7, 8), (7, 7, 15), (7, 8, 14), (8, 21), (9, 10, 10),
                 (9, 20), (14, 15)), ((7, 8, 14),)),
    )
    for n, q, want, residual in data:
        raw = sequences(n, q, (8, 9) if q == 5 else (12,))
        assert raw == want and tuple(X for X in raw if survive(X)) == residual
    assert [i for i in range(1, 8) if 14*i % 8 == 0] == [4]
    assert 8*7 == 4*14 and 8*7//14 == 4 and 1+14 == 30//2
    for m in (16, 18, 20, 24, 30):
        blocks = [b for b in divisors(m) if 7 <= b < m and b != 12]
        assert blocks == {16:[8], 18:[9], 20:[10], 24:[8], 30:[10, 15]}[m]
    for m, k, goal in ((8, 4, (8, 28, 70)), (9, 3, (9, 84)),
                       (10, 4, (10, 45, 252)), (15, 2, (15, 21, 35)),
                       (16, 2, (8, 20, 30))):
        vals = [lcm(*(comb(m, i)//gcd(comb(m, i), comb(j, i))
                     for i in range(1, min(j, k)+1))) for j in range(1, m//2+1)]
        assert minimal(vals) == goal
        assert 252 % 42 == 0
        if m == 9:
            assert vals == [9, 36, 84, 126]
    assert [j for j in divisors(168) if j >= 7 and 168//j % 7 == 0] == [8, 12, 24]
    assert [j for j in divisors(24) if j > 1 and j % 7 == 1] == [8]
    assert [j for j in divisors(168) if j > 7 and j % 8 != 0 and j % 7 == 0
            and j % 14 and j % 21] == []
    assert [j for j in divisors(2688) if j >= 7 and j % 2 == 0 and j % 7 in (0, 2, 4)
            and j % 8 and j % 14] == []
    assert [j for j in divisors(2520) if j % 210 == 0 and j <= 360] == [210]
    assert all(v % 2 or min(v, 10-v) in (0, 2, 4) for v in range(11))
    assert 7 % 2 and list(range(2, 9, 2)) == [2, 4, 6, 8]
    assert [order_mod(q, 7) for q in (2, 3, 5)] == [3, 6, 6]
    assert [pow(23, i, 7) for i in range(1, 4)] == [2, 4, 1]
    assert all(gcd(28, t) == 1 for t in (15, 27, 45))
    assert [i for i in divisors(18) if i >= 7] == [9, 18]
    assert all(28 % z for z in (9, 84, 256))
    for L in (168, 1344):
        for r in (5, 7, 23, 7*23, 49*23**3):
            assert gcd(L, 14*r) == 14
        assert gcd(L, 8*23) == 8
    for p in (23, 29, 31):
        S = FOUR+(p,)
        scope = [m for m in range(p, 2*p)
                 if all(set(factors(i)) <= set(S) for i in range(p, m+1))]
        assert scope == ([23, 24, 25] if p == 23 else [p, p+1])
        w, a = ((R(13855, 10000), R(28, 100)) if p == 23 else (R(29, 25), R(1, 6)))
        for m in scope:
            A = [p] if m == p else [m]+[q*p for q in factors(m)]
            assert all(any(comb(m, j) % d == 0 for d in A) for j in range(1, m-p+1))
            assert all(d % 7 for d in A)
            assert geometric(S)*(density(A)*(1+w/7)+a/56)+R(1, 1000) < R(3, 4)

    # Character proof for degree 46: root sums via cyclic convolutions.
    p = 23
    assert 46-17 == 29 and 2*18 > 23 and R(23**2, 46) < 18
    assert 2*23**2*22 % 7 and [a for a in divisors(22) if a % 11] == [1, 2]
    assert [i for i in divisors(46) if i % 2] == [1, 23]
    assert [m for m in range(4, 9) if 7 % (m-1) == 0] == [8]
    for i, j in product(range(2, 12), repeat=2):
        def difference(r):
            return {1:-1, 22:-1, r:1, 23-r:1}
        # Sum over a=1,...,22 of zeta^(a*(e-f)), then divide by 46.
        val = sum(s*t*(22 if x == y else -1) for x, s in difference(i).items()
                  for y, t in difference(j).items())
        assert val == 46*(1+(i == j))
    assert 6**2 > 23 and 2*11-1 == 21
    for sign in (-1, 1):
        assert [b for b in range(-6, 7) if 11*b*b-2*sign*b+21 <= 23] == [0]
    assert [u for u in range(1, 46) if u % p == 22] == [22, 45]
    assert all(u % 11 == 0 or (u-1) % 11 == 0 for u in (22, 45))
    print("Primitive exclusions, sections, 7-mark restrictions and degree 46 passed")


def affine23_price():
    p = 23
    S = (2, 3, 5, 7, p)
    P = geometric(S)
    scale = R(3, 4)
    weight = R(13855, 10000)
    increments = ((56,), (8*5**6,), (8*p**3,), (32*p, 24*p, 40*p, 8*p**2),
                  (16*p,), (8*p,))
    param = [weight]+[R(v, 10**6) for v in (280000, 160000, 61000, 10900, 2650, 120)]+[R(0)]
    assert all(v > u for v, u in zip(param, param[1:]))

    def score(M, t, j):
        assert j in range(1, 8)
        D = tuple(M)
        price = P*delta(D+(8,), CHANGE_5)
        for k in range(7):
            if k:
                D += increments[k-1]
            lower = R(1, t) if k < j else R(1, 2)
            price += (param[k]-param[k+1])*(P*delta(D, CHANGE_5)-scale*lower)
        assert price <= scale, (M, t, j, price)
        return price

    data = [(2, (14,), 7),
            (4, (28, 42, 98, 14*p), 1),
            (4, (28, 42, 14*p), 3),
            (4, (28, 42, 14*7*p, 14*p**2), 4),
            (4, (28, 42, 14*p**2), 5),
            (4, (28, 42, 14*p**3), 6),
            (4, (28, 42), 7)]
    first = [score(M, t, j) for t, M, j in data]
    assert encode(14*5, CHANGE_5) % encode(28, CHANGE_5) == 0
    assert P*delta((28, 42), CHANGE_5) == R(115, 528)
    assert P*delta((8, 28, 42), CHANGE_5) == R(1495, 2112)
    assert P*delta((8, 14), CHANGE_5)+R(47, 34)*(P/14-R(3, 8)) == scale
    # The full set of ordinary divisibility minima of all even
    # multiples of 7 in each of the remaining regimes.
    others = []
    for t in range(6, 162, 2):
        if t//2 not in small_smooth(S, 81):
            continue
        for omit, j in (((), 1), ((7,), 2), ((5, 7), 7)):
            if (j == 1 and t > 14) or (j == 2 and t > 10) or t//2 in omit:
                continue
            cap = max(t//2-1, *omit) if omit else t//2-1
            V = [u for u in small_smooth(S, cap*max(S)+1) if 2*u >= t and u not in omit]
            assert min(V) == t//2
            others.append(score(tuple(14*v for v in minimal(V)), t, j))
    # Tail t>160. The same envelope at 160 works with beta set to zero.
    M = minimal(14*u for u in small_smooth(S, 79*p+1) if u >= 80)
    limit = score(M, 160, 7)+weight*scale/160
    assert limit < scale
    empty = P/8
    for v, B in zip(param[1:], increments):
        empty += v*P*sum(R(1, b) for b in B)
    assert empty < scale
    result = first+[max(others), limit, empty]
    ceilings = [ceil_div(v.numerator*10**8, v.denominator) for v in result]
    assert len(others) == 47 and ceilings == [
        74999723, 74428741, 74985140, 74998467, 74998813, 74999277, 74999392,
        74948384, 65256154, 59487094]
    print("Affine 23 rows, upper bounds in units of 1e-8", len(others), *ceilings)


def marked_arithmetic(p=None, sharpen=False):
    """Nested families in the five-prime descent, excluding affine at 23."""
    S = FOUR if p is None else FOUR+(p,)
    P = geometric(S)
    scale = R(3, 4)
    other = 31 if p == 29 else p
    # In a bound obtained by replacing 'other' by p, beta uses the
    # original, larger possible value of the minimum marked index.
    assert p in (23, 29, None)
    weight = R(13855, 10000) if p == 23 else R(29, 25)
    aug = R(28, 100) if p == 23 else R(1, 6)
    if p is None:
        weight, aug = R(6,5), R(4,25)
    if sharpen:
        assert p is None
        weight, aug = R(9,10), R(1,10)
    assert weight > aug > 0
    # In every row except the separate affine calculation, add the
    # full cost of all further enlargements by the union bound.
    extra_cost = P*aug/(8*5**6) if p != 23 else P*(
        R(16, 100)/(8*5**6)+R(61, 1000)/(8*p**3)+R(109, 10000)*
        (R(1, 32*p)+R(1, 24*p)+R(1, 40*p)+R(1, 8*p**2))
        +R(265, 100000)/(16*p)+R(12, 100000)/(8*p))
    assert extra_cost < R(1, 1000)
    count, results = Counter(), []

    @cache
    def mask(x):
        return support_mask(x, S)

    @cache
    def z(V):
        return P*delta(V, CHANGE_5)

    @cache
    def close(U, V):
        return minimal(U+V)

    @cache
    def row(ignored, threshold, base, omit, full):
        # All d divisible by some base x, with tested part >= threshold,
        # d >= full and d outside omit. Compute exact-support minima.
        # If a test fails every successful multiple must have another
        # factor in the tested coordinates. Only multiply by those.
        buckets = [set() for _ in range(32)]
        visited = set()
        tested = tuple(q for q in S if q not in ignored)
        todo = list(base)
        for x in base:
            assert x >= 1 and set(factors(x)) <= set(S)
        for d in todo:
            if d in visited:
                continue
            visited.add(d)
            core = d//prod(primary(d, q) for q in ignored)
            if core < threshold:
                more = tested
            elif d < full or d in omit:
                more = S
            else:
                buckets[mask(d)].add(d)
                # For another exact support grow by missing primes only.
                # Any other successful multiple of this same support is redundant.
                more = (q for q in S if d % q)
            todo.extend(d*q for q in more)
        return tuple(minimal(V) for V in buckets)

    @cache
    def lists(segments, t=0):
        origins = [row(ign, th, base, omit, 7*t) for ign, th, base, omit in segments]
        return tuple(minimal(x for src in origins for x in src[j]) for j in range(32))

    @cache
    def labels(A):
        return pack(A)

    @cache
    def supports(oblig):
        return tuple(labels(A) for A in maximal_supports(len(S)) if all(i in A for i in oblig))

    def cones(U, V, t, required, unknown=False, extra=False):
        if t and not unknown:
            required = required+(mask(7*t),)
            U = tuple(r if j & mask(t) else () for j, r in enumerate(U))
        a = R(0)
        if t and not unknown:
            a = R(1,t) if p is None else R(primary(t,p), t*other**exponent(t,p))
        b = max(a, R(1, 2)) if extra else a
        worst = R(0)
        # Compare only distinct intersections with the available supports.
        keep = pack(j for j in range(1, 32) if U[j] or V[j])
        for bits0 in {k & keep for k in supports(required)}:
            D1 = minimal(d for j in bits(bits0) for d in U[j])
            if not D1:
                continue   # all marked has a separate bound
            D2 = minimal(d for j in bits(bits0) for d in V[j])
            full = z(close(D1, D2))
            marked = z(D2)
            large = z(close(D2, (56,)))
            score = full+(weight-aug)*(marked-scale*a)+aug*(large-scale*b)+extra_cost
            count['masks'] += 1
            worst = max(worst, score)
        return worst

    special = {1:(), 2:(), 3:(), 4:(), 5:(), 6:(), 7:(7,), 8:(14,),
               9:(9, 84), 10:(10, 45, 42), 12:()}

    def restrict(segments, factors0):
        return tuple((ign, th, minimal(lcm(x, v) for x in base for v in factors0), omit)
                     for ign, th, base, omit in segments)

    def scan(name, unmarked, marked=None, required=(), min_t=2, max_t=160, extra=False):
        # A finite row with max_t<160 explicitly assumes a mark of at
        # most that size. All other rows include no mark and the large tail.
        count['cases'] += 1
        marked = restrict(unmarked if marked is None else marked, (7,))
        U, M = lists(unmarked), lists(marked)
        req = tuple(sorted({mask(x) for x in required}))
        outcomes = []
        if max_t == 160:
            assert not extra
            outcomes.append(cones(U, ((),)*32, 0, req))
            outcomes.append(cones(U, lists(marked, max_t), max_t, req, unknown=True))
        for t in sorted(small_smooth(S, max_t+1)):
            if t < min_t or not any(7*t % d == 0 for d in M[mask(7*t)]):
                continue
            Ut = U
            if t in special:
                Ut = lists(restrict(unmarked, (8, 729, 15625)+special[t]))
            if any(h % 7 and (gcd(h, t) == 1 or all(h % d for d in Ut[mask(h)])) for h in required):
                continue
            if name == '28U' and gcd(t, 28) == 1:
                continue
            outcomes.append(cones(Ut, lists(marked, t), t, req, extra=extra))
        v = max(outcomes)
        results.append((name, v))
        assert v <= scale, (p, name, v)

    def segment(threshold, *base, omit=(), ignore=()):
        return ((ignore, threshold, base or (1,), omit),)

    def action(h, A, low=1, independent=False):
        scan('action'+str(h), segment(low, *A),
             segment(low, *(7*d for d in A)) if independent else None, (h,))

    scan('core', segment(16, 1, omit=(18,), ignore=(7,) if p is None else (7, p)))
    action(7, (7,), independent=True)
    action(8, (8, 28, 70), independent=True)
    if p != 23:
        scan('affine+', segment(8, 8), segment(14, 14), (8,), max_t=14, extra=True)
        scan('affine-', segment(8, 8), segment(14, 14, omit=(70, 98)), (8,))
    action(9, (9, 84))
    action(10, (10, 45, 42))
    scan('early mark', segment(14), max_t=7)
    for v in (W14 if sharpen else (8,10,12,18)):
        scan('14-'+str(v), segment(14, v, 7), segment(14, 7*v, 49), (14,), min_t=7)
    action(15, (15, 21, 35))
    action(16, (8, 14), 16)
    action(16, (8, 20, 30), 16)
    action(18, (9, 84, 256), 18)
    action(20, (10, 45, 42, 512), 20)

    def tail(name, omit, mark_omit=(), req=()):
        a = tuple(omit)+(() if p is None else tuple(i*p for i in range(1, 7)))
        scan(name, segment(21, omit=a), segment(21, omit=a+mark_omit), req)

    action(24, (8, 14, 729), 21)
    action(24, (8, 14, 21), 21)
    tail('no24 or28', (24, 28, 30))
    tail('28U', (24, 30), (105, 126, 189, 315), req=(28,))
    scan("30a",segment(21,10,3,omit=(24,)),required=(30,))
    scan("30b",segment(21,15,21,35,4,omit=(24,)),required=(30,))
    if p is not None:
        scan('large', segment(2*p))
    ceilings = [ceil_div(v.numerator*10**6, v.denominator) for _, v in results]
    if p is None:
        print("Residual ceilings",count,ceilings)
        if sharpen:
            assert count == {"masks":4138, "cases":27}
            assert ceilings == [
                644275,651828,654022,725004,725004,555986,610272,612350,577938,
                531547,607423,578469,552427,483971,481828,517691,624974,602683,
                556447,420352,486737,557737,583635,612405,627435,611204,612504]
            assert all(v <= (730000 if name.startswith("affine") else 660000)
                       for (name,_), v in zip(results, ceilings, strict=True))
            assert (1+weight)*P/7-weight*scale < R(66,100)
            return results
        assert count == {"masks":3792, "cases":23}
        assert ceilings == [
            659798,662557,664470,710899,706766,569212,627292,624852,675950,
            618465,681129,677387,653578,625363,567476,433579,503757,580417,
            617328,646097,647139,629986,640125]
        assert all(v <= (710900 if name.startswith("affine") else 681200)
                   for (name,_), v in zip(results, ceilings, strict=True))
        assert (1+weight)*P/7-weight*scale < R(6812,10000)
        return results
    if p == 23:
        assert ceilings == [
            707547, 709889, 707944, 613238, 676633, 716520, 729483, 669663, 734592,
            726208, 717504, 695951, 611082, 477752, 553164, 651093, 691815, 732834,
            736602, 726250, 707221, 673984]
    else:
        assert ceilings == [
            685878, 688528, 689524, 749605, 749605, 591506, 651943, 663816, 707126,
            646008, 710417, 702730, 681837, 663385, 592301, 455988, 528460, 618507,
            650756, 689083, 700579, 689271, 672006, 550554]
    assert count == ({"masks":18190, "cases":22} if p == 23 else {"masks":17831, "cases":24})
    print("Five-prime rows", p, count, "max ceiling per million", max(ceilings))
    return results




# Symplectic groups. All dimensions below are half the vector dimension.
def sp_order(n, q):
    return q**(n*n)*prod(q**(2*i)-1 for i in range(1, n+1))


@cache
def sp_info(n, q, r):
    assert q == primary(q, r) and n >= 2 and (n, q) != (2, 2)
    M = q**n
    X = M*M-1
    D = M*X//2
    N = sp_order(n, q)//gcd(q-1, 2)
    S = {r}
    for i in range(1, n+1):
        for e in (-1, 1):
            S.update(bounded_factors(q**i+e))
    assert prod(primary(N, p) for p in S) == N
    assert all(not N % p and p <= M+1 for p in S)
    assert N % D == 0 and D % r == 0
    mu = (M+1)//2 if q % 2 else (M//2)*(M//q-1)
    return N, M, X, D, tuple(sorted(S)), mu


def sp_generic(B, n):
    k = max_primes((B+1)*(n+2))
    s = max_primes(3*B+3)
    H = rankin_product(sieve(2**19)[:s])
    W = H/isqrt(2**(B-1))+R(B+3, 2**(B-1))
    C = R((29*max(10, B+1))**k)
    t = threshold(C, max(14, B+1))
    return W*product_limit(t) < 1


def sp_candidates():
    assert 81*(3*256+3) <= 256**2 and 24*256**3 < 2**(256//6)
    assert all(sp_generic(B, B) for B in range(38, 256))
    todo = {(B, n) for B in range(2, 38) for n in range(2, B+1) if not sp_generic(B, n)}
    assert all(65537**n >= 2**(B+1) for B, n in todo)
    for r in sieve(65536):
        q = r
        while q <= 65536:
            M, n = q*q, 2
            while M < 2**38:
                if (M.bit_length()-1, n) in todo and (n, q) != (2, 2):
                    yield n, q, r
                n += 1
                M *= q
            q *= r


@cache
def sp_full(n, q):
    V = sp_order(n, q)
    out = []
    for j in range(1, n+1):
        a = prod(q**(2*n-i)-q**i for i in range(j))
        b = gl_order(j, q)
        assert a % b == 0
        out.append(a//b)
    for i in range(1, n//2+1):
        a = sp_order(i, q)*sp_order(n-i, q)
        assert V % a == 0
        out.append(V//a)
    for t in divisors(n):
        if t > 1:
            a = factorial(t)*sp_order(n//t, q)**t
            assert V % a == 0
            out.append(V//a)
    return minimal(out)


def bounded_order_cost(N, S):
    # Every odd exponent separately bounded. b_p = p*(1-1/(2*k*e_p)).
    assert S[0] == 2 and len(S) >= 2
    k = len(S)-1
    bases = (2,)+tuple(p*(1-R(1, 2*k*exponent(N, p))) for p in S[1:])
    assert all(1 <= b < p for p, b in zip(S[1:], bases[1:], strict=True))
    assert (1+R(1, 2*k))**k-1 < R(2, 3)
    C = prod(R(2*k*(p-1)*exponent(N, p), p) for p in S[1:])
    assert C == merged_cost(S, bases)
    return C


def sp_initial(n, q, r):
    N, M, X, D, S, mu = sp_info(n, q, r)
    B = M.bit_length()-1
    C = prod(R(29*max(10, B+1), p.bit_length()-1) for p in S)
    t = threshold(C, max(14, B+1))
    P = product_limit(t)
    aff = R(B+3, 1 << (B-1))
    W = rankin_product(tuple(z for z in S if D % z == 0))/isqrt(M//2)
    if (W+aff)*P <= 1:
        return 1
    V = residue_counts(D, S)
    W = R(sum(v for i, v in V.items() if 2*i >= M), D)
    if (W+aff)*P <= 1:
        return 2
    U = minimal(i for i in V if 2*i >= M)
    if (W+affine_projective(N, mu, U))*P <= 1:
        return 3
    L = sp_full(n, q)
    assert all(N % m == 0 and m >= mu for m in L)
    cand = []
    for g in sorted(V):
        if 2*g < M or g % r or any(g % k == 0 for k in cand):
            continue
        if q != 2 and (2*g//M)*M*(q-1) < 2*g*(q-q//r):
            continue
        cand.append(g)
    U = minimal(tuple(cand)+L)
    W = density(U)+affine_projective(N, mu, U)
    if W*P <= 1:
        return 4
    if q % 2 or M <= 64:
        return 7
    # Conditional tail given gcd with D, plus a separate charge for L.
    W = sum(R(1, x) for x in L)+affine_projective(N, mu, L)
    for g, v in V.items():
        if 2*g < M or g % r:
            continue
        A = tuple(p for p in S if (D//g) % p)
        low = ceil_div(mu, g)
        missed = sum((R(1, j) for j in small_smooth(A, low)), start=R()) if low > 1 else R()
        assert 0 <= missed <= geometric(A)
        W += R(v, D)*(1-missed/geometric(A))
    if W*P <= 1:
        return 5
    k = threshold(bounded_order_cost(N, S), max(14, B+1))
    if W*product_limit(k) <= 1:
        return 6
    return 7


def sp_tori(n, q, r, S):
    T = []
    for p in S:
        if p in (2, r):
            continue
        j = next(j for j in range(1, n+1) if pow(q, 2*j, p) == 1)
        if 2*j <= n:
            continue
        m = q**j-1 if (q**j-1) % p == 0 else q**j+1
        assert (q**j+1) % p == 0 or j % 2
        w = 2*j*m*sp_order(n-j, q)//gcd(q-1, 2)
        assert primary(m, p) == primary(sp_order(n, q), p)
        T.append((p, w))
    return tuple(T)


def cyclic_normalizers(T, order):
    total = 1
    for p, w in T:
        if order % p == 0:
            z = next((k for k in reversed(divisors(gcd(w, order))) if (order//k) % p == 1), 0)
            if not z:
                return False
            total += (primary(order, p)-1)*(order//z)
    return total <= order


def sp_indices(n, q, r):
    N, M, X, D, S, mu = sp_info(n, q, r)
    h = M//q
    L = sp_full(n, q)
    T = sp_tori(n, q, r, S)
    powers = tuple(z for z in divisors(q) if 1 < z and (q == 2 or z < q))

    def active(b, f):
        if not (2*n <= f < N//b and f % (r-1) == 0):
            return False
        if q != 2 and f*(q-1) > X*(q//r-1):
            return False
        for y in powers:
            if f % (y-1) or (N//b) % (f//(y-1)):
                continue
            if b*f*gcd(2, q-1)*y < X*q*h*h:
                continue
            O, rem = divmod(b*f*(q-1), X*(y-1))
            tor = (q-1)//gcd(q-1, 2*(y-1))
            if rem or O % ((q//y)*tor) or (q == 2 and O % (h*h)):
                continue
            return True
        return False

    def keep(b):
        if b < mu or not cyclic_normalizers(T, N//b):
            return False
        if any(b % d == 0 for d in L):
            return True
        g = gcd(D, b)
        if b % r or 2*g < M:
            return False
        if q % 2 and b % M == 0 and b >= M*h:
            return True  # Includes all possible odd-field cases with f=0.
        if q % 2 and q == r:
            return False
        for z in range(1, 2*g//M+1):
            f = X-(D//g)*z
            assert f >= 0
            if f == 0:
                if q % 2 or (q == 2 and b < 2*h*h):
                    continue
            elif not active(b, f):
                continue
            if q % 2 == 0:
                c = (b//g)*z
                if ((c % (h-1))*(h//2) % (h-1))*(h+1) > c:
                    continue
            return True
        return False

    # All divisors above the cutoff are included, even for the full order lists.
    V = residue_counts(N, S)
    I = []
    full = (n, q) in ((2, 3), (3, 2))
    heads = []
    for b in sorted(V):
        covered = any(b % d == 0 for d in heads)
        if (full or not covered) and (b >= 80000 or keep(b)):
            I.append(b)
            if not covered:
                heads.append(b)
    U = tuple(heads)
    W = R(sum(v for d, v in V.items() if any(d % u == 0 for u in U)), N)
    assert U == minimal(I) and min(U) >= mu and W > 0
    if full:
        assert W == density(U)
    return W+affine_projective(N, mu, U), tuple(N//b for b in I), U


@cache
def product_sieve(t):
    # Product through 2^t, odd-only sieve. Round every partial product up.
    grid = 10**12
    a = bytearray(b'\1')*(1 << (t-1))
    a[0] = 0
    for p in range(3, isqrt(1 << t)+1, 2):
        if a[p//2]:
            j = (p*p)//2
            a[j::p] = bytes(1+(len(a)-1-j)//p)
    P = 2*grid
    for i, bit in enumerate(a):
        if bit:
            P += ceil_div(P, 2*i)
    if t <= 19:
        assert tuple([2]+[2*i+1 for i, bit in enumerate(a) if bit]) == sieve(1 << t)
    return R(P, grid)


def check_external(S, W, C, t):
    assert 2**t > max(S) and t >= 14 and C*external_limit(t) < 1
    if W*product_limit(t) <= 1 or (t <= 23 and W*product_sieve(t) <= 1):
        return
    assert t <= 19
    grid, rows = external_sparse()
    for p, P, c in rows:
        if p >= 2**t:
            break
        assert (W.numerator*P <= grid*W.denominator or
                (p > max(S) and C.numerator*c <= grid**2*C.denominator)), (S, p)


def sp_scan():
    seen, counts, small = set(), Counter(), []
    for n, q, r in sp_candidates():
        assert (n, q) not in seen
        seen.add((n, q))
        i = sp_initial(n, q, r)
        counts[i] += 1
        if i == 7:
            small.append((n, q, r))
        if i == 6:
            assert (n, q) == (7, 2)
    assert len(seen) == 5381 and counts == {1:5052, 2:264, 3:20, 4:18, 5:11, 6:1, 7:15}
    print("Symplectic finite ranges", len(seen), counts)
    rows = []
    for n, q, r in small:
        N, M, X, D, S, mu = sp_info(n, q, r)
        W, orders, U = sp_indices(n, q, r)
        B = M.bit_length()-1
        C = prod(R(29*max(10, B+1), p.bit_length()-1) for p in S)
        t = threshold(C, max(14, B+1))
        if W*product_limit(t) > 1:
            if (n, q) in ((2, 3), (3, 2)):
                Z = (R(5, 4), R(5, 4)) if q == 3 else (R(5, 4), R(5, 3), R(5, 3))
                bases = (2,)+tuple(p/z for p, z in zip(S[1:], Z, strict=True))
                C = merged_cost(S, bases)
                size, nodes = (43, 444) if q == 3 else (131, 25481)
                assert len(orders) == size
                assert merged_order_check(orders, S, bases) == (nodes, 0, 0)
            else:
                C = bounded_order_cost(N, S)
            t = threshold(C, max(14, B+1))
        check_external(S, W, C, t)
        rows.append((n, q, len(U), t, ceil_div(W.numerator*10**6, W.denominator)))
    assert rows == [
        (3, 2, 8, 14, 107652), (4, 2, 10, 23, 27361), (5, 2, 115, 61, 7685),
        (6, 2, 454, 68, 6197), (2, 4, 6, 17, 43600), (3, 4, 60, 55, 8822),
        (2, 8, 19, 23, 16558), (2, 3, 4, 14, 106110), (3, 3, 11, 48, 13476),
        (4, 3, 99, 54, 2762), (2, 9, 11, 40, 4355), (3, 9, 255, 60, 2149),
        (2, 27, 115, 54, 1743), (2, 5, 5, 18, 17633), (2, 7, 10, 41, 11029)]
    assert product_sieve(17)*10**12 == 20992098037658
    assert product_sieve(23)*10**12 == 28395064995604
    print("Symplectic final degrees (rank, field, heads, t, W per million)", rows)





def bad_triangles():
    def cyclic_set(g, p):
        y = one = tuple(range(len(g)))
        H = set()
        for _ in range(p):
            H.add(y)
            y = compose(y, g)
        assert len(H) == p and y == one and even(g)
        return H

    def witness(x, y, p, q, r):
        A, B, D = cyclic_set(x, p), cyclic_set(y, q), cyclic_set(compose(x, y), r)
        inv = tuple(x.index(i) for i in range(len(x)))
        C = {compose(inv, g) for g in D}
        assert len(A & B) == len(A & C) == len(B & C) == 1
        assert not A & B & C and len(A | B | C) == p+q+r-3
        assert p*q*r*density((q*r, p*r, p*q)) == p+q+r-2
        return A, B, C

    def construct(p, q, r):
        t = (p+q-r+1)//2
        assert 1 <= t < p < q < r
        n = p+q-t
        x = cycle(n, list(range(p)))
        y = cycle(n, list(reversed(range(t)))+list(range(p, n)))
        assert sum(i != z for i, z in enumerate(compose(x, y))) == r
        return witness(x, y, p, q, r)

    seen, groups = 0, []
    for p, q, r in combinations(tuple(prime_list(59)[1:]), 3):
        if r < p+q:
            seen += 1
            g = construct(p, q, r)
            if (p, q, r) in ((3, 5, 7), (11, 13, 17)):
                groups.append(g)
    assert len(groups) == 2
    orders = []
    actual = set()
    for U, V in product(*groups):
        orders.append(len(U)*len(V))
        actual.update(product(U, V))
    L = lcm(*orders)
    assert len(actual) == 12*38 and len(set(orders)) == 9
    assert L*density(tuple(L//s for s in orders)) == 13*39

    # Repeated use of the same three primes. Two explicit triangle groups.
    g5 = witness(compose(cycle(5, [0, 1]), cycle(5, [2, 3])), cycle(5, [0, 2, 4]), 2, 3, 5)
    x = tuple(i ^ ((i >> 1) & 1) for i in range(8))
    y = tuple(((i << 1) & 7) | (i >> 2) for i in range(8))
    assert all(f[0] == 0 and all(f[i ^ j] == (f[i] ^ f[j]) for i in range(8) for j in range(8))
               for f in (x, y))
    g7 = witness(x, y, 2, 3, 7)
    for r, (A, B, C), goal in ((5, g5, R(16, 13)), (7, g7, R(36, 31))):
        assert R((r-1)**2, (r-1)**2-(r-2)) == goal
        u = v = h = 1
        for n in range(1, 21):
            u, v, h = 3*u+v+(r-2)*h, 2*v+(r-1)*h, r*h
            ar = sum(phi(2**i)*phi(3**j)*r**(n-i-j) for i in range(n+1) for j in range(n+1-i))
            assert R(ar, u) < goal
            if n <= 4:
                V = set()
                for j in range(n+1):
                    for i in range(n-j+1):
                        V.update(product(*([B]*j+[A]*i+[C]*(n-i-j))))
                assert len(V) == u
                indices = tuple((6*r)**n//(3**j*2**i*r**(n-i-j))
                                for j in range(n+1) for i in range(n-j+1))
                assert (6*r)**n*density(indices) == ar
        assert goal-R(ar, u) < R(1, 1000)
    print("Triangle obstructions", seen, "direct prime triples and both power recurrences")





# Unitary groups. q is the order of the fixed field, n the dimension over F_{q^2}.
def un_order(n, q):
    return q**(n*(n-1)//2)*prod(q**i-(-1)**i for i in range(1, n+1))


def un_vectors(n, q):
    return (q**n-(-1)**n)*(q**(n-1)+(-1)**n)


@cache
def un_standard(n, q):
    L = []
    for j in range(1, n//2+1):
        a = prod(q**(2*i)*un_vectors(n-2*i, q) for i in range(j))
        b = gl_order(j, q*q)
        assert not a % b
        L.append(a//b)
        x = un_order(j, q)*un_order(n-j, q)
        assert un_order(n, q) % x == 0
        L.append(un_order(n, q)//x)
    for k in divisors(n):
        if k > 1:
            y = factorial(k)*un_order(n//k, q)**k
            assert un_order(n, q) % y == 0
            L.append(un_order(n, q)//y)
    return minimal(L)


@cache
def un_info(n, q, r):
    assert q == primary(q, r) and n >= 3 and (n, q) != (3, 2)
    M = q**(n-1)
    N = un_order(n, q)//((q+1)*gcd(n, q+1))
    X = un_vectors(n, q)//(q+1)
    D = M*X
    S = {r, *bounded_factors(q+1)}
    for j in range(2, n+1):
        S.update(bounded_factors((q**j-(-1)**j)//(q+1)))
    assert N % D == 0 and D < M**3 and N < M**(n+1)
    assert prod(primary(N, p) for p in S) == N
    assert all(not N % p and p <= M for p in S)
    return N, M, X, D, tuple(sorted(S))


def un_generic(B, n):
    k = max_primes((B+1)*(n+1))
    s = max_primes(3*B+4)
    H = rankin_product(sieve(2**19)[:s])
    W = H/isqrt(2**B)+R(B+4, 2**B)
    C = R((29*max(10, B+1))**k)
    t = threshold(C, max(14, B+1))
    return W*product_limit(t) < 1


def un_candidates():
    assert all(un_generic(B, B+1) for B in range(36, 256))
    todo = {(B, n) for B in range(2, 36) for n in range(3, B+2) if not un_generic(B, n)}
    assert all(32769**(n-1) >= 2**(B+1) for B, n in todo)
    for r in sieve(32768):
        q = r
        while q <= 32768:
            M, n = q*q, 3
            while M < 2**36:
                if (M.bit_length()-1, n) in todo and (n, q) != (3, 2):
                    yield n, q, r
                n += 1
                M *= q
            q *= r


def un_orbit(n, q):
    k = n-2
    if k == 1:
        return (q*q-1)//gcd(q+1, 3)
    h = q**k
    v = un_vectors(k, q)
    return min(v//(gcd(2, q-1) if k == 2 else 1), h*h-1-v)


def un_initial(n, q, r):
    N, M, X, D, S = un_info(n, q, r)
    B = M.bit_length()-1
    C = prod(R(29*max(10, B+1), p.bit_length()-1) for p in S)
    t = threshold(C, max(14, B+1))
    P = product_limit(t)
    aff = R(B+4, 1 << B)
    W = rankin_product(tuple(z for z in S if D % z == 0))/isqrt(M)
    if (W+aff)*P <= 1:
        return 1
    V = residue_counts(D, S)
    W = R(sum(v for i, v in V.items() if i >= M), D)
    if (W+aff)*P <= 1:
        return 2
    U = minimal(i for i in V if i >= M)
    if (W+affine_projective(N, M, U))*P <= 1:
        return 3
    L = un_standard(n, q)
    assert all(N % m == 0 and m >= M for m in L)
    U = minimal(tuple(i for i in V if i >= M and i % r == 0)+L)
    W = density(U)+affine_projective(N, M, U)
    if W*P <= 1:
        return 4
    t = threshold(bounded_order_cost(N, S), max(14, B+1))
    P = product_limit(t)
    if W*P <= 1:
        return 5
    mu = max(M, un_orbit(n, q))
    W = sum(R(1, x) for x in L)+affine_projective(N, M, L)
    for g, v in V.items():
        if g < M or g % r:
            continue
        A = tuple(p for p in S if (D//g) % p)
        low = ceil_div(mu, g)
        missed = sum((R(1, j) for j in small_smooth(A, low)), start=R()) if low > 1 else R()
        assert 0 <= missed <= geometric(A)
        W += R(v, D)*(1-missed/geometric(A))
    if W*P <= 1:
        return 6
    return 7


def un_tori(n, q, S, r):
    T = []
    for p in S:
        if p in (2, r):
            continue
        j = next(j for j in range(1, n+1) if pow(-q, j, p) == 1)
        if 2*j <= n:
            continue
        m = q**j-(-1)**j
        z = j*m*un_order(n-j, q)
        k = (q+1)*gcd(n, q+1)
        assert z % k == 0 and primary(m, p) == primary(un_order(n, q), p)
        T.append((p, z//k))
    return tuple(T)


def un_indices(n, q, r):
    N, M, X, D, S = un_info(n, q, r)
    h, V = M//q, X//(q-1)
    L = un_standard(n, q)
    T = un_tori(n, q, S, r)
    orbit = un_orbit(n, q)
    powers = tuple(z for z in divisors(q) if z > 1 and (n > 3 or z < q))
    fix = 1+q*q*un_vectors(n-2, q)//(q*q-1)
    assert h*h*q+fix == V

    @cache
    def projection_options(y):
        A = []
        for z in divisors(h*h)[:-1]:
            if y < q and z > h:
                continue
            t = h*h//z
            l = 1 if z == 1 else ceil_div(orbit, z-1)
            l = max(l, ceil_div(orbit, t-1), (q-1)//gcd(q-1, y-1))
            A.append((z, (q//y)*t, l))
        return A

    def keep(b):
        if b < M or not cyclic_normalizers(T, N//b):
            return False
        if any(b % d == 0 for d in L):
            return True
        g = gcd(D, b)
        if b % r or g < M:
            return False
        if b % M == 0 and b >= min(q*h*h, q*h*ceil_div(orbit, h-1)):
            return True
        for z in range(1, g//M+1):
            f = X-(D//g)*z
            if not (n <= f < N//b and f % (r-1) == 0):
                continue
            for y in powers:
                if f % (y-1):
                    continue
                u = f//(y-1)
                if (N//b) % u or u > V or u < n:
                    continue
                O, rem = divmod(b*u, V)
                if rem or O % ((q//y)*((q-1)//gcd(q-1, y-1))):
                    continue
                for a, k, l in projection_options(y):
                    if O % k or O < k*l:
                        continue
                    if (u-1)//(a*y) >= max(1, ceil_div(u-fix, a*y)):
                        return True
        return False

    V0 = residue_counts(N, S)
    heads, I = [], []
    full = (n, q) == (4, 3)
    for b in sorted(V0):
        covered = any(b % d == 0 for d in heads)
        if (full or not covered) and (b >= 80000 or keep(b)):
            I.append(b)
            if not covered:
                heads.append(b)
    U = tuple(heads)
    W = R(sum(v for d, v in V0.items() if any(d % u == 0 for u in U)), N)
    assert U == minimal(I) and min(U) >= M
    if full:
        assert W == density(U)
    return W+affine_projective(N, M, U), tuple(N//b for b in I), U


def unitary_small_algebra():
    # Quaternion subgroup of SL2(3), spanning the four-dimensional algebra.
    one = (1, 0, 0, 1)
    x = (0, 1, 2, 0)
    y = (1, 1, 1, 2)

    def m(a, b):
        return tuple((a[2*i]*b[j]+a[2*i+1]*b[j+2]) % 3 for i, j in product(range(2), repeat=2))

    def neg(a):
        return tuple((-z) % 3 for z in a)

    assert m(x, x) == m(y, y) == neg(one) and m(x, y) == neg(m(y, x))
    E = (one, x, y, m(x, y))
    H = set(E+tuple(neg(z) for z in E))
    assert len(H) == 8 and all(m(i, j) in H for i in H for j in H)
    L = {z for z in product(range(3), repeat=4) if (z[0]*z[3]-z[1]*z[2]) % 3 == 1}
    assert len(L) == 24 and H < L
    assert all({m(i, a) for a in H} == {m(a, i) for a in H} for i in L)
    assert len({tuple(sum(a*b for a, b in zip(row, coef)) % 3 for row in zip(*E))
                for coef in product(range(3), repeat=4)}) == 81


def un_scan():
    unitary_small_algebra()
    seen, counts, small = set(), Counter(), []
    for n, q, r in un_candidates():
        assert (n, q) not in seen
        seen.add((n, q))
        i = un_initial(n, q, r)
        counts[i] += 1
        if i == 7:
            small.append((n, q, r))
    assert len(seen) == 4022 and counts == {1:3779, 2:191, 3:21, 4:3, 5:7, 6:5, 7:16}
    print("Unitary finite ranges", len(seen), counts)
    rows = []
    done = set()
    for n, q, r in small:
        if (n, q) in ((3, 3), (4, 2)):
            done.add((n, q))
            continue
        N, M, X, D, S = un_info(n, q, r)
        W, orders, U = un_indices(n, q, r)
        B = M.bit_length()-1
        C = bounded_order_cost(N, S)
        if (n, q) == (4, 3):
            bases = (2,)+tuple(R(p*5, 6) for p in S[1:])
            C = merged_cost(S, bases)
            assert C == R(3456, 35) and len(orders) == 100
            assert merged_order_check(orders, S, bases) == (3175, 0, 0)
        t = threshold(C, max(14, B+1))
        check_external(S, W, C, t)
        rows.append((n, q, len(U), t, ceil_div(W.numerator*10**6, W.denominator)))
    assert done == {(3, 3), (4, 2)}
    assert rows == [
        (5, 2, 7, 18, 35453), (6, 2, 16, 22, 16583), (7, 2, 69, 28, 4161),
        (3, 4, 5, 16, 31600), (4, 4, 12, 23, 14473), (3, 8, 5, 17, 5100),
        (4, 8, 89, 29, 3839), (4, 3, 6, 15, 47858), (5, 3, 39, 23, 3049),
        (3, 9, 5, 19, 3522), (3, 5, 3, 18, 31880), (4, 5, 13, 25, 10584),
        (3, 7, 3, 17, 4415), (3, 11, 9, 23, 2016)]
    print("Unitary final degrees (dimension, field, heads, t, W per million)", rows)





# Orthogonal groups. The sign e is zero for odd dimension, +1 or -1 otherwise.
def orth_order(m, q, e):
    n = m//2
    if m % 2:
        assert e == 0 and q % 2
        return 2*sp_order(n, q)
    assert e in (-1, 1) and m > 0
    return 2*q**(n*(n-1))*(q**n-e)*prod(q**(2*i)-1 for i in range(1, n))


def orth_points(m, q, e):
    if m % 2:
        return (q**(m-1)-1)//(q-1)
    n = m//2
    return (q**(n-1)+e)*(q**n-e)//(q-1)


@cache
def orth_info(m, q, r, e):
    assert q == primary(q, r) and m >= 7 and (r > 2 or not m % 2)
    M = q**(m-3)
    N = orth_order(m, q, e)
    N0 = N//(8 if r > 2 else 2)
    V = orth_points(m, q, e)
    X, rem = divmod((q-1)*V*orth_points(m-2, q, e), q+1)
    assert rem == 0
    D = M*X
    S = {2, r}
    for j in range(1, m//2+1):
        for t in (1, -1):
            S.update(p for p in bounded_factors(q**j+t) if not N % p)
    assert N % D == 0 and prod(primary(N, p) for p in S) == N
    assert all(not N % p and p <= M for p in S)
    assert N == N0*(8 if r > 2 else 2) and N < M**(m+1) and D < 4*M**3
    return N, N0, M, V, D, tuple(sorted(S))


def orth_generic(B, m):
    k = max_primes((B+1)*(m+1))
    s = max_primes(3*B+5)
    H = rankin_product(sieve(2**19)[:s])
    W = H/isqrt(2**B)+R(B+4, 2**B)
    C = R((29*max(10, B+1))**k)
    t = threshold(C, max(14, B+1))
    return W*product_limit(t) < 1


def orth_candidates():
    assert 81*(3*256+5) <= 256**2 and 257*260 <= 2*256**2
    assert all(orth_generic(B, B+3) for B in range(38, 256))
    todo = {(B, m) for B in range(4, 38) for m in range(7, B+4) if not orth_generic(B, m)}
    assert all(257**(m-3) >= 2**(B+1) for B, m in todo)
    for r in sieve(256):
        q = r
        while q <= 256:
            M, m = q**4, 7
            while M < 2**38:
                if (M.bit_length()-1, m) in todo and (r > 2 or not m % 2):
                    for e in ((0,) if m % 2 else (1, -1)):
                        yield m, q, r, e
                m += 1
                M *= q
            q *= r


@cache
def orth_divisors(m, q, e):
    # For every proper nonzero invariant subspace A we return an
    # index divisor, with a lower bound j for codim(A).
    assert m >= 5
    L = []
    N = orth_order(m, q, e)
    num = 1
    for j in range(1, m//2-(e == -1)+1):
        num *= q**(j-1)*orth_points(m-2*j+2, q, e)*(q-1)
        den = gl_order(j, q)*(2 if 2*j == m else 1)
        assert not num % den
        L.append((j, num//den))
    for j in range(1, m//2+1):
        if j % 2 and not q % 2:
            continue
        for a in ((0,) if j % 2 else (1, -1)):
            for b in ((0,) if (m-j) % 2 else (1, -1)):
                if a*b and a*b != e:
                    continue
                den = orth_order(j, q, a)*orth_order(m-j, q, b)
                assert not N % den
                L.append((j, N//den))
    if not q % 2:
        L.append((1, (q**m-1)//(q-1)-orth_points(m, q, e)))
    assert all(j >= 1 and x > 1 and not N % x for j, x in L)
    return tuple(L)


def orth_initial(m, q, r, e):
    N, N0, M, V, D, S = orth_info(m, q, r, e)
    B = M.bit_length()-1
    C = prod(R(29*max(10, B+1), p.bit_length()-1) for p in S)
    t = threshold(C, max(14, B+1))
    P = product_limit(t)
    aff = R(B+4, 1 << B)
    W = rankin_product(tuple(z for z in S if D % z == 0))/isqrt(M)
    if (W+aff)*P <= 1:
        return 1
    G = residue_counts(D, S)
    W = R(sum(v for i, v in G.items() if i >= M), D)
    if (W+aff)*P <= 1:
        return 2
    U = minimal(i for i in G if i >= M)
    if (W+affine_projective(N0, M, U))*P <= 1:
        return 3
    L = minimal(v for j, v in orth_divisors(m, q, e))
    U = minimal(tuple(i for i in G if i >= M and i % r == 0)+L)
    W = density(U)+affine_projective(N0, M, U)
    if W*P <= 1:
        return 4
    t = threshold(bounded_order_cost(N, S), max(14, B+1))
    if W*product_limit(t) <= 1:
        return 5
    return 6


def binary_subspaces(n):
    rows = {1}
    for j in range(n):
        bit = 1 << j
        for H in list(rows):
            free = (1 << bit)-1
            while free:
                x = free.bit_length()-1
                T = pack(x ^ v for v in bits(H))
                assert T & free == T
                free ^= T
                y = H | (T << bit)
                assert y not in rows
                rows.add(y)
    assert len(rows) == sum(gaussian(n, 2, i) for i in range(n+1))
    return rows


@cache
def binary_orth_orbits(e):
    def Q(w):
        a, b, c, d = ((w >> j) & 1 for j in range(4))
        return (a*b) ^ (c*d) ^ ((c ^ d) if e == -1 else 0)

    def form(x):
        return Q(x >> 2) ^ ((x & 1)*((x >> 1) & 1))

    def image(x, i, v):
        w = x >> 2
        b = (x >> (1-i)) & 1
        z = Q(w ^ v) ^ Q(w) ^ Q(v) ^ (b*Q(v))
        return x ^ (z << i) ^ ((b*v) << 2)

    gens = []
    for i, j in product(range(2), range(4)):
        t = [image(x, i, 1 << j) for x in range(64)]
        assert all(t[t[x]] == x and form(t[x]) == form(x) for x in range(64))
        assert all(t[x ^ y] == t[x] ^ t[y] for x in range(64) for y in range(64))
        gens.append(t)
    assert sum(not form(x) for x in range(1, 64)) == orth_points(6, 2, e)
    free = binary_subspaces(6)
    assert len(free) == 2825
    out = []
    while free:
        X = min(free)
        free.remove(X)
        todo = [X]
        orbit = {X}
        for v in todo:
            for t in gens:
                w = pack(t[x] for x in bits(v))
                if w not in orbit:
                    assert w in free
                    free.remove(w)
                    orbit.add(w)
                    todo.append(w)
        n = X.bit_count()
        assert 64 % n == 0
        if n < 64:
            out.append((64//n, len(orbit)))
    result = tuple(sorted(out))
    assert result == (((2, 28), (2, 35), (4, 56), (4, 105), (4, 210), (4, 280), (8, 15),
                       (8, 15), (8, 70), (8, 105), (8, 560), (8, 630), (16, 56), (16, 105),
                       (16, 210), (16, 280), (32, 28), (32, 35), (64, 1)) if e == 1 else
                      ((2, 27), (2, 36), (4, 45), (4, 120), (4, 216), (4, 270), (8, 135),
                       (8, 270), (8, 270), (8, 720), (16, 45), (16, 120), (16, 216),
                       (16, 270), (32, 27), (32, 36), (64, 1)))
    print("Subspace orbit lengths over binary 6-space", e, result)
    return result


def orth_final(m, q, r, e):
    N, N0, M, V, D, S = orth_info(m, q, r, e)
    assert q == r and q in (2, 3)
    L = minimal(v for j, v in orth_divisors(m, q, e))
    # Each pair gives a divisor for a parabolic orbit length, and
    # a flag recording whether the underlying subspace can have codim >1.
    k = m-2
    if (m, q) == (8, 2):
        data = tuple((w*h, w > 2) for w, h in binary_orth_orbits(e))
    else:
        data = [(q**k, True)]
        for j, h in orth_divisors(k, q, e):
            data.append((q**j*h, j > 1))
            if j == 1:
                data.append((q**2*h, True))
    A = minimal(w for w, _ in data)
    deep = minimal(w for w, strong in data if strong)
    assert all(not N % v for v in A)

    def keep(b):
        if b < M:
            return False
        if (m, q, e) == (8, 2, -1):
            if not any(N % (v*b) == 0 and cyclic_normalizers(((17, 136),), N//(v*b))
                       for v in (1, 2)):
                return False
        if any(b % d == 0 for d in L):
            return True
        if b % r or gcd(D, b) < M:
            return False
        if (m, q) == (8, 2) and b == 64:
            return False
        h0 = b//gcd(V, b)
        if (m, q) in ((8, 2), (7, 3)) and not any(lcm(v, h0) <= b for v in deep):
            return False
        # The degree is a sum of parabolic orbit lengths.
        J = minimal(lcm(v, h0)//h0 for v in A if lcm(v, h0) <= b)
        rem = b//h0
        if not J or rem % gcd(*J):
            return False
        if any(rem % j == 0 for j in J):
            return True
        # Unbounded knapsack by binary doubling.
        mask = 1
        for j in J:
            a = j
            while a <= rem:
                mask |= mask << a
                a *= 2
        return bool((mask >> rem) & 1)

    V0 = residue_counts(N, S)
    heads = []
    for b in sorted(V0):
        if all(b % d for d in heads) and (b >= 80000 or keep(b)):
            heads.append(b)
    U = tuple(heads)
    W = R(sum(v for d, v in V0.items() if any(d % u == 0 for u in U)), N)
    W += affine_projective(N0, M, U)
    C = bounded_order_cost(N, S)
    t = threshold(C, max(14, M.bit_length()))
    check_external(S, W, C, t)
    return len(U), t, ceil_div(W.numerator*10**6, W.denominator)


def orth_scan():
    seen, counts, small = set(), Counter(), []
    for m, q, r, e in orth_candidates():
        assert (m, q, e) not in seen
        seen.add((m, q, e))
        i = orth_initial(m, q, r, e)
        counts[i] += 1
        if i == 6:
            small.append((m, q, r, e))
    assert len(seen) == 260 and counts == {1:182, 2:58, 3:4, 4:1, 5:6, 6:9}
    print("Orthogonal finite ranges", len(seen), counts)
    rows = [(m, q, e, *orth_final(m, q, r, e)) for m, q, r, e in small]
    assert rows == [
        (8, 2, 1, 20, 19, 41956), (8, 2, -1, 12, 22, 31334), (10, 2, 1, 28, 28, 16778),
        (10, 2, -1, 34, 29, 18785), (12, 2, 1, 207, 35, 6197), (12, 2, -1, 320, 40, 6327),
        (7, 3, 0, 22, 23, 29007), (8, 3, 1, 36, 25, 11713), (8, 3, -1, 39, 29, 10772)]
    print("Orthogonal final degrees (dimension, field, sign, heads, t, W per million)", rows)





# Improved prime-product and finite exponent comparison for repeated A_n.
def integer_root(a, k):
    assert a > 0 and k >= 2
    x = 1 << ceil_div(a.bit_length(), k)
    while True:
        y = ((k-1)*x+a//x**(k-1))//k
        if y >= x:
            assert x**k <= a < (x+1)**k
            return x
        x = y


@cache
def scaled_root(p, k):
    return integer_root(p*10**(9*k), k)


def prime_product_constants():
    # log x via the series for log((1+z)/(1-z)).
    def log_interval(x):
        z = R(x-1, x+1)
        n = 64
        a = 2*sum(z**(2*i+1)/(2*i+1) for i in range(n))
        return a, a+2*z**(2*n+1)/((2*n+1)*(1-z*z))

    l2, h2 = log_interval(2)
    assert l2 > R(2, 3) and h2 < R(694, 1000)
    assert sum(R(1, j) for j in range(1, 1001))-3*log_interval(10)[0] < R(578, 1000)
    z = R(578, 1000)
    assert (sum(z**i/factorial(i) for i in range(10))
            +z**10/factorial(10)/(1-z/11)) < R(1783, 1000)
    assert 2*h2+(11*h2+1+10*h2)/1024 < R(141, 100)
    assert 5*24*h2/2**12 < R(3, 100)
    assert R(144, 100)/(1-R(144, 1600)) < R(8, 5)
    assert R(1783, 1000)*h2 < R(31, 25) and R(1783, 1000)*R(8, 5) < R(29, 10)
    assert R(2**24, 2**24-1)+2+2*h2 < 5
    assert (R(26, 25)*(5+R(7, 5)*2)/(5+R(7, 5)) < 2)
    for k in (3, 5, 23, 24):
        for a in range(1, 17):
            assert [integer_root(a**k+x, k) for x in (-1, 0, 1) if a**k+x] == (
                [a-1, a, a] if a > 1 else [1, 1])


def sharper_product(t):
    return R(31*t, 25)+R(29, 10)


def sharper_external(t):
    assert t >= 24
    return sharper_product(t+1)*(5+R(7, 5)*t.bit_length())/(1 << t)


def ratio_comparison(n, k, parameter):
    g = 10**9
    c = 12
    beta = 2*g//5
    weights = {3:20, 5:4, 7:2}
    use, mass, price = 0, g, g
    for p in reversed(sieve(n)[1:]):
        w = weights.get(p, 1)
        r = min(g+(p-1)*g//(w*parameter), scaled_root(p, k+1))
        assert g < r < p*g and r**(k+1) <= p*g**(k+1)
        h = ceil_div(scaled_root(p, k)+1, p)
        h += ceil_div((scaled_root(p, k+1)+1)**2, (c-1)*p*g)
        den = g-beta-h
        assert den > 0
        # u/g is a lower bound for (p/rho)^((k-2)/k).
        u = integer_root(g**k*(p*g)**(k-2)//r**(k-2), k)
        assert u > g
        v = ceil_div(g*g*(r-g), r*(u-g))
        e, x = 0, n
        while x:
            x //= p
            e += x
        w0 = g**(e+1)//r**e
        # Upper bounds on both w0 and its complement in separate positive terms.
        use = ceil_div(use*(w0+1), g)+ceil_div((g-w0)*(mass-g)+v*mass, den)
        mass = ceil_div(mass*(g+v), g)
        price = ceil_div(price*(p-1)*r, p*(r-g))
    assert use*(scaled_root(c, k)+1) <= beta*g
    return R(price, g)


def more_alternating():
    prime_product_constants()
    primes = sieve(6143)
    for n in range(174, 6144):
        assert sum(2*p > n and p <= n for p in primes) >= 3
    table = ((178, 136, 233), (180, 139, 216), (181, 141, 223), (190, 142, 227),
             (196, 147, 242), (210, 153, 261), (232, 165, 293), (268, 183, 346),
             (330, 212, 436), (432, 261, 588), (616, 342, 862), (925, 468, 1315),
             (1389, 645, 1997), (2085, 897, 3034), (3129, 1250, 4580),
             (4695, 1753, 6915), (6143, 2195, 9068))
    a = 174
    cuts = []
    for b, t, u in table:
        assert a <= b < (1 << t)
        C = ratio_comparison(b, 23 if a == 174 else 24, u)
        assert C*sharper_external(t) < 1
        W = R(1, a)+R(1, comb(a, 2))+R(1, comb(a, 3))+R(a, 2*comb(a, 4))
        W += R(8, a**3)+R(2, factorial(1+isqrt(a-1)))
        W += R(1, 100000) if a < 512 else R(2, a*a)
        assert W*sharper_product(t) < 1, (a, b)
        cuts.append(ceil_div(W.numerator*sharper_product(t).numerator*10**6,
                             W.denominator*sharper_product(t).denominator))
        a = b+1
    assert a == 6144
    assert cuts == [999839, 992671, 995472, 996850, 982290, 990337, 995438, 997633,
                    998421, 996007, 995070, 951450, 870620, 804609, 745872, 696297, 580713]
    print("Repeated alternating groups, degrees 174 through 6143, upper bounds per million", cuts)





# Restrictions on single cycles inside primitive groups, and the final
# alternating-factor descent. No permutation group tables are used here.
def seven_cycle_pairs():
    n = 10
    one = bytes(range(n))
    pad = bytes(256-n)
    x = bytes(cycle(n, tuple(range(7))))+pad
    stats = []
    for order in permutations((2, 3, 7, 8, 9)):
        y = bytes(cycle(n, (0, 1)+order))+pad
        seen = {one}
        queue = [one]
        for g in queue:
            if sum(a != i for i, a in enumerate(g)) in (3, 4, 5):
                assert even(g)
                break
            for z in (x, y):
                h = g.translate(z)
                if h not in seen:
                    seen.add(h)
                    queue.append(h)
        else:
            raise AssertionError(("seven-cycle pair", y[:n]))
        stats.append(len(queue))
    assert (len(stats), sum(stats), max(stats)) == (120, 400800, 15524)
    assert R(9, 28) > R(3, 2)*(R(9, 8)-1)  # 9-point double transpositions


@cache
def alternating_sieve(n, even_only=True, transitive=False):
    if n <= 2:
        if n == 1:
            return (1,)
        if transitive:
            return () if even_only else (2,)
        return (1,) if even_only else (1, 2)
    full = factorial(n)//(2 if even_only else 1)
    possible = set()
    primes = tuple(p for p in sieve(n) if 2*p > n)
    if not transitive:
        possible.update(alternating_sieve(n, even_only, True))
        for j in range(1, n//2+1):
            for x in alternating_sieve(j, False, True):
                for y in alternating_sieve(n-j, even_only):
                    if (full//comb(n, j)) % (x*y) == 0:
                        possible.add(x*y)
    else:
        possible.update((full, factorial(n)//2))
        for h in alternating_sieve(n-1, even_only):
            v = n*h
            assert full % v == 0
            idx = full//v
            if n >= 5 and idx < n:
                continue
            if any(v % p == 0 and v % prod(range(p, n+1)) for p in primes):
                continue
            if any(n % j == 0 and
                   not (factorial(j)**(n//j)*factorial(n//j)//(2 if even_only else 1)) % v
                   for j in range(2, n//2+1)):
                possible.add(v)
                continue
            if (n >= 5 and idx % 3) or (n >= 7 and idx % 5) or (n >= 10 and idx % 7):
                continue
            if not even_only and n >= 5 and idx % 2:
                continue
            if (n >= 9 and any(v % p == 0 for p in primes)
                    and idx % (1 << ((n//2)-1).bit_length())):
                continue
            possible.add(v)
    out = []
    for v in possible:
        if full % v or (n >= 5 and v not in (full, factorial(n)//2) and v*n > full):
            continue
        for p in primes:
            if v % p:
                continue
            V = p*(p-1)*factorial(n-p)//(2 if even_only and p >= 3 else 1)
            if not any((v//m) % p == 1 for m in divisors(gcd(v, V))):
                break
        else:
            out.append(v)
    assert all(v in alternating_orders(n, even_only) for v in out)
    return tuple(sorted(out))


def greedy_comparison(orders, ps, r):
    # b_u/u = r/100 for all odd primes. Work in a single integer grid.
    assert 0 < r < 100 and ps[0] == 2 and r*ps[1] >= 100
    odd = {s:s//primary(s, 2) for s in orders}
    coords = sorted({d for y in odd.values() for d in divisors(y)})
    index = {d:i for i, d in enumerate(coords)}
    Omega = {d:sum(exponent(d, p) for p in ps[1:]) for d in coords}
    omega = {d:len(tuple(factors(d))) for d in coords}
    v = max(Omega.values())
    m = 100**v
    def cell(s, d):
        a, b = Omega[odd[s]]-Omega[d], omega[d]
        assert a >= 0 and a+b <= v
        return s*r**a*(100-r)**b*100**(v-a-b)
    rows = {s:tuple((index[d], cell(s, d)) for d in divisors(odd[s])) for s in orders}
    assert all(sum(z for i, z in row) == m*s for s, row in rows.items())
    last = {s:(index[odd[s]], cell(s, odd[s])) for s in orders}
    pairs = {s:{t:gcd(s, t) for t in orders} for s in orders}
    count = deep = 0

    def visit(selected, candidates, lower):
        nonlocal count, deep
        count += 1
        deep = max(deep, len(selected))
        F = [0]*len(coords)
        target = 0
        for s in selected:
            for d, z in rows[s]:
                if z > F[d]:
                    target += z-F[d]
                    F[d] = z
        assert target <= lower*m
        order = sorted((s-sum(pairs[j][s] for j in selected), s) for s in candidates
                       if F[last[s][0]] < last[s][1])
        preceding = []
        for gain, s in order:
            for d, z in rows[s]:
                if z > F[d]:
                    target += z-F[d]
                    F[d] = z
            if target > (lower+max(gain, 0))*m:
                assert gain > 0
                visit(selected+(s,), preceding, lower+gain)
            preceding.append(s)
    visit((), orders, 0)
    return count, deep


@cache
def alt_index_list(n, level=0):
    # For level 1 exclude b=n. For level 2 also exclude
    # b=binom(n,2), n(n-1). The superset can retain excluded values.
    assert n >= 11 and 0 <= level <= 2
    b = prod(p for p in sieve(n) if 2*p > n)
    out = [lcm(105, b), 105 << ((n//2)-1).bit_length()]
    out.extend(factorial(n)//(factorial(a)**(n//a)*factorial(n//a))
               for a in range(2, n//2+1) if n % a == 0)
    out.extend(comb(n, k) for k in range(level+1, n//2+1))
    if level:
        out.extend(n*x for x in alt_index_list(n-1, level-1))
    if level == 2:
        out.extend(comb(n, 2)*x for x in alt_index_list(n-2))
    return minimal(out)


def activation_data(n):
    if n <= 17:
        J = tuple(sorted(factorial(n)//2//h for h in alternating_sieve(n)[:-1]))
        D = minimal(J)
        good = []
        for b in J:
            if all(b % a == 0 or b % c == 0 or c % a == 0
                   for a, c in combinations(good, 2)):
                good.append(b)
        B = minimal(set(J)-set(good))
        assert all(b % a == 0 or b % c == 0 or c % a == 0
                   for a, c, b in combinations(good, 3))
        assert all(z in good or any(z % b == 0 for b in B) for z in J)
    else:
        D, B = alt_index_list(n), alt_index_list(n, 2)
    N = factorial(n)//2
    assert all(N % a == 0 for a in D+B)
    W = density(D) if n <= 25 else sum(R(1, a) for a in D)
    W += affine_projective(N, n, D) if n <= 25 else R(1, 100000)
    d = density(B) if n <= 25 else sum(R(1, b) for b in B)
    A = sum(R(primary(b, p)-1, b) for b in B for p in sieve(n) if b % p == 0)
    return W, d, A


@cache
def activation_constants(t, x, refined):
    P = product_sieve(t) if t < 24 else sharper_product(t)
    assert 11 <= x < (1 << min(t, 19))
    grid, L = external_sparse()
    # H/q covers every q not checked using the finite table.
    H = R(7, 2)+R(7*t, 10)
    cap, prior = 1 << min(19, t), None
    h0 = R(0)
    tail = sq = 0
    px = 0
    for q, u, c in L:
        if q >= cap:
            break
        if q <= x:
            px = u
        elif refined:
            assert prior and c % prior == 0
            h = R(c//prior, grid)+R(20+7*(t-q.bit_length()), 20*q)
            h0 = max(h0, h)
            tail += ceil_div(u*h.numerator, q*h.denominator)
        else:
            sq += ceil_div(u, q*q)
        prior = u
    assert px > 0 and R(px, grid) <= P
    if not refined:
        h0 = H/x
        tail = ceil_div(sq*H.numerator, H.denominator)
    U = R(tail, grid)
    if t > 19:
        h0 = max(h0, H/cap)
        U += P*H/(cap-1)
    return P, R(px, grid), h0, U


def activation_cost(W, d, A, t, x, refined):
    P, px, h0, U = activation_constants(t, x, refined)
    remaining = 1-P*h0*(1+P*d)
    assert W >= d and remaining > 0
    return px*W+(P-px)*d+P*(1+d)*(d*U+6*px*A/x**2)/remaining


def alternating_endgame():
    seven_cycle_pairs()
    grid, rows = external_sparse()
    head = []
    for n, r in ((9, 56), (10, 60), (11, 67), (12, 80)):
        O = alternating_sieve(n)[:-1]
        ps = sieve(n)
        nodes, deep = greedy_comparison(O, ps, r)
        C = merged_cost(ps, (2,)+tuple(R(p*r, 100) for p in ps[1:]))
        W, d, A = activation_data(n)
        assert C == {9:R(50000, 9317), 10:R(50, 7), 11:R(3200000000, 91315917),
                     12:R(20000, 77)}[n]
        assert C*external_limit(19) < 1
        if n <= 11:
            assert all(W*v <= grid or C*c <= grid**2 for p, v, c in rows)
        else:
            assert all(C*c <= grid**2 for p, v, c in rows if p >= 2**14)
        head.append((n, len(O), nodes, deep))
    assert head == [(9, 65, 2128, 4), (10, 106, 13767, 5),
                    (11, 133, 10769, 4), (12, 215, 6785, 2)]
    print("Small alternating comparisons", head)
    spans = ((12, 14, 127), (13, 28, 449), (14, 29, 449), (16, 30, 1250),
             (18, 35, 1800), (22, 43, 2600), (30, 57, 4150), (48, 94, 13000),
             (90, 170, 48000), (173, 315, 180000))
    ceilings = []
    a = 12
    for b, t, x in spans:
        costs = []
        for n in range(a, b+1):
            if n > 12:
                C = bounded_order_cost(factorial(n)//2, sieve(n))
                assert C*sharper_external(t) < 1, (n, t, threshold(C))
            W, d, A = activation_data(n)
            value = activation_cost(W, d, A, t, x, n <= 14)
            assert value < 1, (n, value)
            costs.append(ceil_div(value.numerator*10**6, value.denominator))
        ceilings.append(max(costs))
        a = b+1
    assert a == 174
    assert ceilings == [979342, 967680, 941473, 937694, 907621,
                        841336, 750831, 666013, 484316, 323193]
    print("All repeated alternating factors, final activation ceilings per million", ceilings)




def cyclic_design_obstructions():
    """Triply transitive half-set orbits at 18 and 20 letters."""
    for p, k, mult, num in ((17, 4, 7, 161), (19, 2, 4, 2)):
        n, b = p+1, k*p
        h = n//2
        assert gcd(n, b) == 2
        assert [d for d in divisors(b) if all(
            d*comb(h,t) % comb(n,t) == 0 for t in (1, 2, 3))] == [b]
        assert b*comb(h,3) == mult*comb(n,3)
        r = h-1  # block size after fixing and removing a point
        classes = defaultdict(list)
        for t in combinations(range(1, p), r-1):
            v = 1+pack(t)
            shifts = tuple(((v << i) | (v >> (p-i))) & ((1 << p)-1) for i in range(p))
            if min(shifts) != v:
                continue
            key = tuple((w & v).bit_count() for w in shifts[1:r+1])
            classes[key].append(shifts)
        assert sum(map(len, classes.values()))*p == comb(p,r)
        if p == 19:
            families = classes[(mult,)*r]
        else:
            families = [A+B for key, rows in classes.items() for A in rows
                        for B in classes.get(tuple(mult-x for x in key), ()) if A[0] < B[0]]
        assert len(families) == num
        kept = []
        for blocks in families:
            assert len(set(blocks)) == len(blocks) == b//2
            stars = [pack(j for j, d in enumerate(blocks) if d >> i & 1) for i in range(p)]
            assert all((u & v).bit_count() == mult for u, v in combinations(stars, 2))
            # The multiset of intersections with a third star cannot depend on the pair.
            shapes = {tuple(sorted((stars[0] & stars[i] & stars[j]).bit_count()
                                    for j in range(1, p) if i != j)) for i in range(1, p)}
            if len(shapes) == 1:
                kept.append(blocks)
        assert len(kept) == (1 if p == 17 else 2)
        for blocks in kept:
            both = [d for d in blocks if d & 3 == 3]
            colors = [pack(i for i, d in enumerate(both) if d >> j & 1) for j in range(p)]
            first = [d for d in blocks if d & 3 == 1]
            second = [d for d in blocks if d & 3 == (1 if p == 17 else 2)]
            target = sorted(sorted(colors[j] for j in bits(d)) for d in second)
            possible = []
            for pi in permutations(range(mult)):
                painted = [pack(pi[i] for i in bits(z)) for z in colors]
                test = sorted(sorted(painted[j] for j in bits(d)) for d in first)
                if test == target:
                    possible.append(pi)
            if p == 19:
                assert not possible  # cannot swap 0 and 1
            else:
                assert possible == [tuple(range(mult))]
                assert len(set(colors[2:])) == p-2
                multiplier = tuple(3*i % p for i in range(p))
                assert not even(multiplier)
                assert {pack(multiplier[i] for i in bits(d)) for d in blocks} == set(blocks)
    # Affine-stabilizer alternative. Sylow counts, normalizers and prohibited indices.
    assert [t for t in divisors(8) if (306*t-1-288-153*(t-1)) % 8 == 0] == [8]
    assert 306*8-1-288-153*7 == 136*8 and 2448//136 == 18
    assert [d for d in divisors(18) if 48 % d == 0 and d % 3 == 0
            and (48//d) % 3 == 1] == [3]
    assert [d for d in divisors(18) if 36 % d == 0 and d % 9 == 0
            and (36//d) % 3 == 1] == [9]
    assert minimal(i for i in divisors(144)
                   if gcd(i,18) > 1 and i not in (2,3,4)) == (6,8,9)
    assert [d for d in divisors(30) if d % 5 == 0 and 80 % d == 0
            and (30//d) % 5 == 1] == [5]
    assert not any(d % 5 == 0 and 80 % d == 0 and (90//d) % 5 == 1
                   for d in divisors(90))
    assert minimal(lcm(*(comb(18,t)//gcd(comb(18,t), 17*comb(j,t))
                         for t in range(1, min(3,j)+1))) for j in range(1,10)) == (4,9)
    print("Cyclic half-set designs excluded, 161 and 2 families, plus Sylow checks")


def orbit_shapes(p, bound):
    shapes = {}

    def partitions(left, start, parts):
        if not left:
            yield parts
        for j in range(start, len(values)):
            k = values[j]
            if k > left:
                break
            yield from partitions(left-k, j, parts+(k,))

    for n in smooth_list(FOUR, bound):
        if n <= p:
            continue
        if n < 2*p:
            if all(not set(factors(t))-set(FOUR) for t in range(p+1,n)):
                shapes[n] = [(n-1,)]
            continue
        values = [d for d in smooth_list(FOUR+(p,), n-1)
                  if not d % p or any(not d % k for k in shapes)]
        keep = []
        for v in partitions(n-1, 0, ()):
            if any(k*n % 2 and v.count(k) % 2 for k in v):
                continue
            if len(v) > 1 and any(v.count(k) == 1 and all(gcd(k,x) == 1
                                   for x in v if x != k) for k in v):
                continue
            if n == 70 and v == (18, 51):
                assert [(a,b) for a in range(17) for b in range(1,18)
                        if 18*(17-a) == 51*b] == [(0,6)]
                assert 6**2+4*(18-6) == 84 and isqrt(84)**2 < 84 and 36-69*6
                continue
            keep.append(v)
        if keep:
            shapes[n] = keep
    return shapes


@cache
def incidence_ok(n, v, m):
    g = gcd(n,m)
    for j in range(1, g//2+1):
        a, r = n*j//g, m*j//g
        target = r*(a-1)
        if target % gcd(*v):
            continue
        if len(v) == 1 or m > 400:
            return True
        attainable = 1
        for k in v:
            mod = (2 if v.count(k) == 1 else 1)*m
            unit = mod//gcd(mod,n*k)
            first = ceil_div(max(0,(k+a-n)*r), unit*k)
            last = (r-1)//unit
            old = attainable
            attainable = 0
            for b in range(first,last+1):
                attainable |= old << (b*unit*k)
            if not attainable:
                break
        if attainable >> target & 1:
            return True
    return False


def filtered_weight(p, generators, need=(), change=CHANGE_5):
    # Ordinary upward coverage first. Only the final union uses the modified bases.
    X = FOUR+(p,)
    grouped = defaultdict(set)
    for x in minimal(generators):
        for v in subsets(tuple(t for t in X if x % t)):
            d = x*prod(v)
            grouped[support_mask(d,X)].add(d)
    terms = {minimal(d for t in T for d in grouped[t]) for T in maximal_supports(5)
             if all(support_mask(x,X) in T for x in need)}
    return geometric(X)*max(delta(D,change) for D in terms)


def local_seventeen_nineteen(p):
    assert p in (17,19)
    X = FOUR+(p,)
    P = geometric(X)
    cap = 1500
    bound = 108 if p == 17 else 100
    shapes = orbit_shapes(p, 108 if p == 17 else 150)
    assert [n for n in shapes if n <= bound] == (
        [18,35,36,70,105] if p == 17 else [20,21,63,64,81,84,96,98,100])
    if p == 19:
        assert 150 not in shapes and all(150 % n for n in shapes)
    U = minimal([d for d in admission(FOUR,p,300) if d > (108 if p == 17 else 150) or d in shapes]
                + [d for d in smooth_list(FOUR,2100) if d > 300])
    all_cost = P*delta((p,)+U, CHANGE_5)
    assert all_cost < (R(755,1000) if p == 17 else R(825,1000))
    allowed = tuple(d for d in smooth_list(FOUR,cap) if any(d % u == 0 for u in U))
    extra = minimal(d for d in smooth_list(FOUR,cap*7) if d > cap)
    positive = tuple(p*d for d in smooth_list(X,cap//p) if d >= 3)
    extra_pos = minimal(p*d for d in smooth_list(X,cap) if p*d > cap)
    assert minimal(positive+extra_pos) == tuple(sorted((3*p,4*p,5*p,7*p,p*p)))

    def row(n, test):
        D = [m for m in allowed if m >= n and (m == n or test(m))]
        D.extend(m for m in positive if test(m))
        return filtered_weight(p, tuple(D)+extra+extra_pos, (n,))

    def imprimitive(n, k, v):
        w = n//k
        assert w < p and k in (18,20,21,35,36)
        h = k//p
        fixed = k-h*p
        assert fixed in (1,2) and 2**ceil_div(k,fixed) > cap
        if k >= 2*p:
            assert p == 17 and k in (35,36)
        def test(m):
            if k < 2*p and m % p:
                if any(m % comb(k,j) == 0 for j in range(1,k-p+1)):
                    return True
            elif not (k == 18 and m == 51) and incidence_ok(k,v,m):
                return True
            for j in range(1, w//2+1):
                if m*j % w:
                    continue
                if m % p == 0:
                    return True
                top = comb(w,j)**h
                for d in divisors(m):
                    if d not in allowed or d*j % w or (k == 18 and d % 7 == 0):
                        continue
                    if 1 <= d % p <= top and (top >= p or (d % p)*j % w == 0):
                        return True
            return False
        return row(n, test)

    # All p-multiples. Near degrees. The 2p row. Primitive and block actions.
    results = [geometric(FOUR)/(p-1)]
    if p == 17:
        for coeff in ((6,8,9),(8,9,12,20,28,68)):
            results.append(P*delta((18,)+tuple(p*i for i in coeff),CHANGE_5))
        assert set(q*4 for q in X) <= {8,12,20,28,68}
    else:
        results.extend([P*delta((20,4*p,5*p,6*p,14*p,2*p*p),CHANGE_5),
                        P*delta((21,3*p,7*p),CHANGE_5)])
    # Common stabilizer degree b in Lemma 3. Use b > 300 by an ordinary estimate.
    assert all(d >= 2*p or d == p+1 or d == 21 for d in allowed)
    common = [geometric(FOUR)/301+(geometric(FOUR)-1)/(p-1)]
    for b in allowed:
        if b > 300 or b == p+1:
            continue
        assert lcm(2,b) > 2*p
        common.append(P*delta((lcm(2,b),2*p,3*p,5*p,7*p), CHANGE_5))
    results.append(max(common))
    primitive, blocks = [], []
    for n in allowed:
        if not 2*p < n <= bound:
            continue
        for k in shapes:
            if n % k:
                continue
            for v in shapes[k]:
                if k == n:
                    primitive.append(row(n,lambda m:incidence_ok(n,v,m)))
                else:
                    blocks.append(imprimitive(n,k,v))
    results.extend([max(primitive),max(blocks)])
    results.append(filtered_weight(p, tuple(m for m in allowed if m > bound)+extra+
                                    positive+extra_pos))
    def ceiling(v):
        return ceil_div(v.numerator*10**6,v.denominator)
    out = list(map(ceiling,results))
    print("F-local bounds",p,ceiling(all_cost),len(primitive),len(blocks),out)
    assert (len(primitive),len(blocks),out) == (
        (13,11,[273438,326606,315820,316841,325456,313235,323814]) if p == 17 else
        (28,7,[243056,320541,312500,282987,289850,307404,326567]))
    assert max(results) <= R(32661,100000)
    return out


# Additive comparison on the four-prime residual.
class IntegerFlow:
    def __init__(self, n):
        self.adj = [[] for _ in range(n)]
        self.edges = []

    def arc(self, v, w, cap):
        if not cap:
            return
        assert cap > 0 and v != w
        a = [w, cap]
        b = [v, 0, a]
        a.append(b)
        self.adj[v].append(a)
        self.adj[w].append(b)
        self.edges.append((v, w, cap, a))

    def solve(self):
        graph = self.adj
        bound = 1+sum(e[1] for e in graph[0])
        value0 = 0

        def send(x, upper):
            if x == 1:
                return upper
            arcs = graph[x]
            while it[x] < len(arcs):
                e = arcs[it[x]]
                y = e[0]
                if e[1] and level[y] == level[x]+1:
                    u = send(y, min(upper, e[1]))
                    if u:
                        e[1] -= u
                        e[2][1] += u
                        return u
                it[x] += 1
            level[x] = -1
            return 0

        while True:
            level = [-1]*len(graph)
            level[0] = 0
            queue = [0]
            for x in queue:
                for y, cap, _ in graph[x]:
                    if cap and level[y] < 0:
                        level[y] = level[x]+1
                        queue.append(y)
            if level[1] == -1:
                break
            it = [0]*len(graph)
            while u := send(0, bound):
                value0 += u
        # Audit a feasible integer flow and the matching cut independently.
        net = [0]*len(graph)
        cut = 0
        for v, w, cap, e in self.edges:
            assert e[0] == w and e[2][0] == v
            u = e[2][1]
            assert u+e[1] == cap and 0 <= u <= cap
            net[v] -= u
            net[w] += u
            if level[v] >= 0 > level[w]:
                cut += cap
            e.pop()  # break paired references as the network is discarded
        assert value0 == cut and net[:2] == [-cut, cut] and not any(net[2:])
        return value0


FLOW_GENERAL = (
    "00000000000000000000000000011010010110001102010120100010220113101201020220233011"
    "02303012231302203020332202203011213303130123310303311312023321302222030231323313"
    "23013233221230303123222033203223022123030223131232132203013023223133032313113312"
    "20332003223123212303203123121203113122202003020321220220221303002220120223210030"
    "120301200220")
FLOW_AFFINE = (
    "00000000000000000000000010000101101000102100021020202011201100220113120220201221"
    "02130110222201121020221120202222202212012112120201202211002022112010222222021010"
    "20002111221020202120121201201220022010221021010120012020020020111210201001010021"
    "01001000102001010000110000020010000000001000001000000001000000000000010000000000"
    "0000")


def flow_comparison(M, affine, tags, rate=21, coef=31):
    # Effective atoms. Use integer scaling for *all* capacities.
    X = smooth_list(FOUR, M)
    A = tuple(i for i in X if i >= 7)
    D = tuple(i for i in A if not affine or i % 8 == 0 or i % 14 == 0)
    grid = lcm(*X)*35*10**13
    code = {i:encode(i, CHANGE_5) for i in X}
    lower = {i:tuple(j for j in A if j < i and code[i] % code[j] == 0) for i in A}
    row = {i:tuple(j for j in A if code[j] % code[i] == 0) for i in D}
    mass = {i:(6 if i % 2 == 0 else 10)*(grid//(35*i)) for i in X}
    first = (8, 14) if affine else (1,)
    tail = delta(first, CHANGE_5) - R(sum(mass[i] for i in X if any(
        code[i] % (k*2**exponent(k, 5)) == 0 for k in first)), grid)
    f = {i:i*sum(mass[j] for j in row[i]) for i in D}
    z = {i:integer_root((coef*10**4)**5*f[i]**4//grid**4, 5) for i in D}
    assert all(0 < z[i] < 10**6 and 0 < f[i] <= grid for i in D) and tail > 0
    unit = rate*(grid//10**13)

    def cost(i, future):
        pos = {j:2+2*k for k, j in enumerate(j for j in future
              if code[j] % code[i] and code[i] % code[j])}
        base = 2+2*len(pos)
        cells = {u:base+j for j, u in enumerate(row[i])}
        network = IntegerFlow(base+len(cells))
        demands = {j:2*z[i]*z[j]*gcd(i,j)*(unit//j) for j in pos}
        total = sum(demands.values())
        for u, t in cells.items():
            network.arc(0, t, i*mass[u])
            for j in lower[u]:
                if j in pos:
                    network.arc(t, pos[j], total)
        for j, t in pos.items():
            network.arc(0, t+1, demands[j])
            network.arc(t, 1, demands[j])
            for k in lower[j]:
                if k in pos:
                    network.arc(t+1, pos[k], total)
        gap = total-network.solve()
        assert 0 <= gap <= total
        if M < 30:
            # Compare the antichain deficit with the literal maximum.
            direct = max(
                sum(demands[j] for j in E)-i*sum(mass[u] for u in cells
                    if any(code[u] % code[j] == 0 for j in E))
                for E in subsets(tuple(sorted(pos))) if all(code[j] % code[k] for k,j in combinations(E,2))
            )
            assert gap == direct
        value0 = f[i]-unit*z[i]*(2*10**6-z[i])+gap
        return ceil_div(max(0, value0), i)

    # Four ordered buckets. This choice affects strength only.
    order = tuple(i for _,i in sorted(zip(tags, D, strict=True)))
    assert sorted(order) == list(D)
    charge = {i:cost(i, order[a+1:]) for a, i in enumerate(order)}
    active = {i:2*k+2 for k,i in enumerate(j for j in D if charge[j])}
    network = IntegerFlow(2+2*len(active))
    total = sum(charge.values())
    for i, t in active.items():
        network.arc(0, t, charge[i])
        network.arc(t+1, 1, charge[i])
        for j in lower[i]:
            if j in active:
                network.arc(t, active[j]+1, total)
    residual = total-network.solve()
    if M < 30:
        assert residual == max(sum(charge[j] for j in E) for E in subsets(D)
            if all(code[j] % code[i] for i,j in combinations(E,2)))
    cost0 = R(residual, grid)
    return tail, cost0


def additive_checks():
    # Literal antichains check both flows, including a positive-deficit example.
    a,b = flow_comparison(21,False,"0"*11)
    assert b == 0
    a1,b1 = flow_comparison(21,False,"0"*11,11,15)
    assert a1 == a and b1 > 0
    for affine, M, tags, eps, eta in (
        (False,10000,FLOW_GENERAL,R(313,100000),R(688,10000)),
        (True,30000,FLOW_AFFINE,R(150,100000),R(391,10000))):
        tail0, residual = flow_comparison(M, affine, tags)
        assert tail0+residual < eps
        bounds = [ceil_div(10**9*x.numerator, x.denominator)
                  for x in (tail0,residual,tail0+residual)]
        assert bounds == ([1123554,373862,1497415] if affine else [2853984,268035,3122018])
        for total in (R(755,1000),R(825,1000)):
            assert R(3,4)*(1+R(6,5))*total*eps < (R(3,4)-R(21,10)*R(32661,100000))*eta
        print("Flow comparison in billionths", M, len(tags), bounds)


# A7 with a discount at one order and the full five-prime descent.
CHANGE_57 = ((5,2),(7,2))
W14 = (16,20,24,30,36,40,50,54)


def discounted_seven():
    # R has the new comparison without loss.
    name, N, *_, orders = MODEL_ROWS[2]
    assert name == "PSL2(7)" and N == 168
    assert merged_order_check(tuple(map(int,orders.split())),FOUR,(2,1,2,2),True) == (33,0,0)
    # Alternatively use the order list of GL3(2) directly.
    U,_,_ = full_projective_orders(3,2)
    assert merged_order_check(tuple(sorted(U)),FOUR,(2,1,2,2),True)[1:] == (0,0)
    G = PermutationModel([bytes(s) for s in permutations(range(7)) if even(s)]).lattice((5,7))
    assert G.n == 2520 and G.counts == (3785,39)
    assert G.sizes == (1,2,3,4,5,6,7,8,9,10,12,18,20,21,24,36,60,72,120,168,360)
    assert not any(v % 35 == 0 for v in G.sizes)
    assert not any(m % 21 == 0 for m in G.exps)
    labels = {encode(a,CHANGE_57):a for a in G.sizes if a != 5}
    assert len(labels) == len(G.sizes)-1
    F = sorted((tuple(sorted([labels[e] for e in T]+x)) for T in antichains(tuple(labels))
                for x in ([],[5]) if T or x), key=lambda S:(len(S),S))
    assert len(F) == len(set(F)) == 515

    @cache
    def goal(S):
        full = G.n * delta((G.n//s for s in S),CHANGE_57)
        normal = G.n * delta((G.n//s for s in S if s != 5),CHANGE_57)
        value0 = (2*full+normal)/3
        return ceil_div(value0.numerator, value0.denominator)

    assert goal((4,5,7,9)) == 19
    assert G.n*delta((G.n//s for s in (4,5,7,9)),CHANGE_57) == 20
    Q = [FamilyProof(G,c,goal,True) for c in (7,5)]
    passed = {()}
    for A in F:
        assert all(A[:j]+A[j+1:] in passed for j in range(len(A)))
        assert any(test.prove(A) for test in Q), A
        passed.add(A)
    assert len(passed) == 516
    print("A7 discounted at order 5, subgroup counts, families, search nodes",
          G.counts,len(F),sum(test.nodes for test in Q))
    for test in Q:
        test.geo.clear()


def five_final_local(p):
    assert p in (11,13)
    X = FOUR+(p,)
    P = geometric(X)
    sigma = R(5,8)

    def cost(D):
        return P*delta(D,CHANGE_57)

    def weight(D, req=()):
        return filtered_weight(p,D,req,CHANGE_57)

    def over(ps, threshold, absent=(), base=(1,)):
        # Minima for a specified monoid with lower threshold and omissions.
        L = list(base)
        seen = set()
        ans = []
        for d in L:
            if d in seen:
                continue
            seen.add(d)
            if d >= threshold and d not in absent:
                ans.append(d)
            else:
                L.extend(d*q for q in ps)
        return minimal(ans)

    def show(vals):
        return [ceil_div(v.numerator*10**6,v.denominator) for v in vals]

    # At even 235-smooth values >=16 distinct from 18, a divisor in W14 exists.
    assert set(over((2,3,5),16,(18,),(2,))) <= set(W14)
    # In the residual without R, degree 16 in a 235-image has subdegrees
    # supported on 235, at least 5 and not 8 or 9. They are all multiples of 5.
    valid = [d for d in smooth_list((2,3,5),15) if d >= 5 and d not in (8,9)]
    assert all(all(k % 5 == 0 for k in row) for j in (1,2,3)
               for row in product(valid,repeat=j) if sum(row) == 15)
    assert all(g % 8 == 0 or all((16*j//g-1) % 5 for j in range(1,g//2+1))
               for g in divisors(16))

    def case(base, required, least, absent=()):
        # Full threshold and lower bound eight on the p'-part.
        # Grow p'-part before allowing further factors of p.
        core = over(FOUR,8,(12,),base)
        return weight(over(X,least,absent,core),required)

    core = (2,3,5)
    mixed = [
        weight(over(core,16,(18,),(8,5)),(16,)),
        weight(over(core,20)+(16*7,16*p)),
        case((8,28,70),(8,),8),
        case((9,84),(9,),9),
        case((10,45,42),(10,),10),
        max(case((7,v),(14,),14) for v in (24,30,32,36,40,50,54,60,80,100)),
        case((15,21,35),(15,),15),
        case((8,20,30),(16,),16),
        case((8,28,70),(16,),16),
        case((9,84,256),(18,),18),
        case((10,45,42,512),(20,),20),
        case((8,14,729),(24,),21),
        case((8,14,21),(24,),21),
        case((10,3),(30,),21,(24,9*p,12*p)),
        case((15,21,35,4),(30,),21,(24,)),
        weight(over(FOUR,21,base=(8,28,70))+over(X,8*p)),
        weight(over(FOUR,21,(24,30))+tuple(p*d for d in over(FOUR,9,(12,)))),
    ]
    assert set(over(core,24,(),(2,))) <= {24,30,32,36,40,50,54,60,80,100}
    print("Mixed layers",p, show(mixed))
    assert show(mixed) == (
        [561459,591436,601563,572917,603473,601563,550000,572396,471355,413864,
         458982,502240,500000,590594,549480,550672,601274] if p == 11 else
        [552952,581646,592448,564237,594329,592448,541667,562066,462240,405138,
         449818,490488,488282,579261,538195,518423,585793])
    assert max(mixed) <= R(121,200)
    # Even if the true 235-part of d is not fixed, none of 8,9,10,12,16,18,20
    # can occur as the stabilizer degree of one of two Sylow orbits at 14.
    for bases in ((8,28,70),(9,84),(10,45,42),(8,20,30),(9,84,256),(10,45,42,512)):
        assert all(14 % u for u in bases)
    # The p-generated case, including the 12-space exception at 11.
    allp = P/p
    if p == 11:
        near = max(cost((12,22,165)),cost((12,33,44,110,154,242)))
        assert minimal(lcm(*(comb(12,t)//gcd(comb(12,t),11*comb(j,t))
                             for t in range(1,min(3,j)+1))) for j in range(1,7)) == (2,15)
        assert [d for d in divisors(30) if d % 5 == 0 and 10 % d == 0
                and (30//d) % 5 == 1] == [5]
    else:
        near = max(cost((n,)+tuple(comb(n,j) for j in range(2,n-p+1))+
                        tuple(p*q for q in factors(n))) for n in (14,15,16))
    U = minimal(admission(FOUR,p,300)+[d for d in smooth_list(FOUR,2100) if d>300])
    assert [d for d in smooth_list(FOUR,2*p) if any(not d % k for k in U)] == (
        [12] if p == 11 else [14,15,16])
    common = [geometric(FOUR)/301+(geometric(FOUR)-1)/(p-1)]
    for b in smooth_list(FOUR,300):
        if any(not b % k for k in U):
            even_cover = over(FOUR,2*p+1,base=(lcm(b,2),))
            common.append(weight(even_cover+tuple(p*q for q in FOUR),(2*p,)))
    tail = []
    pos = (3*p,4*p,5*p,7*p,p*p)
    if p == 13:
        shapes = orbit_shapes(p,30)
        assert tuple(shapes) == (14,15,16,27,28) and shapes[28] == [(27,)]
        for n in (28,30):
            k = n//2
            assert 2**ceil_div(k,k-p) > 40
            for m in (30,32,40):
                if m <= n:
                    continue
                if n == 28:
                    assert not incidence_ok(n,(27,),m)
                assert all(m % comb(k,j) for j in range(1,k-p+1))
                assert all(d % 2 or d % p != 2 for d in divisors(m) if d > p)
        for n, omit in ((27,()), (28,(30,32,40)), (30,(32,40))):
            tail.append(weight(over(FOUR,n,omit,U)+pos,(n,)))
    tail.append(weight(over(FOUR,23 if p == 11 else 32,(),U)+pos))
    last = [allp,near,max(common)]+tail
    print("All parts active at F",p,show(last))
    assert show(last) == ([437500,589963,534723,567689] if p == 11 else
                          [364584,494792,390625,558450,582076,594477,594911])
    assert max(last) <= R(121,200)
    # Charge all discounted terms to the upper residual.
    all_H = P*delta(over(X,8),CHANGE_5)
    assert all_H <= R(21,10)
    assert delta((8,14),CHANGE_5) == R(5,28)
    assert R(1,3*504)/(1-R(2,3*504)) == R(1,1510)
    for eta, frac in ((R(9,100),R(1)),(R(2,100),R(5,28))):
        assert R(21,10)*frac*(1+R(9,10)) < R(3,100)*1510*eta
    assert R(121,200)/sigma + R(3,100) < 1




def squared_types():
    # Elementary warm-ups and distribution checks for (99).
    assert 260*256 < 512*254 and 261*256 < 512*254
    for p in (2,3,5,7,11,101):
        for u in (R(1),R(101,100),R(6,5)):
            # Finite initial geometric sum plus its exact tail.
            t = u/p
            assert p*t*t < 1 and t < 1
            L = 6
            # Tilted minimum at (i,j) has law (1-t^2)*t^(2k).
            mass = sum(p**min(i,j)*(1-t)**2*t**(i+j)
                       for i in range(L) for j in range(L))
            strip = sum(2*p**i*(1-t)*t**i*t**L for i in range(L))
            full = (1-t*t)/(1-p*t*t)
            assert mass+strip+(p*t*t)**L*full == full
    for t,b in ((R(1,2),R(5,3)),(R(1),R(11,4))):
        assert sum(t**k/factorial(k) for k in range(4))+t**4/(24*(1-t/5)) < b
    low = R(64,3)
    assert (R(5,3)-1)*(low+R(186,100))/(low-1) < 1
    assert (R(11,4)-1)*(low+R(186,100))/(low-1) < 2
    assert R(11,4)**2 < 8 and 2*R(7,10)*32+6 < 2*32
    assert 2048*3*3*27 < 2**19
    assert 2**32 > 16*32*(2*32+3)
    assert 2*32*(2*32+3) > 33*(2*33+3)
    # Divisor-function constant and both tilted coefficient bounds.
    assert R(14,13)**6 < 2
    C = prod(max(R((a+1)**6,p**a) for a in range(13)) for p in prime_list(63))
    assert C < 2**48
    assert 8*(2*32+6) < 32*32 and 32+24+1 < 64
    assert (24*32+1) < 2**16 and 8*2**8+1 < 2**12
    assert R(33,32)**2 < 2
    # In (103) use the integer upper bound 2^13 at 256 for 2^(B/20).
    j = 256
    assert R(j+2,j+1)**9/2 < R(3,4)
    assert R(j+2,j+1)**16/2 < R(3,4)**2 and R(3,4)**20*2 < 1
    v = R(24*2**13,9*j*j)*(R(2**50*(j+1)**9,2**j)+R(2**62*(j+1)**8,2**(j//2)))
    assert v < R(1,10) and R(25,11)**40 < 2**256
    print("Sum over arbitrary mixed large types, ceiling in millionths",
          ceil_div(10**6*v.numerator,v.denominator))


def residual_certificates():
    cyclic_design_obstructions()
    local_seventeen_nineteen(17)
    local_seventeen_nineteen(19)
    marked_arithmetic()
    additive_checks()
    marked_arithmetic(sharpen=True)
    discounted_seven()
    five_final_local(11)
    five_final_local(13)
    squared_types()


def original_certificates():
    old_numeric()
    antichain_box()
    nesting()
    elementary_permutations()
    saved = group_tests()
    products(saved)
    controls(saved)
    degree_checks()
    seven()
    marked_fibers()
    larger_four()
    mixed_series()
    psl2_bounds()
    alternating_bounds()
    concrete_seven()
    small_alternating()
    alternating_bridge()
    cone_constants()
    all_small_fields()
    all_large_fields()
    repeated_alternating()
    more_alternating()


def model_certificates():
    column_check()
    check_models()


def prime_certificates():
    improved_four()
    four_check()
    small_degree_exclusions()
    assert five_prime_scan() == []
    residual_four()
    five_without_core()
    five_structure()
    affine23_price()
    marked_arithmetic(23)
    marked_arithmetic(29)
    bad_triangles()
    alternating_endgame()


def classical_certificates():
    higher_finite()
    sp_scan()
    un_scan()
    orth_scan()


def main():
    # Independent calculations. Re-read only this script in fresh
    # standard-library interpreters. Report results in deterministic order.
    import os
    import subprocess
    import sys

    tasks = (original_certificates, model_certificates, prime_certificates,
             classical_certificates, residual_certificates)
    if os.environ.get('HS_SERIAL') == '1':
        for test in tasks:
            test()
    else:
        procs = []
        try:
            for test in tasks:
                cmd = [sys.executable, "-B", "-c",
                       "import runpy,sys; runpy.run_path(sys.argv[1])[sys.argv[2]]()",
                       os.path.abspath(__file__), test.__name__]
                procs.append(subprocess.Popen(cmd, stdout=subprocess.PIPE))
            for test, proc in zip(tasks, procs, strict=True):
                out, _ = proc.communicate()
                print(out.decode(), end="", flush=True)
                if proc.returncode:
                    raise RuntimeError(f"{test.__name__} failed with status {proc.returncode}")
        finally:
            for proc in procs:
                if proc.poll() is None:
                    proc.terminate()
                    proc.wait()
    print("All exact checks passed, including independent Stage 1 certificates.")


if __name__ == "__main__":
    main()

