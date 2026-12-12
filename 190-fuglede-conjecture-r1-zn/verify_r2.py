#!/usr/bin/env python3
"""Track 190, Stage 2. Independent, deterministic, exact, standard library only.

Run with Python 3.10+. No archive imports, network, files, randomness or floats.
For spectrality the main oracle sums squares over all primitive characters
using integer Moebius inversion. The local matrix oracle uses a separate
cyclotomic power basis. A third check computes ranks in finite fields.
"""
import sys
from collections import Counter, defaultdict
from functools import cache, lru_cache
from itertools import combinations, product
from math import gcd, isqrt, prod

if not __debug__ or sys.flags.optimize:
    raise SystemExit("Optimized Python is disabled. Run python3 verify_r2.py.")

stats = Counter()
coverage = set()


@cache
def divs(n):
    lo = [d for d in range(1, isqrt(n) + 1) if n % d == 0]
    return tuple(lo + [n // d for d in reversed(lo) if n // d != d])


@cache
def primes(n):
    return tuple(d for d in divs(n) if len(divs(d)) == 2)


@cache
def vp(n, p):
    assert n > 0 and p >= 2
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


@cache
def mobius(n):
    return 0 if any(n % (r*r) == 0 for r in primes(n)) else (-1)**len(primes(n))


def energy(weights, d):
    """Sum over primitive d-th roots of squared modulus of a signed mask."""
    total = 0
    for l in divs(d):
        mu = mobius(d // l)
        if mu:
            folded = defaultdict(int)
            for x, w in weights.items():
                folded[x % l] += w
            total += mu * l * sum(z*z for z in folded.values())
    assert total >= 0
    return total


@lru_cache(maxsize=60000)
def zero_at(X, d):
    return energy(Counter(X), d) == 0


@lru_cache(maxsize=50000)
def same_sum(X, Y, d):
    if X == Y:
        return True
    z = Counter(X)
    z.subtract(Y)
    return energy(z, d) == 0


def order(x, m):
    return m // gcd(m, x)


@lru_cache(maxsize=30000)
def profile(X, N):
    return frozenset(order(x-y, N) for x, y in combinations(X, 2))


def unique(X, N):
    return bool(X) and len(set(X)) == len(X) and all(0 <= x < N for x in X)


def pair_ok(A, B, N):
    return (len(A) == len(B) and unique(A, N) and unique(B, N)
            and all(zero_at(B, d) for d in profile(A, N))
            and all(zero_at(A, d) for d in profile(B, N)))


def pair(A, B, N):
    assert pair_ok(A, B, N), ("spectrality", N, len(A), A[:6], B[:6])
    stats["spectral pair checks"] += 1


def direct(A, D, N):
    assert len(A)*len(D) == N
    assert len({(x+y) % N for x in A for y in D}) == N, ("tiling", N, A[:5], D[:5])
    stats["unique-sum checks"] += 1


@cache
def crt_basis(mods, dual):
    N = prod(mods)
    assert all(gcd(r, s) == 1 for r, s in combinations(mods, 2))
    return tuple(0 if r == 1 else N//r * (1 if dual else pow(N//r, -1, r)) for r in mods)


def crt(coords, mods, dual=False):
    return sum(x*c for x, c in zip(coords, crt_basis(mods, dual), strict=True)) % prod(mods)


def coords(value, mods, dual=False):
    N = prod(mods)
    return tuple((value * (pow(N//r, -1, r) if dual and r > 1 else 1)) % r for r in mods)


def pack(U, P, b, dual=False):
    return tuple(crt(point, (P, b), dual) for point in U)


def split(U, P, b, dual=False):
    return tuple(coords(x, (P, b), dual) for x in U)


def pair2(A, B, P, b):
    X, Y = pack(A, P, b), pack(B, P, b, True)
    pair(X, Y, P*b)
    assert split(X, P, b) == A and split(Y, P, b, True) == B


def partition(U, power):
    groups = defaultdict(list)
    for z, x in U:
        groups[z % power].append((z, x))
    return {u: tuple(g) for u, g in groups.items()}


def mult(U):
    return max(Counter(x for _, x in U).values(), default=0)


def digits(p, places):
    places = tuple(places)
    return tuple(sum(d*p**h for h, d in zip(places, a, strict=True))
                 for a in product(range(p), repeat=len(places)))


def pure(U, p, n):
    X = tuple(z for z, _ in U)
    ans = frozenset(j for j in range(1, n+1) if zero_at(X, p**j))
    assert len(ans) <= vp(len(U), p)
    return ans


def signature(U, p, n, b):
    ans = defaultdict(set)
    for (z, x), (w, y) in combinations(U, 2):
        j = n - vp(abs(z-w), p) if z != w else 0
        ans[j].add(order(x-y, b))
    return ans


def weighted_tests(A, B, p, n, b):
    """Every realized combination of p-order and auxiliary order, one direction."""
    sig = signature(A, p, n, b)
    for j in range(n+1):
        ds = sig[j] | ({1} if j and j in pure(B, p, n) else set())
        if not ds:
            continue
        if j == 0:
            assert 1 not in ds
            for d in ds:
                assert zero_at(tuple(y for _, y in B), d)
            continue
        step = p**(j-1)
        for group in partition(B, step).values():
            bins = [[] for _ in range(p)]
            for w, y in group:
                bins[w//step % p].append(y)
            bins = [tuple(sorted(xs)) for xs in bins]
            for d in ds:
                assert all(same_sum(bins[0], L, d) for L in bins[1:])
                stats["weighted child equalities"] += 1
    return sig


# Exact ring Z[X]/Phi_b. This part is independent of the energy oracle.
def divide(f, g):
    assert g[-1] == 1
    rem = list(f)
    q = [0]*max(0, len(f)-len(g)+1)
    terms = [(i, u) for i, u in enumerate(g) if u]
    for j in reversed(range(len(q))):
        q[j] = a = rem[j+len(g)-1]
        if a:
            for i, u in terms:
                rem[i+j] -= a*u
    assert not any(rem[len(g)-1:])
    return tuple(q), tuple((rem + [0]*(len(g)-1))[:len(g)-1])


@cache
def cyclo(d):
    f = (-1,) + (0,)*(d-1) + (1,)
    for l in divs(d)[:-1]:
        f, rest = divide(f, cyclo(l))
        assert not any(rest)
    assert len(f)-1 == sum(gcd(i, d) == 1 for i in range(d))
    return f


class Ring:
    def __init__(self, b):
        self.b = b
        self.f = cyclo(b)
        self.r = len(self.f)-1
        self.z = (0,)*self.r

    def roots(self, powers):
        a = [0]*self.b
        for t in powers:
            a[t % self.b] += 1
        return divide(a, self.f)[1]

    def add(self, values):
        return tuple(map(sum, zip(*values, strict=True)))

    @lru_cache(maxsize=20000)
    def mul(self, x, y):
        if x == self.z or y == self.z:
            return self.z
        a = [0]*(2*self.r-1)
        for i, u in enumerate(x):
            if u:
                for j, v in enumerate(y):
                    if v:
                        a[i+j] += u*v
        return divide(a, self.f)[1]


@cache
def ring(b):
    return Ring(b)


def exact_pencil(A, B, b, p, row_place, col_place, k, mode):
    """Compute each entry of the local identities, including both ES and SE."""
    R = ring(b)
    rows = range(len(A))
    def mat(f):
        return tuple(tuple(f(i, j) for j in rows) for i in rows)
    def scale(X, c):
        return mat(lambda i, j: tuple(c*u for u in X[i][j]))
    def add(*Xs):
        return mat(lambda i, j: R.add([X[i][j] for X in Xs]))
    def mm(X, Y):
        return mat(lambda i, j: R.add([R.mul(X[i][w], Y[w][j]) for w in rows]))
    def block(X, different):
        return mat(lambda i, j: X[i][j] if ((A[i][0]//row_place - A[j][0]//row_place) % p != 0)
                   == different else R.z)
    Q = []
    for t in range(p):
        Y = tuple(y for w, y in B if w//col_place % p == t)
        if not Y:
            stats["empty pencil children"] += 1
        vals = {delta: R.roots(delta*y for y in Y)
                for delta in {(x-x1) % b for _, x in A for _, x1 in A}}
        T = mat(lambda i, j: vals[(A[i][1]-A[j][1]) % b])
        assert mm(T, T) == scale(T, k)
        Q.append(T)
    E = block(Q[0], True)
    assert all(block(T, True) == E for T in Q)
    D = [block(T, False) for T in Q]
    S = add(*D)
    assert mm(S, S) == scale(S, k)
    assert mm(S, E) == mm(E, S) == scale(E, k)
    E2 = mm(E, E)
    assert scale(block(E2, True), p) == scale(E, k*(p-2))
    for T in D:
        assert add(mm(T, T), block(E2, False)) == scale(T, k)
    nonzero = E != scale(E, 0)
    if mode == "free":
        assert all(T == Q[0] for T in Q)
        assert all(scale(T, p) == S for T in D)
        stats["nonzero common free off-blocks"] += int(nonzero)
    elif mode == "unused" or mode == "parity":
        assert not nonzero
    elif mode == "control":
        assert nonzero
    else:
        raise ValueError(mode)
    stats["exact cyclotomic Gram pencils"] += 1


@cache
def residue_field(b, k):
    """Prime field with a primitive b-th root and nonzero k."""
    l = 1
    while True:
        r = 1+b*l
        if k % r and len(divs(r)) == 2:
            for z in range(1, r):
                if pow(z, b, r) == 1 and all(pow(z, b//p, r) != 1 for p in primes(b)):
                    return r, tuple(pow(z, j, r) for j in range(b))
        l += 1


def rectangle_rank(A, B, b, k):
    # The integer trace calculation is checked separately. No repetition
    # affects the rank after row and column phases have been stripped.
    r, powers = residue_field(b, k)
    X = sorted({x for _, x in A})
    Y = sorted({y for _, y in B})
    if len(Y) > len(X):
        X, Y = Y, X
    pivots = {}
    for x in X:
        row = [powers[x*y % b] for y in Y]
        for j in range(len(row)):
            if not row[j]:
                continue
            if j not in pivots:
                inv = pow(row[j], -1, r)
                pivots[j] = [t*inv % r for t in row]
                break
            c = row[j]
            w = pivots[j]
            for l in range(j, len(row)):
                row[l] = (row[l]-c*w[l]) % r
    stats["finite-field rectangle ranks"] += 1
    return len(pivots)


@lru_cache(maxsize=16000)
def shifted_histograms(counts,b,sign):
    # For W W* W at a label x (or y), only the multiplicities of
    # differences from that label enter. Repeated histograms need one test.
    return frozenset(tuple(sorted((sign*(x-u) % b,m) for u,m in counts))
                     for x,_ in counts)


@lru_cache(maxsize=100000)
def triple_product_is_zero(R,C,b,k):
    coeff = Counter({0:-k})
    for u,a in R:
        for v,d in C:
            coeff[u*v % b] += a*d
    stats["distinct triple-product polynomial tests"] += 1
    return energy(coeff,b) == 0


def check_triple_product(X,Y,b,k):
    # Divide (W W* W - k W) at (x,y) by zeta_b^(xy). What remains is
    # the sum over x',y' of zeta_b^((x-x')*(y'-y)), minus k.
    R = shifted_histograms(tuple(sorted(Counter(x for _,x in X).items())),b,1)
    C = shifted_histograms(tuple(sorted(Counter(y for _,y in Y).items())),b,-1)
    assert all(triple_product_is_zero(r,c,b,k) for r in R for c in C)
    stats["exact complementary Gram entry checks"] += len(X)*len(Y)


def cut_checks(A, B, p, n, b, I, J):
    k, v = len(A), len(J)
    P = p**n
    for h in range(n+1):
        R = partition(A, p**h)
        C = partition(B, p**(n-h))
        a, d = sum(i <= h for i in I), sum(j <= n-h for j in J)
        assert min(vp(len(g), p) for g in R.values()) == v-a
        assert min(vp(len(g), p) for g in C.values()) == v-d
        assert a+d == v
        for alpha, X in R.items():
            for beta, Y in C.items():
                x, y = mult(X), mult(Y)
                assert x <= p**d and y <= p**a and b*x*y >= k
                assert (len(X)*len(Y)) % k == 0
                check_triple_product(X,Y,b,k)
                rank = rectangle_rank(X, Y, b, k)
                assert k*rank == len(X)*len(Y)
                assert all((z*w-z*beta-alpha*w+alpha*beta) % P == 0
                           for z, _ in X for w, _ in Y)
                stats["complementary rectangles"] += 1
        stats["matched cuts"] += 1


def all_deltas(X, b):
    return {order(x-y, b) for _, x in X for _, y in X}


def local_free_checks(A, B, p, n, b, j, detailed):
    k, i = len(A), n+1-j
    row_place, col_place = p**(i-1), p**(j-1)
    for alpha, X in partition(A, row_place).items():
        ds = all_deltas(X, b)
        Xs = partition(X, p*row_place)
        assert len(Xs) == p
        for beta, Y in partition(B, col_place).items():
            Ys = partition(Y, p*col_place)
            assert len(Ys) == p
            labels = []
            for t in range(p):
                T = Ys[beta+t*col_place]
                labels.append(tuple(sorted(y for _, y in T)))
                for u in range(p):
                    U = Xs[alpha+u*row_place]
                    assert mult(U)*mult(T) <= p**(vp(k,p)-1)
                    assert b*mult(U)*mult(T) < k
                    stats["strict child norm bounds"] += 1
            for d in ds:
                assert all(same_sum(labels[0], L, d) for L in labels[1:])
                stats["whole stripped Gram equalities"] += 1
            if detailed and len(X) <= 23 and b <= 80:
                exact_pencil(X, Y, b, p, row_place, col_place, k, "free")
            elif detailed:
                # The equalities above compare all entries, even for large roots.
                stats["large Gram pencils by character energy"] += 1


def delete_unused(A, B, p, n, b, detailed=False):
    """Lemma 1, every intermediate floor and every changed inner product."""
    k = len(A)
    assert p > 2 and k % p and b % p
    if n:
        stats["full unused-power descents"] += 1
    while n:
        h = p**(n-1)
        pair2(A, B, p*h, b)
        ds = {order(x-y, b) for z, x in A for w, y in A if (z-w) % p}
        for group in partition(B, p*h).values():
            labels = tuple(y for _, y in group)
            assert all(zero_at(labels, d) for d in ds)
        if detailed:
            groups = partition(B, h)
            for g in range(h):
                if k <= 18 and b <= 80:
                    exact_pencil(A, groups.get(g, ()), b, p, 1, h, k, "unused")
        for (z, _), (w, _) in combinations(A, 2):
            if (z-w) % p == 0:
                assert z-w == p*(z//p-w//p)
        for l in (0, 1, 3, 7):
            modulus = p**(2*l+1)
            assert (pow(k*(p-2), -1, modulus)*k*(p-2)) % modulus == 1
        A = tuple((z//p, x) for z, x in A)
        B = tuple((w % h, y) for w, y in B)
        pair2(A, B, h, b)
        n -= 1
        stats["unused-power floor steps"] += 1
    X, Y = tuple(x for _, x in A), tuple(y for _, y in B)
    pair(X, Y, b)
    return X, Y


def selectors(U, p, j, exhaustive=False):
    place = p**(j-1)
    parents = sorted(partition(U, place))
    patterns = [tuple(0 for _ in parents), tuple(p-1 for _ in parents)]
    if exhaustive and p**len(parents) <= 81:
        patterns = list(product(range(p), repeat=len(parents)))
    else:
        if exhaustive:
            patterns.extend((t,)*len(parents) for t in range(1, p-1))
        patterns.extend(tuple((i + (j+1)*x + x//p + z) % p for i, x in enumerate(parents))
                        for z in range(2))
        patterns.append(tuple(i % p for i in range(len(parents))))
    return [dict(zip(parents, a, strict=True)) for a in dict.fromkeys(patterns)]


def erase(U, p, j, selector):
    step = p**(j-1)
    keep = tuple((z, x) for z, x in U if z//step % p == selector[z % step])
    out = tuple((z % step + step*(z//(step*p)), x) for z, x in keep)
    assert len(set(out)) == len(out) == len(U)//p
    for (old, x), (new, y) in zip(keep, out, strict=True):
        assert x == y and old == new % step + step*(selector[new % step] + p*(new//step))
    return keep, out


def shifted(J, j):
    return frozenset(h - int(h > j) for h in J if h != j)


def compare_rows(keep, short, p, n, j, b, J):
    """Check all actual new orders and phase relations for one retention."""
    i, P = n+1-j, p**n
    step = p**(i-1)
    for r, t in combinations(range(len(keep)), 2):
        z, x = keep[r]
        w, y = keep[t]
        dz = z-w
        new_dz = short[r][0]-short[t][0]
        if dz % step == 0:
            assert dz == p*new_dz
            assert new_dz % step == 0
            stats["same-parent erasure pairs"] += 1
            if dz == 0:
                stats["equal first coordinates through erasure"] += 1
        else:
            assert order(dz, P) > p**j
            assert order(dz, P) == p*order(new_dz, P//p)
            stats["different-parent erasure pairs"] += 1
            if (dz - new_dz) % P != 0:
                stats["changed integer differences"] += 1
        if dz:
            d = n-vp(abs(dz), p)
            assert d != j
            if d not in J:
                assert n-1-vp(abs(new_dz),p) not in shifted(J, j)
                stats["surviving forbidden levels"] += 1


def erased_checks(A, B, p, n, b, I, J, j, deep=False):
    i = n+1-j
    L = selectors(A, p, i, deep)
    R = selectors(B, p, j, deep)
    As, Bs = [], []
    for U, level, full, opts, out in ((A,i,I,L,As), (B,j,J,R,Bs)):
        for f in opts:
            keep, new = erase(U, p, level, f)
            assert pure(new, p, n-1) == shifted(full, level)
            out.append((keep, new))
            stats["prefix-dependent selectors"] += int(len(set(f.values())) > 1)
    # When all choices fit, use the whole Cartesian product. Larger tests
    # cover every generated selector and multiple independent combinations.
    if len(As)*len(Bs) <= 150 and len(A) <= 100:
        pairs = list(product(range(len(As)), range(len(Bs))))
    else:
        pairs = list(dict.fromkeys([(r, 0) for r in range(len(As))] +
                                   [(0, t) for t in range(len(Bs))] +
                                   [(r, (2*r+1) % len(Bs)) for r in range(len(As))]))
    for r, t in pairs:
        X = As[r][1]
        Y = Bs[t][1]
        pair2(X, Y, p**(n-1), b)
        if b % 2 == 0 and b//2 == len(X)//p**(len(J)-1) and b//2 % 2:
            odd_projection(X, Y, p, n-1, b//2, False)
        stats["independent erasure pair checks"] += 1
    for r in {0, len(As)-1}:
        compare_rows(*As[r], p, n, j, b, J)
    for t in {0, len(Bs)-1}:
        compare_rows(*Bs[t], p, n, i, b, I)
    # Verify the selection rule even for witnesses not in the sampled lists.
    for U, level, levels in ((A,i,J), (B,j,I)):
        step = p**(level-1)
        for (z,_), (w,_) in combinations(U, 2):
            if z == w or n-vp(abs(z-w), p) not in levels:
                assert z % step != w % step or z//step % p == w//step % p
                stats["jointly retainable pairs"] += 1
    coverage.add(("erase", n, j))
    return As[0][1], Bs[0][1]


def terminal(A, B, p, n, b, direction, mixed=False):
    """Use a fixed spectrum while varying only the row selections."""
    while True:
        J = pure(B, p, n)
        if not J:
            break
        j = max(J) if direction == "down" else min(J)
        i = n+1-j
        f = selectors(A, p, i)[-1 if mixed else 0]
        g = selectors(B, p, j)[0]
        A, B = erase(A, p, i, f)[1], erase(B, p, j, g)[1]
        n -= 1
        pair2(A, B, p**n, b)
        assert pure(B, p, n) == shifted(J, j)
    return delete_unused(A, B, p, n, b)


def check_transfer(A, B, p, n, b, D):
    J = pure(B, p, n)
    X, Y = terminal(A, B, p, n, b, "down")
    X2, Y2 = terminal(A, B, p, n, b, "down", True)
    assert Y == Y2
    if set(X) != set(X2):
        stats["different terminal sets with one spectrum"] += 1
    direct(X, D, b)
    direct(X2, D, b)
    if len(J) >= 2:
        X3, Y3 = terminal(A, B, p, n, b, "up", True)
        assert set(Y3) == set(Y)
        direct(X3, D, b)
    E = set((x-y) % b for x in D for y in D)
    for (z,x),(w,y) in combinations(A, 2):
        if z == w or n-vp(abs(z-w), p) not in J:
            assert (x-y) % b not in E
    C = digits(p,[n-j for j in range(1,n+1) if j not in J])
    comp = tuple(crt((c,d), (p**n,b)) for c in C for d in D)
    direct(pack(A, p**n, b), comp, p**n*b)
    stats["fixed-spectrum transfer tests"] += 1


def base_periods(A, B, p, n, s, eps=2):
    """v=0. Check the actual period subgroup after each floor step."""
    assert len(A) == s
    assert {x % s for _,x in A} == {y % s for _,y in B} == set(range(s))
    while n:
        z = {x % s: a % p for a,x in A}
        e = {x % s: x % eps for _,x in A}
        L = {u for u in range(s) if all(z[(x+u) % s] == z[x] for x in range(s))}
        assert L == {u for u in range(s) if len(L) % order(u,s) == 0}
        for group in partition(B,p**n).values():
            Y = tuple(y % s for _,y in group)
            full = tuple(y for _,y in group)
            assert all((y+len(L)) % s in Y for y in Y)
            assert sum(cyclo(eps)) == 2 and eps & (eps-1) == 0
            for u in set(range(s)) - L:
                x = next(x for x in range(s) if z[(x+u) % s] != z[x])
                d = order(u,s)
                h = order(e[(x+u) % s]-e[x],eps)
                assert zero_at(full,d*h) and zero_at(Y,d)
                stats["base unsigned separate child sums"] += 1
                if eps > 2:
                    stats["base higher 2-power projections"] += 1
        A = tuple((a//p,x) for a,x in A)
        n -= 1
        B = tuple((a % p**n,y) for a,y in B)
        pair2(A,B,p**n,eps*s)
        pair2(tuple((a,x % s) for a,x in A),tuple((a,y % s) for a,y in B),p**n,s)
        stats["period subgroups"] += 1


def odd_projection(A, B, p, n, s, detailed):
    assert s % 2 and p % 2 and gcd(p,s) == 1
    X = tuple((a,x % s) for a,x in A)
    Y = tuple((a,y % s) for a,y in B)
    pair2(X,Y,p**n,s)
    if detailed and len(A) == s:
        base_periods(A, B, p, n, s)
    if detailed and len(A) <= 18 and p**n*s <= 200:
        U = tuple((x % 2, crt((a,x%s), (p**n,s))) for a,x in A)
        V = tuple((y % 2, crt((a,y%s), (p**n,s), True)) for a,y in B)
        exact_pencil(U, V, p**n*s, 2, 1, 1, len(A), "parity")
    if len({x % 2 for _, x in A}) == len({x % 2 for _, x in B}) == 2:
        stats["projected pairs with both bits varying"] += 1
    stats["spectral odd projections"] += 1


def dense_case(A, B, p, n, b, deep=False, transfer=True):
    k, v = len(A), vp(len(A),p)
    c = k//p**v
    assert p > 2 and b % p and b < p*c
    pair2(A, B, p**n, b)
    I, J = pure(A,p,n), pure(B,p,n)
    assert I == {n+1-j for j in J} and len(J) == v <= n
    assert all(mult(partition(U,1)[0]) <= p**v for U in (A,B))
    weighted_tests(A,B,p,n,b)
    weighted_tests(B,A,p,n,b)
    cut_checks(A,B,p,n,b,I,J)
    if b == 2*c and c % 2:
        odd_projection(A,B,p,n,c,True)
    if b % c == 0 and b//c > 2 and b//c & (b//c-1) == 0 and c % 2:
        pair2(tuple((z,x % c) for z,x in A),tuple((w,y % c) for w,y in B),p**n,c)
        if not v:
            base_periods(A,B,p,n,c,b//c)
    for j in sorted(J):
        local_free_checks(A,B,p,n,b,j,deep)
        erased_checks(A,B,p,n,b,I,J,j,deep)
    if transfer and b % c == 0 and gcd(c,b//c) == 1:
        D = tuple(range(0,b,c))
        check_transfer(A,B,p,n,b,D)
    stats["dense cases"] += 1
    coverage.add(("p",p))
    coverage.add(("nv",n,v))


# Stage 1 regression checks. Binary polynomials are nonnegative bit vectors.
def bits(poly):
    return sum((c & 1) << i for i,c in enumerate(poly))


def rem2(f,g):
    assert g > 0
    while f.bit_length() >= g.bit_length():
        f ^= g << (f.bit_length()-g.bit_length())
    return f


def mul2(f,g):
    ans = 0
    while g:
        if g & 1:
            ans ^= f
        f <<= 1
        g >>= 1
    return ans


def gcd2(f,g):
    while g:
        f,g = g,rem2(f,g)
    return f


@cache
def period_factor(m,l):
    assert m % l == 0 and m % 2
    acc = 1
    for d in divs(m):
        if l % d:
            f = bits(cyclo(d))
            assert gcd2(acc,f) == 1
            acc = mul2(acc,f)
    assert acc == sum(1 << x for x in range(0,m,l))
    return acc


def parity_levels(X,p,n):
    f = 0
    for x in X:
        f ^= 1 << (x % (p**n))
    assert f.bit_count() % 2
    K = set()
    prev = 1
    for j in range(1,n+1):
        m = p**j
        folded = rem2(f,(1<<m)|1)
        if rem2(f,bits(cyclo(m))) == 0:
            K.add(j)
            chunk = (1 << (m//p))-1
            assert len({(folded >> (t*(m//p))) & chunk for t in range(p)}) == 1
            assert folded.bit_count() == p*prev
        else:
            assert folded.bit_count() >= prev
        prev = folded.bit_count()
    assert prev == f.bit_count() >= p**len(K)
    return K,prev


def stage1_parity(A,B,p,n,s):
    P, k = p**n,len(A)
    v = vp(k,p)
    assert k == p**v*s and s % 2
    J = pure(B,p,n)
    H = set(range(1,n+1)) - J
    assert len(J) == v
    X = tuple((z,x % s) for z,x in A)
    Y = tuple((w,y % s) for w,y in B)
    assert len(set(X)) == len(set(Y)) == k
    sig = signature(X,p,n,s)
    K,W = parity_levels([w for w,_ in Y],p,n)
    assert J <= K and all(j in K for j in range(1,n+1) if 1 in sig[j])
    if W < p**(v+1):
        assert K == J
    if K > J:
        stats["genuinely extra binary zero levels"] += 1
    if W >= p**(v+1):
        stats["large odd supports in actual pairs"] += 1
    # Compare signed and unsigned sums using the spatial packing of the dual tuple.
    M = P*s
    U = pack(Y,P,s)
    signed = {w:(-1)**(y % 2) for w,(_,y) in zip(U,B,strict=True)}
    full = signature(A,p,n,2*s)
    for j in full:
        for d in full[j]:
            a = p**j*(d//gcd(d,2))
            if d % 2:
                assert zero_at(U,a)
            else:
                assert energy(signed,a) == 0
                stats["signed exact-order tests"] += 1
    by_x = defaultdict(list)
    for z,x in X:
        by_x[x].append(z)
    assert set(by_x) == set(range(s))
    for L in by_x.values():
        assert len(L) == p**v
        assert profile(tuple(L),P) == {p**j for j in J}
    for y in range(s):
        fiber = tuple(w for w,x in Y if x == y)
        assert pure(tuple((w,0) for w in fiber),p,n) == J
    if H:
        D = {j:set(divs(s))-sig[j] for j in H}
        intersect = set.intersection(*D.values())
        assert 1 in intersect
        assert all(sig[j] == set(divs(s)) for j in range(max(H)+1,n+1))
        for d in intersect-{1}:
            for x in range(s):
                assert set(by_x[x]) == set(by_x[(x+s//d) % s])
            stats["intersection with nontrivial order"] += 1
        for j in H:
            shift = p**(n-j)
            assert {shift*u % P for u in range(P) if u % p} == {
                z for z in range(P) if order(z,P) == p**j}
    if len(H) == 1:
        i, = H
        coverage.add(("single",n,i))
        h = p**(n-i)
        for prefix in range(h):
            nxt = {}
            for x in range(s):
                cell = [a for a in by_x[x] if a % h == prefix]
                assert len(cell) == p**(i-1)
                vals = {a//h % p for a in cell}
                assert len(vals) == 1
                nxt[x] = next(iter(vals))
            for d in D[i]-{1}:
                for x in range(s):
                    tri = tuple((x+j*(s//d)) % s for j in range(3))
                    assert profile(tri,s) == {d}
                    assert len({nxt[u] for u in tri}) == 1
                    stats["equal-digit saturated triples"] += 1
        stats["single-missing-level cases"] += 1
    return J,K,W


def local_controls():
    # CRT pairing includes dual-unit changes and exact orders of imprimitive roots.
    for P,s in ((1,1),(3,1),(9,5),(5,9),(8,15),(27,35),(49,9)):
        M = P*s
        for u in range(P):
            for h in range(s):
                lam = crt((u,h),(P,s),True)
                assert order(lam,M) == order(u,P)*order(h,s)
                for w,y in product(range(min(P,5)),range(min(s,5))):
                    z = crt((w,y),(P,s))
                    assert (z*lam-s*u*w-P*h*y) % M == 0
                    stats["CRT phase comparisons"] += 1
    # Independent zero oracles and signed-mask parity reduction.
    for m in (3,5,7,9):
        for w in product((-1,0,1), repeat=m):
            mask = {x:c for x,c in enumerate(w) if c}
            plain = tuple(mask)
            for d in divs(m):
                signed = energy(mask,d) == 0
                assert signed == (not any(divide(w,cyclo(d))[1]))
                if signed or zero_at(plain,d):
                    assert rem2(bits(w),bits(cyclo(d))) == 0
                if signed and not zero_at(plain,d):
                    stats["signed-only vanishing incidences"] += 1
            stats["ternary masks"] += 1
    signs = {0:1,3:1,6:-1,1:1,2:1}
    assert energy(signs,3) == 0 and not zero_at(tuple(signs),3)
    for m in (1,3,5,9,15):
        for l in divs(m):
            f = period_factor(m,l)
            for a in range(1 << m):
                invariant = (((a<<l) | (a>>(m-l))) & ((1<<m)-1)) == a
                assert invariant == (rem2(a,f) == 0)
                stats["binary period comparisons"] += 1
    for p,n in ((2,1),(2,2),(2,3),(2,4),(3,1),(3,2),(5,1),(7,1)):
        P = p**n
        for mask in range(1,1<<P):
            X = tuple(i for i in range(P) if mask >> i & 1)
            J = {vp(d,p) for d in profile(X,P)}
            assert len(X) <= p**len(J)
            if len(X) == p**len(J):
                direct(X,digits(p,[n-j for j in range(1,n+1) if j not in J]),P)
            if p % 2 and len(X) % 2:
                parity_levels(X,p,n)
            stats["digit subsets"] += 1
    # Enumerate feasible cells including split parities, prior holes and empty cells.
    for p,j,i in ((3,1,1),(5,1,1),(7,1,1),(3,2,1),(3,2,2)):
        types = Counter()
        for code in range(1 << p**j):
            L = [z for z in range(p**j) if code >> z & 1]
            t = p**(j-i)
            if any(len({z//t % p for z in L if z % t == a}) > 2 for a in range(t)):
                continue
            supp = frozenset(z % p for z in L)
            if len(supp) <= 1:
                assert len(L) <= (p**(i-1) if i == j else 2*p**(j-2))
            types[(supp,len(L))] += 1
        for tri in product(types, repeat=3):
            used = [u for u,k in tri if k]
            if len(used) > 1 and len(frozenset.union(*used)) > 1:
                continue
            total = sum(k for _,k in tri)
            assert total <= 3*p**(j-1)
            if total == 3*p**(j-1):
                assert i == j and all(k == p**(i-1) and len(u) == 1 for u,k in tri)
            stats["compatible triples"] += prod(types[x] for x in tri)
    for s in (3,9,15,25,35,45):
        for d in divs(s)[1:]:
            seen = Counter()
            for a in range(s):
                tri = tuple((a+i*(s//d)) % s for i in range(3))
                assert len(set(tri)) == 3 and profile(tri,s) == {d}
                seen.update(tri)
            assert seen == Counter({a:3 for a in range(s)})
    # A mere omission at the top and the per-parity bounds are insufficient.
    bad = tuple((z,crt((x,int(z==3)),(5,2))) for x in range(5) for z in (0,9,3))
    assert not pure(bad,3,3)
    sig = signature(tuple((z,x % 5) for z,x in bad),3,3,5)
    assert not sig[3] and sig[2] == {1,5} and len(bad) > 2*5
    assert not pair_ok(pack(bad,27,10),tuple(range(15)),270)
    # The p=2 abstract pencil meets the strict bound but differs on its diagonal.
    assert not triple_product_is_zero(((0,1),),((0,1),),5,3)
    for a,d in ((1,4),(4,1)):
        assert a*a+4 == 5*a and d*d+4 == 5*d and (a+d)*2 == 5*2
        assert max(a,d) < 5
    # At norm k, p distinct diagonal projections are a counterexample to Lemma 4
    # with a weakened hypothesis, even at p=3.
    D = [[5*int(i == t) for i in range(3)] for t in range(3)]
    assert all(sum(T) == 5 for T in zip(*D)) and D[0] != D[1]
    assert all(x*x == 5*x for T in D for x in T)
    for r in (2,3,5,7):
        U = tuple((i,0) for i in range(r))
        pair2(U,U,r,1)
        exact_pencil(U,U,1,r,1,1,r,"control")
        assert not pair_ok((0,)*r, (0,)*r, 1)
        stats["excluded Gram hypotheses"] += 1
    # Do not keep the wrong reflected child, or infer a zero from size alone.
    assert pure(((0,0),(1,0),(3,0)),3,2) == set()
    assert len([z for z in (0,3,6) if z % 3 == 0]) != 1
    assert not pair_ok((0,1,2),(0,1,2),9)
    assert not pair_ok((0,0),(0,1),2)


def gram_regressions():
    for b,p,n,r in ((1,3,1,1),(1,3,3,1),(4,3,3,2),(6,5,2,2),
                    (8,3,2,4),(10,7,2,2),(15,7,1,3),(14,3,2,7)):
        A = tuple(((x % r + p+1) % p**n,x) for x in range(b))
        B = tuple(((y % (b//r) + p-1) % p**n,y) for y in range(b))
        X,Y = delete_unused(A,B,p,n,b,True)
        assert X == Y == tuple(range(b))
    # A nonconstant graph with odd size and nontrivial period subgroup.
    for p,n,u,w in ((3,2,5,7),(5,2,3,7),(7,1,3,5),(3,3,1,5)):
        s = u*w
        A = tuple((((x % u)**2+1) % p**n,crt((x,(x%u) % 2),(s,2))) for x in range(s))
        B = tuple(((y % w+1) % p**n,crt((y,(y%w) % 2),(s,2),True)) for y in range(s))
        dense_case(A,B,p,n,2*s)
        dense_case(B,A,p,n,2*s)


def dilate(X, Y, factor, N):
    for r in primes(factor):
        for _ in range(vp(factor,r)):
            assert len(X) % r and pow(len(X),r-1,r) == 1
            X = tuple(r*x % N for x in X)
            direct(X,Y,N)
            stats["prime dilations"] += 1
    return X


@lru_cache(maxsize=12000)
def core_spectrum(F,H,L):
    """Check the generator obstruction and every fiber in the descent of Section 6."""
    direct(F,H,L)
    if L == 1:
        return (0,)
    ps = primes(L)
    assert 1 <= len(ps) <= 2
    assert L not in profile(F,L) or L not in profile(H,L)
    mods, ds, levels = [], [], []
    for r in ps:
        l = vp(L,r)
        I = {j for j in range(1,l+1) if zero_at(F,r**j)}
        J = {j for j in range(1,l+1) if zero_at(H,r**j)}
        assert I.isdisjoint(J) and I | J == set(range(1,l+1))
        assert len(I) == vp(len(F),r) and len(J) == vp(len(H),r)
        mods.append(r**l)
        ds.append(digits(r, sorted(l-j for j in I)))
        levels.append([1]+[r**j for j in I])
    for tup in product(*levels):
        if prod(tup) > 1:
            assert zero_at(F,prod(tup))
            stats["pure or mixed tile zeros"] += 1
    spec = tuple(crt(xs,tuple(mods),True) for xs in product(*ds))
    pair(F,spec,L)
    if len(ps) == 2:
        stats["two-prime core tilings"] += 1
    choices = [(idx,r) for idx,U in enumerate((F,H)) for r in ps if len({a%r for a in U}) == 1]
    assert choices
    # Visit both orientations where possible, and all fibers of the opposite set.
    for idx,r in choices[:2]:
        U,V = (F,H) if idx == 0 else (H,F)
        U1 = tuple(sorted(x//r for x in U))
        sizes = set()
        for h in range(r):
            W = tuple(sorted(x//r for x in V if x % r == h))
            assert W
            sizes.add(len(W))
            T,Z = (U1,W) if idx == 0 else (W,U1)
            core_spectrum(T,Z,L//r)
            stats["generator descent fibers"] += 1
        assert len(sizes) == 1
    return spec


def mixed_zero_check(X,N):
    choices = []
    for r in primes(N):
        levels = [r**j for j in range(1,vp(N,r)+1) if zero_at(X,r**j)]
        assert len(levels) == vp(len(X),r)
        choices.append((1,*levels))
    for combo in product(*choices):
        d = prod(combo)
        if d > 1:
            assert zero_at(X,d)
            stats["whole tile mixed and pure zeros"] += 1


def explicit_core_complement(A,B,N,core,s,t):
    # Formula (14) and its one-prime variant, using the original spectrum.
    factors = []
    mods = []
    for r in core:
        l = vp(N,r)
        J = {j for j in range(1,l+1) if zero_at(B,r**j)}
        I = {i for i in range(1,l+1) if zero_at(A,r**i)}
        assert I == {l+1-j for j in J}
        assert len(J) == vp(len(A),r)
        mods.append(r**l)
        factors.append(digits(r, [l-j for j in range(1,l+1) if j not in J]))
    E = tuple(crt(xs+(0,z),tuple(mods)+(s,t)) for xs in product(*factors) for z in range(t))
    direct(A,E,N)
    mixed_zero_check(A,N)
    stats["explicit two-prime complements"] += 1
    return E


def reverse_check(A,D,L,s,t):
    N = L*s*t
    assert gcd(L,s*t) == gcd(s,t) == 1
    direct(A,D,N)
    mixed_zero_check(A,N)
    C = dilate(A,D,t,N)
    E = dilate(D,C,s,N)
    assert all(x % t == 0 for x in C) and all(y % s == 0 for y in E)
    assert len({x % (L*s) for x in A}) == len(A)
    F = [tuple(sorted(c % L for c in C if c % s == x)) for x in range(s)]
    H = [tuple(sorted(e % L for e in E if e % t == y)) for y in range(t)]
    assert {len(f) for f in F} == {len(A)//s} and 0 < len(F[0])
    assert {len(h) for h in H} == {len(D)//t} and 0 < len(H[0])
    Lambda = core_spectrum(F[0],H[0],L)
    for f in F:
        for h in H:
            assert core_spectrum(f,h,L) == Lambda
            direct(f,h,L)
    spec = tuple(crt((b,x,0),(L,s,t),True) for b in Lambda for x in range(s))
    pair(A,spec,N)
    stats["tile-to-spectrum constructions"] += 1
    return spec


def family_check(A, B, p, n, m, deep=False):
    """Conclusions of A and B including unused powers, arbitrary sizes and (1)."""
    P, k = p**n,len(A)
    pair(A,B,P*m)
    s,v = gcd(k,m),vp(k,p)
    t = m//s
    eps = 2**vp(t,2)
    assert gcd(s,t) == gcd(p,m) == 1 and eps < p
    J = pure(split(B,P,m,True),p,n)
    X,Y,N = A,B,P*m
    for r in primes(t):
        if r == 2:
            continue
        a = vp(t,r)
        u = r**a
        X,Y = delete_unused(split(X,u,N//u),split(Y,u,N//u,True),r,a,N//u)
        N //= u
    assert N == P*s*eps
    R,T = split(X,P,s*eps), split(Y,P,s*eps,True)
    pair2(R,T,P,s*eps)
    assert pure(T,p,n) == J
    assert k % (s*p**v) == 0 and k <= eps*s*p**len(J)
    assert k == s*p**v and v == len(J) <= n and P*m % k == 0
    assert len({x % (P*s) for x in A}) == k
    pair(tuple(a % (P*s) for a in A),tuple(b % (P*s) for b in B),P*s)
    stats["full unused-factor spectral projections"] += 1
    for x in range(s):
        F = tuple(a % P for a in A if a % s == x)
        assert len(F) == p**v and profile(F,P) == {p**j for j in J}
    if p > 2 and deep:
        dense_case(R,T,p,n,s*eps,True)
    if eps == 2:
        stage1_parity(R,T,p,n,s)
        odd_projection(R,T,p,n,s,False)
    C = digits(p,[n-j for j in range(1,n+1) if j not in J])
    D = tuple(crt((c,0,h),(P,s,t)) for c in C for h in range(t))
    direct(A,D,P*m)
    stats["common digit complements"] += 1
    coverage.add(("family",p))
    return D


def difference_bits(T,N):
    mask = 0
    for x,y in combinations(T,2):
        mask |= (1 << ((x-y) % N)) | (1 << ((y-x) % N))
    return mask


def exhaustive():
    """Both existence questions independently, normalizing each set by translation."""
    sampled = set()
    for N in range(1,19):
        for k in range(1,N+1):
            groups = defaultdict(list)
            for tail in combinations(range(1,N),k-1):
                X = (0,)+tail
                groups[profile(X,N)].append(X)
                stats["normalized subsets"] += 1
            if N//2 < k < N:
                # A subset above half meets every translate. A spectrum of this
                # size would force all nontrivial Fourier coefficients to vanish.
                assert list(groups) == [frozenset(divs(N)[1:])] and N % k
                continue
            candidates = {}
            if N % k == 0:
                for t in combinations(range(1,N),N//k-1):
                    D = (0,)+t
                    candidates.setdefault(difference_bits(D,N),D)
            for family in groups.values():
                for A in family:
                    z = {d for d in divs(N)[1:] if zero_at(A,d)}
                    matches = [f for pr,f in groups.items() if pr <= z]
                    mask = difference_bits(A,N)
                    D = next((d for w,d in candidates.items() if w & mask == 0),None)
                    assert bool(matches) == (D is not None), (N,A)
                    if D is None:
                        continue
                    direct(A,D,N)
                    stats["normalized tiles"] += 1
                    if N > 1:
                        p = max(primes(N),key=lambda q: vp(N,q))
                        n = vp(N,p)
                        m = N//p**n
                        s = gcd(k,m)
                        reverse_check(A,D,p**n,s,m//s)
                    for fam in matches:
                        for B in fam:
                            pair(A,B,N)
                            stats["normalized spectral pairs"] += 1
                            if gcd(N,*A) > 1 or gcd(N,*B) > 1:
                                stats["non-generating normalized pairs"] += 1
                            if N == 1:
                                continue
                            family_check(A,B,p,n,m)
                            for q in primes(N):
                                if q == 2:
                                    continue
                                a = vp(N,q)
                                b = N//q**a
                                if b >= q*(k//q**vp(k,q)):
                                    continue
                                R,T = split(A,q**a,b),split(B,q**a,b,True)
                                I,J = pure(R,q,a),pure(T,q,a)
                                assert I == {a+1-j for j in J} and len(J) == vp(k,q)
                                key = N,k,q,I,J,gcd(N,*A),gcd(N,*B)
                                if key not in sampled:
                                    sampled.add(key)
                                    dense_case(R,T,q,a,b,True,False)
    assert (stats["normalized subsets"],stats["normalized tiles"],
            stats["normalized spectral pairs"],stats["non-generating normalized pairs"]) == (
                262143,1159,2465,2334)


def tree(p, n, free, seed=0, tilt=True):
    free = sorted(free)
    points = []
    for pattern in product(range(p),repeat=len(free)):
        a = dict(zip(free,pattern,strict=True))
        z = 0
        j = 0
        for i in range(n):
            if i in a:
                d = a[i]
            else:
                d = ((seed//p**j + 2*z + z//p + 1 + i*i) % p) if tilt else 0
                j += 1
            z += d*p**i
        points.append(z)
    return tuple(points)


def parity_example(p,n,s,free,split_s=1,deep=False):
    """Use product pairing. Both p-trees can tilt when s has two factors."""
    assert s % split_s == 0 and gcd(split_s,s//split_s) == 1
    u,w = s//split_s,split_s
    P, b = p**n,2*s
    rev = sorted(n-1-j for j in free)
    A,B = [],[]
    for x1,x2 in product(range(u),range(w)):
        for z in tree(p,n,free,x1):
            if u > 1:
                e = (x1+1) % 2
            elif len(free) > 1:
                e = z//(p**min(free)) % p % 2
            else:
                e = 0
            A.append((z,crt((x1,x2,e),(u,w,2))))
    for y1,y2 in product(range(u),range(w)):
        for z in tree(p,n,rev,y2):
            f = y2 % 2 if w > 1 else (z//(p**min(rev)) % p % 2 if rev else 0)
            B.append((z,crt((y1,y2,f),(u,w,2),True)))
    A,B = tuple(A),tuple(B)
    if (u > 1 and (w > 1 or free)) or (s == 1 and len(free)>1):
        assert {x % 2 for _,x in A} == {x % 2 for _,x in B} == {0,1}
    pair2(A,B,P,b)
    for X,Y in ((A,B),(B,A)):
        stage1_parity(X,Y,p,n,s)
        dense_case(X,Y,p,n,b,deep)
    R,T = pack(A,P,b),pack(B,P,b,True)
    D = family_check(R,T,p,n,b)
    reverse_check(R,D,P,s,2)
    stats["constructed parity examples"] += 1
    if any(vp(s,r)>1 for r in primes(s)):
        stats["repeated odd cofactor examples"] += 1


def small_higher_exponents():
    """Unrestricted normalized triples, using only the two independent oracles."""
    for n in (3,4):
        P,N = 3**n,2*3**n
        families = defaultdict(list)
        for t in combinations(range(1,N),2):
            X = (0,)+t
            families[profile(X,N)].append(X)
            stats["normalized triples at higher exponents"] += 1
        visited = set()
        for family in families.values():
            for A in family:
                Z = frozenset(d for d in divs(N)[1:] if zero_at(A,d))
                for pr, group in families.items():
                    if not pr <= Z:
                        continue
                    L = tuple(x % P for x in A)
                    for B in group:
                        pair(A,B,N)
                        pair(L,tuple(y % P for y in B),P)
                        I,J = pure(split(A,P,2),3,n),pure(split(B,P,2,True),3,n)
                        assert len(I) == len(J) == 1 and I == {n+1-j for j in J}
                        assert profile(L,P) == {3**j for j in J}
                        key = profile(A,N), pr, I,J
                        if key not in visited:
                            visited.add(key)
                            dense_case(split(A,P,2),split(B,P,2,True),3,n,2,True)
                        stats[f"normalized spectral triples at N={N}"] += 1
        assert visited


def lift_pairs(s, e, f):
    # The odd-coordinate restrictions of the two benchmark sets evaluate as
    # F_3 tensor F_s, regardless of the shift by 3*h(y) in the column labels.
    k = 3*s
    A = tuple(crt((9*(a%3),a%s,(e>>a)&1),(27,s,2)) for a in range(k))
    B = tuple(crt((w%3+3*min(2,w%s),w%s,(f>>w)&1),(27,s,2),True) for w in range(k))
    return A,B


def all_benchmark_lifts(s):
    k = 3*s
    for a in range(k):
        for w in range(k):
            t = w%3+3*min(2,w%s)
            assert (9*(a%3)*t-9*a*w) % 27 == 0
            assert (a*w - (a%s)*(w%s)) % s == 0
            assert gcd(s+3,k) == 1  # Pairing on the two ordinary labels is a unit twist.
    # By inclusion-exclusion count e whose stabilizer has exactly h elements.
    # For such an e, the admissible f are constant on the cosets of its
    # annihilator. There are 2**h choices. Also test a real lift for every h.
    exact = {h:sum(mobius(d)*(1 << (k//(h*d))) for d in divs(k//h)) for h in divs(k)}
    total = sum(v*(1<<h) for h,v in exact.items())
    both = total - 4*(1<<k) + 4
    assert 0 < both < total < 1<<(2*k)
    for h in divs(k):
        assert sum(v for r,v in exact.items() if r%h == 0) == 1 << (k//h)
        e = sum(1<<z for z in range(0,k,k//h))
        f = sum(1<<z for z in range(0,k,h))
        A,B = lift_pairs(s,e,f)
        pair(A,B,54*s)
        if h < k:
            A2,B2 = lift_pairs(s,e,f ^ 1)
            assert not pair_ok(A2,B2,54*s)
    if s == 5:
        # Independent exhaustive enumeration of all column bit functions.
        # Every nonzero signed inner product forces the two row bits equal.
        # The number of components counts the row choices without listing them.
        comps = {}
        def forced_groups(forbid):
            if forbid in comps:
                return comps[forbid]
            groups = [{x} for x in range(k)]
            for a,x in combinations(range(k),2):
                if order(a-x,k) in forbid and groups[a] is not groups[x]:
                    union = groups[a] | groups[x]
                    for j in union:
                        groups[j] = union
            masks = sorted({sum(1<<j for j in S) for S in groups})
            comps[forbid] = masks
            return masks
        found = mixed = 0
        for f in range(1<<k):
            weights = {x: 1-2*((f>>x)&1) for x in range(k)}
            forbid = frozenset(d for d in divs(k)[1:] if energy(weights,d))
            masks = forced_groups(forbid)
            found += 1<<len(masks)
            if f not in (0,(1<<k)-1):
                mixed += (1<<len(masks))-2
            # Verify actual lifts and a prohibited change for each periodic sample.
            if f % 401 == 0:
                A,B = lift_pairs(s,masks[0],f)
                pair(A,B,54*s)
                if len(masks) < k:
                    A,B = lift_pairs(s,1,f)
                    assert not pair_ok(A,B,54*s)
        assert found == total and mixed == both
        stats["benchmark parity assignments accounted for at N=270"] = 1<<(2*k)
        stats["admissible parity lifts at N=270"] = found
        stats["admissible mixed lifts at N=270"] = mixed
    print(f"N={54*s}: {total} admissible lifts of the fixed projections, {both} with both bits varying.",flush=True)


def nonunique_complements(s):
    N,mods = 54*s,(27,s,2)
    B = tuple(crt((w,y,0),mods,True) for w in range(3) for y in range(s))
    A = tuple(crt((9*u,x,0),mods) for u in range(3) for x in range(s))
    A2 = tuple(crt((9*u+int(x==0),x,0),mods) for u in range(3) for x in range(s))
    D = tuple(crt((c,-c,e),mods) for c in range(9) for e in range(2))
    E = tuple(crt((c,0,e),mods) for c in range(9) for e in range(2))
    assert family_check(A,B,3,3,2*s) == family_check(A2,B,3,3,2*s)
    for X in (A,A2):
        direct(X,E,N)
    direct(A,D,N)
    assert len({(a+d) % N for a in A2 for d in D}) < N
    assert (crt((1,0,0),mods)+crt((0,0,0),mods)) % N == (
        crt((0,1,0),mods)+crt((1,-1,0),mods)) % N
    stats["alternate complement counterchecks"] += 1


def benchmarks():
    for s in (5,35):
        nonunique_complements(s)
        A = tuple((9*u,crt((x,x%2),(s,2))) for u in range(3) for x in range(s))
        B = tuple((w+3*min(2,y),crt((y,w%2),(s,2),True)) for w in range(3) for y in range(s))
        assert len(A) == len(B) == 3*s and 54*s in (270,1890)
        assert stage1_parity(A,B,3,3,s) == ({1},{1,2},9)
        assert {x%2 for _,x in A} == {y%2 for _,y in B} == {0,1}
        for X,Y in ((A,B),(B,A)):
            dense_case(X,Y,3,3,2*s,True)
            R,T = pack(X,27,2*s),pack(Y,27,2*s,True)
            D = family_check(R,T,3,3,2*s)
            reverse_check(R,D,27,s,2)
        # One changed point spoils this specific pair.
        damaged = ((1,A[0][1]),)+A[1:]
        assert not pair_ok(pack(damaged,27,2*s),pack(B,27,2*s,True),54*s)
        print(f"N={54*s}, k={3*s}: both bits vary, W=9, J={{1}}, K={{1,2}}, both directions passed.",flush=True)
        coverage.add(("benchmark",54*s,3*s))
    # Exercise every matched position in the stated gap, plus its reflection.
    for s in (5,35):
        for j in range(3):
            parity_example(3,3,s,[j],5 if s==35 else 1,True)


def higher_two_powers():
    # Theorem B with two nonconstant lifts into C_4 or C_8 and with n=0.
    for p,n,eps,u,w in ((3,0,2,5,7),(5,0,4,3,7),(5,3,4,3,7),
                        (7,2,4,3,5),(11,2,8,3,5),(11,1,8,1,1)):
        s,P = u*w,p**n
        for free in ((),(0,)) if n else ((),):
            A = tuple((z,crt((x,y,(x*x+1) % eps),(u,w,eps)))
                      for x,y in product(range(u),range(w))
                      for z in tree(p,n,free,x))
            B = tuple((z,crt((x,y,(y*y+1) % eps),(u,w,eps),True))
                      for x,y in product(range(u),range(w))
                      for z in tree(p,n,[n-1-i for i in free],y))
            for X,Y in ((A,B),(B,A)):
                dense_case(X,Y,p,n,s*eps)
                U,V = pack(X,P,s*eps),pack(Y,P,s*eps,True)
                D = family_check(U,V,p,n,s*eps)
                reverse_check(U,D,P,s,eps)
            if u > 1:
                assert len({x % eps for _,x in A}) >= 2 and len({y % eps for _,y in B}) >= 2
            stats["higher power and trivial p-factor examples"] += 1


def more_parity_cases():
    # All choices of free levels, with manageable sizes even for larger primes.
    for p,n,s,cap in ((3,1,1,3),(3,2,1,9),(3,3,1,27),(3,4,1,81),
                      (3,4,5,150),(5,3,3,75),(5,3,7,175),(7,3,3,147),
                      (3,3,25,225),(5,2,9,45),(7,2,9,63),(5,2,21,105)):
        for v in range(n+1):
            if s*p**v > cap:
                continue
            for free in combinations(range(n),v):
                parity_example(p,n,s,free,1,v > 0 and s*p**v <= 26)
    for p,n,s,F,w in ((3,4,35,[1,3],7),(3,4,35,[0,2],5),(3,4,35,[1],7),
                      (3,4,25,[0,3],1),(3,4,25,[1,2],1),(5,4,3,[0,3],1),
                      (7,4,3,[1,2],1),(7,3,11,[1],1),(3,5,5,[0,2,4],1),
                      (3,6,5,[1,4],1),(5,3,9,[1],1)):
        parity_example(p,n,s,F,w,True)


def ordinary_family(p,n,s,t,F,deep=False):
    """One free prime, several whole prime powers on either side of the tiling."""
    P, N = p**n,p**n*s*t
    assert gcd(s,t) == gcd(p,s*t) == 1
    mods = P,s,t
    A = tuple(crt((a,x,(a+a//p+x*x+2) % t),mods)
              for x in range(s) for a in tree(p,n,F,x))
    B = tuple(crt((z,y,0),mods,True) for y in range(s)
              for z in tree(p,n,[n-1-i for i in F],3))
    D = family_check(A,B,p,n,s*t,deep)
    family_check(B,A,p,n,s*t)
    reverse_check(A,D,P,s,t)
    if len(D) < 225:
        reverse_check(D,A,P,t,s)
    assert len(D)*len(B) == N
    stats["whole prime power examples"] += 1


def larger_families():
    for p,n,s,t in ((2,2,15,7),(2,3,5,21),(2,4,3,5),(2,4,1,9),
                    (2,4,9,5),(3,2,35,2),(3,2,5,14),(3,3,7,10),
                    (3,3,5,98),(3,4,5,1),(3,3,25,2),(5,2,21,2),
                    (5,3,3,4),(5,3,9,4),(5,3,3,28),(7,2,15,2),
                    (7,3,3,4),(7,3,9,4),(11,2,3,8)):
        for v in range(n+1):
            if s*p**v > 260 or t*p**(n-v) > 6000:
                continue
            for F in combinations(range(n),v):
                ordinary_family(p,n,s,t,F,deep=p>2 and v in (1,2) and len(F) and F[0]==0)


def two_prime_example(p,n,q,a,s,t,F,G,reverse_tilt=False):
    """Theorem C, partial use of q, non-product p-trees over q and s."""
    P,Q = p**n,q**a
    N, m = P*Q*s*t,s*t
    assert gcd(p*q,m) == gcd(s,t) == 1
    assert p > (2**a if q==2 else gcd(2,m)*q**(a-1))
    mods = P,Q,s,t
    if reverse_tilt:
        A = tuple(crt((u,w,x,(w+u+x+1) % t),mods)
                  for x in range(s) for u in tree(p,n,F,0,False)
                  for w in tree(q,a,G,x+u//p**min(F) % p))
    else:
        A = tuple(crt((u,w,x,(w+u+x+1) % t),mods)
                  for x in range(s) for w in tree(q,a,G,x) for u in tree(p,n,F,w+2*x))
    B = tuple(crt((z,w,y,0),mods,True) for y in range(s)
              for w in tree(q,a,[a-1-h for h in G],2)
              for z in tree(p,n,[n-1-j for j in F],3))
    D = tuple(crt((c,d,0,h),mods)
              for c in digits(p,[i for i in range(n) if i not in F])
              for d in digits(q,[i for i in range(a) if i not in G])
              for h in range(t))
    pair(A,B,N)
    direct(A,D,N)
    reverse_check(A,D,P*Q,s,t)
    if len(D) <= 350:
        reverse_check(D,A,P*Q,t,s)
    # Delete absent odd factors, then run the dense reduction on p. For the
    # final q-pair, compute the complement afresh from its actual spectrum.
    for side,(X,Y) in enumerate(((A,B),(B,A))):
        comp = explicit_core_complement(X,Y,N,(p,q),s,t)
        if side == 0:
            assert set(comp) == set(D)
        l = N
        for r in primes(t):
            if r != 2:
                X,Y = delete_unused(split(X,r,l//r), split(Y,r,l//r,True),r,1,l//r)
                l //= r
        eps = gcd(2,t)
        b = Q*s*eps
        assert l == P*b
        R,T = split(X,P,b),split(Y,P,b,True)
        if q % 2 and len(A) % q:
            X1,Y1 = delete_unused(split(X,Q,l//Q),split(Y,Q,l//Q,True),q,a,l//Q)
            family_check(X1,Y1,p,n,s*eps)
        else:
            dense_case(R,T,p,n,b,len(A)<35,False)
            U,V = terminal(R,T,p,n,b,"down")
            D0 = family_check(U,V,q,a,s*eps)
            assert all(zero_at(Y,q**h) == zero_at(V,q**h) for h in range(1,a+1))
            check_transfer(R,T,p,n,b,D0)
            if reverse_tilt and side == 0:
                U2,V2 = terminal(R,T,p,n,b,"down",True)
                assert V == V2 and {x%Q for x in U} != {x%Q for x in U2}
                assert D0 == family_check(U2,V2,q,a,s*eps)
                stats["different q-fibers with same terminal spectrum"] += 1
        stats["second repeated prime reductions"] += 1
    coverage.add(("two",p,q))


def second_family():
    for args in ((5,2,3,2,1,1,[0],[1]),(5,2,3,2,1,1,[1],[0]),
                 (5,3,3,2,1,7,[0,2],[0]),(5,2,3,2,7,1,[1],[1]),
                 (5,2,3,2,7,1,[0],[]),(7,2,3,2,1,2,[0],[0]),
                 (7,3,3,2,1,2,[0,2],[1]),(7,2,3,2,5,2,[1],[0]),
                 (7,2,3,2,1,10,[1],[1]),(5,3,2,2,3,1,[0,2],[]),
                 (5,3,2,2,1,3,[0,1],[1]),(5,3,2,2,3,1,[0],[0]),
                 (7,2,5,2,1,1,[0],[1]),(11,2,3,3,1,1,[1],[1]),
                 (11,2,2,3,1,1,[1],[]),(11,2,2,3,3,1,[0],[0,2])):
        two_prime_example(*args)
    for args in ((5,2,3,2,1,1,[0],[1]),(7,3,3,2,1,2,[0,2],[1]),
                 (11,2,3,3,1,1,[1],[1]),(5,3,2,2,1,3,[1],[1])):
        two_prime_example(*args,reverse_tilt=True)


def main():
    local_controls()
    gram_regressions()
    print("Local exact arithmetic, signed, period, digit, triple and Gram checks passed.",flush=True)
    benchmarks()
    all_benchmark_lifts(5)
    all_benchmark_lifts(35)
    small_higher_exponents()
    exhaustive()
    print("Independent exhaustive spectra and tilings through order 18 passed.",flush=True)
    more_parity_cases()
    higher_two_powers()
    print("Higher exponents, arbitrary odd cofactors and parity projections passed.",flush=True)
    larger_families()
    second_family()
    print("Whole prime powers and the second repeated prime tests passed.",flush=True)
    for n in range(1,5):
        for j in range(1,n+1):
            assert ("single",n,j) in coverage and ("erase",n,j) in coverage
    for p in (2,3,5,7):
        assert ("family",p) in coverage
    for p in (3,5,7):
        assert ("p",p) in coverage
    for n in (3,4):
        for v in (1,2):
            assert ("nv",n,v) in coverage
    for pair_ in ((5,3),(7,3),(5,2),(11,3),(11,2)):
        assert ("two",*pair_) in coverage
    assert {("benchmark",270,15),("benchmark",1890,105)} <= coverage
    for label in ("nonzero common free off-blocks","genuinely extra binary zero levels",
                  "empty pencil children","signed-only vanishing incidences",
                  "equal-digit saturated triples","surviving forbidden levels",
                  "different-parent erasure pairs","equal first coordinates through erasure",
                  "changed integer differences","prefix-dependent selectors",
                  "non-generating normalized pairs","repeated odd cofactor examples",
                  "base unsigned separate child sums","intersection with nontrivial order",
                  "base higher 2-power projections","full unused-factor spectral projections",
                  "different q-fibers with same terminal spectrum",
                  "projected pairs with both bits varying","second repeated prime reductions"):
        assert stats[label] > 0, label
    assert stats["finite-field rectangle ranks"] == stats["complementary rectangles"]
    for key in sorted(stats):
        print(f"{key}: {stats[key]}")
    print("PASS. All tests were exact. Finite tests are not a proof of the general statements.")


if __name__ == "__main__":
    main()

