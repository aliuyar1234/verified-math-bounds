#!/usr/bin/env python3
"""Track 192. Deterministic finite certificates and adversarial tests. No imports from the workspace."""
from collections import defaultdict
from fractions import Fraction as R
from functools import cache
from itertools import permutations, combinations, product
from math import gcd, prod, isqrt

if not __debug__:
    raise RuntimeError("Run without -O: assertions are part of the certificate")


def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b


def mask(xs):
    a = 0
    for x in xs:
        a |= 1 << x
    return a


def primes(n):
    q = 2
    while q*q <= n:
        if n % q == 0:
            yield q
            while n % q == 0:
                n //= q
        q += 1
    if n > 1:
        yield n


def prime_power(n, q):
    if n < q:
        return False
    while n % q == 0:
        n //= q
    return n == 1


def table(elems, op, one):
    elems = [one] + [e for e in elems if e != one]
    ids = {x:i for i,x in enumerate(elems)}
    assert len(elems) == len(ids)
    return [[ids[op(a,b)] for b in elems] for a in elems]


def perm(n, alt=True):
    elems = [x for x in permutations(range(n)) if not alt or
             sum(i > j for i,j in combinations(x,2)) % 2 == 0]
    return table(elems, lambda a,b: tuple(a[i] for i in b), tuple(range(n)))


def sl(p, projective=False):
    def norm(x):
        return min(x,tuple(-v % p for v in x)) if projective else x
    def op(x,y):
        a,b,c,d=x
        e,f,g,h=y
        return norm(tuple(v % p for v in (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)))
    elems = sorted({norm((a,b,c,d)) for a,b,c,d in product(range(p),repeat=4)
                    if (a*d-b*c) % p == 1})
    return table(elems,op,norm((1,0,0,1)))


def cyclic(n):
    return [[(i+j)%n for j in range(n)] for i in range(n)]


def direct(a,b):
    return [[x*len(b)+y for x in u for y in v] for u in a for v in b]


def affine(p):
    # F_2^4 (deleted permutation module for A5) or F_2^3 with a 7-cycle.
    if p == 5:
        v = [i for i in range(32) if i.bit_count()%2 == 0]
        actions = [tuple(sum(((i>>j)&1)<<pi[j] for j in range(5)) for i in range(32))
                   for pi in permutations(range(5)) if sum(x>y for x,y in combinations(pi,2))%2 == 0]
    else:
        assert p == 7
        v = list(range(8))
        actions = [tuple(v)]
        for _ in range(6):
            actions.append(tuple((i<<1) ^ (11 if i&4 else 0) for i in actions[-1]))
    idx = {x:i for i,x in enumerate(actions)}
    comp = [[idx[tuple(a[i] for i in b)] for b in actions] for a in actions]
    return table(product(v,range(len(actions))),
                 lambda a,b:(a[0]^actions[a[1]][b[0]],comp[a[1]][b[1]]),(0,0))


class Group:
    def __init__(self, m):
        self.m = m
        self.n = n = len(m)
        self.full = (1<<n)-1
        assert m[0] == list(range(n)) and all(r[0]==i for i,r in enumerate(m))
        self.inv = [r.index(0) for r in m]
        assert all(m[j][i]==0 for i,j in enumerate(self.inv))
        # For each of a generating set s, check L_s L_x = L_(sx) on every point.
        # Induction on word length now gives associativity for arbitrary s.
        gs = []
        h = 1
        while h != self.full:
            s = next(bits(self.full ^ h))
            gs.append(s)
            h = self.generate(gs)
            row = m[s]
            assert all(m[row[x]] == [row[y] for y in m[x]] for x in range(n))
        self.gs = gs
        self.conj = [[m[r[y]][self.inv[x]] for y in range(n)] for x,r in enumerate(m)]
        self.order = []
        for x in range(n):
            a = x
            for d in range(1,n+1):
                if a == 0:
                    break
                a = m[a][x]
            assert a==0 and n%d==0
            self.order.append(d)

    def generate(self, gs, start=1):
        m = self.m
        queue = list(bits(start))
        h = start
        for x in queue:
            row = m[x]
            for s in gs:
                y = row[s]
                b = 1<<y
                if not h & b:
                    h |= b
                    queue.append(y)
        return h

    def translate(self,x,h):
        return mask(map(self.m[x].__getitem__,bits(h)))

    def cosets(self,h):
        todo = self.full
        while todo:
            c = self.translate(next(bits(todo)),h)
            assert c & todo == c
            todo ^= c
            yield c

    def lattice(self):
        # Up to conjugacy, extend each H by one x. Multiplication by H and
        # inversion preserve <H,x>, and conjugation by N(H) preserves its class.
        self.reps = [(1,())]
        self.subs = {1}
        self.normal = [1]
        for h,gs in self.reps:
            rest = self.full ^ h
            norm = h
            ngs = list(gs)
            for s in bits(rest):
                if not (norm>>s)&1 and all((h>>self.conj[s][a])&1 for a in gs):
                    ngs.append(s)
                    norm = self.generate(ngs,norm)
            while rest:
                x = next(bits(rest))
                orbit = [x]
                rest ^= 1<<x
                for a in orbit:
                    nxt = [self.inv[a]]
                    nxt.extend(self.m[s][a] for s in gs)
                    nxt.extend(self.conj[s][a] for s in ngs)
                    for b in nxt:
                        if (rest>>b)&1:
                            rest ^= 1<<b
                            orbit.append(b)
                k = self.generate(gs+(x,),h)
                if k in self.subs:
                    continue
                self.reps.append((k,gs+(x,)))
                orbit = [k]
                self.subs.add(k)
                for u in orbit:
                    for s in self.gs:
                        z = mask(map(self.conj[s].__getitem__,bits(u)))
                        if z not in self.subs:
                            self.subs.add(z)
                            orbit.append(z)
                if len(orbit)==1:
                    self.normal.append(k)
        assert self.full in self.normal
        for h in self.subs:
            assert h&1 and self.n%h.bit_count()==0
            v = list(bits(h))
            assert all((h>>self.m[a][b])&1 for a in v for b in v)
        assert set(self.normal)=={h for h in self.subs if all(
            mask(map(self.conj[s].__getitem__,bits(h)))==h for s in self.gs)}
        self.rows = defaultdict(list)
        self.first = defaultdict(list)
        for h in sorted(self.subs):
            if h!=self.full:
                self.rows[self.n//h.bit_count()].extend(self.cosets(h))
        for h,_ in self.reps:
            if h!=self.full:
                self.first[self.n//h.bit_count()].append(h)
        self.spec = tuple(sorted(self.rows))

    def derived(self):
        h = self.full
        while True:
            k = 1
            gs = []
            for x in bits(h):
                for y in bits(h):
                    c = self.m[self.conj[x][y]][self.inv[y]]
                    if not k & (1<<c):
                        gs.append(c)
                        k = self.generate(gs,k)
            if k==h:
                return h
            h = k

    def dicp(self):
        # Exact arithmetic filter. Then actual left cosets as bit sets.
        n = self.n
        @cache
        def count(indices, left):
            if not left:
                return 1
            if left<0 or sum(n//d for d in indices)<left:
                return 0
            d,*tail = indices
            return count(tuple(tail),left)+count(tuple(t for t in tail if gcd(t,d)>1),left-n//d)

        nodes = 0
        def search(free, cand):
            nonlocal nodes
            nodes += 1
            if not free:
                return True
            ds = tuple(cand)
            while ds and count(ds,free.bit_count()):
                d, ds = ds[0],ds[1:]
                rem = free.bit_count()-n//d
                tail = tuple(t for t in ds if gcd(d,t)>1)
                if not count(tail,rem):
                    continue
                for c in cand[d]:
                    assert c&free==c
                    f = free^c
                    new = {}
                    for t in tail:
                        options = [a for a in self.rows[t] if a&f==a]
                        if options:
                            new[t] = options
                    if search(f,new):
                        return True
            return False
        ways = count(self.spec,n)
        assert not search(self.full,{d:self.first[d] for d in self.spec})
        return ways,nodes

    def check_local(self, simple_support, extra_p=None):
        n = self.n
        for h,_ in self.reps:
            for k in self.subs:
                if gcd(n//h.bit_count(),n//k.bit_count())==1:
                    assert (h&k).bit_count()*n==h.bit_count()*k.bit_count()
        for f in self.normal:
            r = n//f.bit_count()
            for h in self.subs:
                local = (h&f).bit_count()
                ell = f.bit_count()//local
                projected = h.bit_count()//local
                assert r%projected==0 and r//projected*ell==n//h.bit_count()
                assert (h&f) in self.subs
            for h,_ in self.reps:
                counts = [(h&c).bit_count() for c in self.cosets(f) if h&c]
                assert counts == [(h&f).bit_count()]*(h.bit_count()//(h&f).bit_count())
        p = extra_p or max(primes(n))
        f = self.generate([x for x,d in enumerate(self.order) if prime_power(d,p)])
        size = f.bit_count()
        assert f in self.normal and (n//size)%p and size>1
        sub = [h for h in self.subs if h&f==h and h!=f]
        loc = {h:size//h.bit_count() for h in sub}
        assert all(t>=p for t in loc.values())
        if p==5:
            assert 8 not in loc.values()
        if p not in simple_support:
            for t in loc.values():
                if t%p:
                    assert any(t%q**ord_mod(q,p)==0 for q in primes(t))
        for h in sub:
            if loc[h]==p+1:
                for k in sub:
                    if loc[k]%p and loc[k]%(p+1):
                        assert h.bit_count()*k.bit_count()==size*(h&k).bit_count()
        return size,tuple(sorted(set(loc.values())))


def ord_mod(q,p):
    x = 1
    for d in range(1,p):
        x = x*q%p
        if x==1:
            return d
    raise AssertionError((q,p))


def antichains(ds):
    # All choices of pairwise incomparable divisors.
    yield ()
    for i,d in enumerate(ds):
        for tail in antichains([t for t in ds[i+1:] if t%d and d%t]):
            yield (d,)+tail


def density(ds):
    # Exact density of the union of multiples, by inclusion-exclusion.
    ds = sorted(set(ds))
    terms = {}
    for d in ds:
        if any(d % e == 0 for e in terms):
            continue
        for e,c in list(terms.items()):
            m = d*e//gcd(d,e)
            terms[m] = terms.get(m,0)-c
        terms[d] = 1
        terms = {e:c for e,c in terms.items() if c}
    return sum((R(c,e) for e,c in terms.items()),R())


def union_bound(g, factor):
    # Only incomparable sizes are relevant. Use the best subset in Bonferroni.
    worst = R(1)
    for indices in antichains((1,)+g.spec):
        if not indices:
            continue
        sizes = [g.n//i for i in indices]
        cyclic_size = sum(any(x%i==0 for i in indices) for x in range(g.n))
        assert density(indices)*g.n==cyclic_size
        lb = max(sum(t)-sum(gcd(x,y) for x,y in combinations(t,2))
                 for k in range(1,len(sizes)+1) for t in combinations(sizes,k))
        worst = max(worst,R(cyclic_size,lb))
    assert worst==factor
    print("Bonferroni loss for order",g.n,"<=",worst)


def edge_cases(a, a2, aff, a7):
    # Genuine failure of the unrestricted union bound. Points are lexicographic
    # zero-based permutation ranks among EVEN permutations only.
    triple = [mask(ids) for ids in ((0,3),(0,19,37),(3,23,29,37,57))]
    assert all(c in a.rows[d] for c,d in zip(triple,(30,20,12)))
    assert (triple[0]|triple[1]|triple[2]).bit_count()==7
    assert 60*density((30,20,12))==8
    # Pull back to A5 x C7. Here the quotient by the 7-generated subgroup is A5.
    lifted = [mask(7*x+y for x in bits(c) for y in range(7)) for c in triple]
    assert all(c in a7.rows[d] for c,d in zip(lifted,(30,20,12)))
    assert (lifted[0]|lifted[1]|lifted[2]).bit_count()==49
    # Projection repeats, restriction repeats, some parts contain N and some don't.
    n = mask([0,1])
    v = list(a.cosets(a.first[5][0]))
    parts = [mask(2*x+t for x in bits(v[0]) for t in range(2))]
    parts += [mask(2*x+t for x in bits(c)) for c in v[1:] for t in range(2)]
    assert parts[0] in a2.rows[5] and all(c in a2.rows[10] for c in parts[1:])
    assert sum(c.bit_count() for c in parts)==120 and sum(parts)==a2.full
    assert all(not x&y for x,y in combinations(parts,2))
    assert [mask(x//2 for x in bits(c)) for c in parts]==[v[0]]+[c for c in v[1:] for _ in range(2)]
    assert (parts[0]&n)==n and (parts[1]|parts[2]).bit_count()==24
    # With F=A5 x 1 the same pair of distinct global indices 5,10
    # gives equal local indices inside a common F-coset.
    f = mask(range(0,120,2))
    assert f in a2.normal and n in a2.normal
    assert (parts[0]&f).bit_count()==(parts[1]&f).bit_count()==12
    # The solvable cyclotomic condition fails at p=5 in the 5-generated group A5.
    assert 6 in a.spec and all(6%q**ord_mod(q,5) for q in (2,3))
    # The compatible pair (8,14) genuinely occurs in the 7-generated affine group.
    assert any(not x&y for x in aff.rows[8] for y in aff.rows[14])
    assert not any(not x&y for x in aff.rows[7] for y in aff.rows[8])
    print("Negative controls and mixed partition checked")


def chain_tests(spec, ps):
    # Check every nested sequence of head upsets in this finite spectrum.
    hs = list(antichains((1,)+spec))
    outer = {a:[b for b in hs if all(any(d%e==0 for e in b) for d in a)] for a in hs}
    def visit(prev, i, mults, ub):
        if i==len(ps):
            return 1
        total = 0
        q = ps[i]
        for cur in outer[prev]:
            new = [q*x for x in cur]+list(mults)
            cap = density(cur)/q + R(q-1,q)*ub
            assert density(new)<=cap
            total += visit(cur,i+1,new,cap)
        return total
    # Build from innermost to outermost, with the head sets increasing.
    total = sum(visit(a,0,a,density(a)) for a in hs)
    assert total=={(5,3,2):7323,(3,2):1636}[ps]
    print("Nested sequences tested",ps,total)


def four_prime_check():
    P, scale = 151, 10000
    rows = [((2,3,5),5442,R(237017,1296000)),
            ((2,3,7),4760,R(2046277,12700800)),
            ((2,3,11),4123,R(16811,75500)),
            ((2,5,7),3736,R(9847,54360))]
    for s,cap,tau in rows:
        a,b,c = s
        u = R(a,a-1)
        v = u*R(b,b-1)
        w = v*R(c,c-1)
        A,B,C = (R(scale,isqrt(i*j*scale**2)-scale) for i,j in combinations(s,2))
        kernel = 1+2*(A+B+C+A*B+A*C+B*C)
        if b==3 and c<=7:
            tail = w-sum(R(1,i) for i in range(1,P) if set(primes(i))<=set(s))
        else:
            assert min(b,c)**10>=P
            pairs = sum(b**i*c**j<P for i,j in product(range(10),repeat=2))
            singles = sum(c**j<P for j in range(10))
            tail = (u*pairs+v*singles+w)/P
        assert tail+w/(P-1)==tau and kernel<R(cap,1000) and R(cap,1000)*tau<1
    # Finite weighted-antichain sanity check, with rational product weights.
    ratios = (R(71,100),R(58,100),R(45,100))
    cube = {2**i*3**j*5**k:(i-1,j-1,k-1) for i,j,k in product(range(3),repeat=3)}
    wt = {n:prod(q**abs(i) for q,i in zip(ratios,x)) for n,x in cube.items()}
    center = sum(wt[n] for n,x in cube.items() if sum(x)==0)
    scores = [sum(wt[d] for d in h) for h in antichains(tuple(cube))]
    assert len(scores)==980 and max(scores)==center
    print("Four-prime bounds and 980 weighted antichains checked")


def product_tests(a,b,aff):
    # For direct products the spectrum is exactly the product of spectra
    # including index 1. This uses no assertion that all subgroups split.
    @cache
    def best(ds):
        if not ds:
            return 0
        d = ds[0]
        return max(best(ds[1:]),R(1,d)+best(tuple(x for x in ds[1:] if gcd(x,d)>1)))
    for g,hs,want in [(a,aff.spec,R(733,840)),(b,aff.spec,R(4343,5040)),
                      (a,(151,),R(1178,2265)),(b,(151,),R(418,755))]:
        ds = tuple(sorted({i*j for i in (1,)+g.spec for j in (1,)+hs}-{1}))
        assert best(ds)==want<1
        print("Product",g.n,"x",hs[-1],"best gcd-compatible mass",want,"indices",ds)


def overlap_check():
    heads = list(antichains((1,2,3,4,6,9,12,18,24,36)))
    for B in heads:
        # Keep the entire mixed envelope even when the exact-6 set is empty.
        mixed = [m*h for h in B for m in (12,18)]
        assert density(mixed) <= R(2,3)*density(B)/6
        for L in heads:
            if not all(any(h%d==0 for d in B) for h in L):
                continue
            for power,other in ((16,3),(8,3),(9,2)):
                extra = [power*h for h in L]
                assert all(any(other*x%d==0 for d in mixed) for x in extra)
                assert density(mixed+extra)-density(mixed)<=R(other-1,other*power)*density(L)
    assert 3*(R(1,16)-R(1,48))==R(1,8)
    assert 3*(R(1,8)-R(1,24))==R(1,4)
    assert 3*(R(1,9)-R(1,18))==R(1,6)
    print("Pure and mixed index overlaps checked")


def coprime_check(a,aff):
    # N=A5 x (C2)^3 with P=C7 acting on its second factor.
    # Test all product K=H x W for H<=A5 and W either zero or the whole
    # vector group, using the actual conjugation action in the affine group.
    f = next(k for k in aff.normal if k.bit_count()==8)
    s = next(x for x,d in enumerate(aff.order) if d==7)
    perm8 = aff.conj[s]
    fixed = mask(x for x in bits(f) if perm8[x]==x)
    assert fixed==1 and mask(perm8[x] for x in bits(f))==f
    for h in a.subs:
        for w in (1,f):
            cells = [c for c in aff.cosets(w) if c&f]
            fixed_cells = [c for c in cells if mask(perm8[x] for x in bits(c))==c]
            assert all(c&fixed for c in fixed_cells)
            m = (a.n//h.bit_count())*len(cells)
            t = (a.n//h.bit_count())*len(fixed_cells)
            assert m%t==0 and m//t==(8 if w==1 else 1)
            for q in primes(m):
                mq,tq = 1,1
                while m%(mq*q)==0:
                    mq*=q
                while t%(tq*q)==0:
                    tq*=q
                assert mq>=tq and (mq-tq)%7==0
    print("Coprime action on a nonabelian normal subgroup checked")


def numeric():
    # Explicit degree-nine obstruction: every 3-cycle is a difference of two
    # 7-cycles, so the 7-generated subgroup of A9 is A9.
    def cycle(*letters):
        pi = list(range(9))
        for i,j in zip(letters,letters[1:]+letters[:1]):
            pi[i] = j
        return tuple(pi)
    def compose(x,y):
        return tuple(x[j] for j in y)
    for i,j,k in permutations(range(9),3):
        prefix = (i,)+tuple(x for x in range(9) if x not in (i,j,k))[:5]
        assert compose(cycle(*prefix,k),cycle(j,*reversed(prefix)))==cycle(i,j,k)
    assert compose(cycle(0,2,1),cycle(0,2,3))==compose(cycle(0,1),cycle(2,3))
    assert set(primes(prod(range(1,10))//2))=={2,3,5,7}
    assert all(9%q**ord_mod(q,7) for q in (2,3,5))
    # Degree 8 support lemma for all 2-element subsets of a 5-cycle.
    for pair in combinations(range(5),2):
        assert any(set(pair).isdisjoint((x+i)%5 for x in pair) for i in range(1,5))
    assert R(3,6)+R(1,2)==1 and R(2,16)<R(1,6)==R(3,2*9)
    assert R(2,6)+R(2,6)+R(1,4)==R(11,12)
    assert R(5,12)+R(1,4)+R(1,4)==R(11,12)
    # The three possible complement cuts and the two ends of the nested chain.
    P = R(15,4)
    for x,t,a in ((0,0,0),(1,0,0),(1,1,0),(1,1,1)):
        b,z,y = 1-a,1-t,1-x
        A = P/6*(R(1,2)+R(x,6)+R(t,15)+R(4*a,15))
        B = P/8*(R(b,5)+R(4*z,15)+R(8*y,15))
        assert A+B <= R(25,32)
    assert (R(25,32)+P*(R(1,3**6)+R(1,5**6)))*R(6,5)<1
    assert [ord_mod(q,7) for q in (2,3,5)] == [3,6,6]
    ps = []
    peak = (R(0),0)
    for p in range(2,1000):
        if any(p%q==0 for q in ps):
            continue
        if p>=11:
            # Truncation makes a provably larger bound.
            S = sum(R(1,q**min(ord_mod(q,p),10)) for q in ps)
            val = prod(R(q,q-1) for q in ps)*(S+R(1,p-1))
            peak = max(peak,(val,p))
            assert val<R(3,5)
        ps.append(p)
    assert len(ps)==168 and peak[1]==13
    assert prod(R(q,q-1) for q in ps if q<100)**2<99
    assert (R(11,10)+R(121,200))**2<R(3,5)**2*10
    assert (R(8,7)**3)*R(3,5)<1 and R(6,5)**2*R(3,5)<1
    print("Prime bounds checked for 11 <= p < 1000, maximum upper bound at p =",peak[1])


# Expected group order, subgroup count, terminal derived order, order of F,
# number of arithmetic candidates, and entire proper index spectrum.
CASES = {
 "A5":(60,59,60,60,0,"5 6 10 12 15 20 30 60"),
 "A6":(360,501,360,360,0,"6 10 15 20 30 36 40 45 60 72 90 120 180 360"),
 "A5xC2":(120,164,60,60,2,"2 5 6 10 12 15 20 24 30 40 60 120"),
 "SL2(5)":(120,76,120,120,0,"5 6 10 12 15 20 24 30 40 60 120"),
 "A5xC3":(180,148,60,60,0,"3 5 6 10 12 15 18 20 30 36 45 60 90 180"),
 "A5xC4":(240,269,60,60,65,"2 4 5 6 10 12 15 20 24 30 40 48 60 80 120 240"),
 "S5xC2":(240,535,60,60,65,"2 4 5 6 10 12 15 20 24 30 40 48 60 80 120 240"),
 "A5xS3":(360,628,60,60,124,"2 3 5 6 10 12 15 18 20 24 30 36 40 45 60 72 90 120 180 360"),
 "SL2(7)":(336,224,336,336,0,"7 8 14 16 21 24 28 42 48 56 84 112 168 336"),
 "PSL2(7)xC2":(336,547,168,168,0,"2 7 8 14 16 21 24 28 42 48 56 84 112 168 336"),
 "A5xC7":(420,118,60,7,0,"5 6 7 10 12 15 20 30 35 42 60 70 84 105 140 210 420"),
 "8:7":(56,25,1,56,0,"7 8 14 28 56"),
 "A5xC12":(720,628,60,60,6125,"2 3 4 5 6 10 12 15 18 20 24 30 36 40 45 48 60 72 80 90 120 144 180 240 360 720"),
 "16:A5":(960,1708,960,960,0,"5 6 10 12 15 16 20 30 40 60 80 96 120 160 192 240 320 480 960"),
 "A6xC2":(720,1523,360,360,146,"2 6 10 12 15 20 30 36 40 45 60 72 80 90 120 144 180 240 360 720")
}


def groups():
    a = perm(5)
    b = perm(6)
    yield "A5",a
    yield "A6",b
    yield "A5xC2",direct(a,cyclic(2))
    yield "SL2(5)",sl(5)
    yield "A5xC3",direct(a,cyclic(3))
    yield "A5xC4",direct(a,cyclic(4))
    yield "S5xC2",direct(perm(5,False),cyclic(2))
    yield "A5xS3",direct(a,perm(3,False))
    yield "SL2(7)",sl(7)
    yield "PSL2(7)xC2",direct(sl(7,True),cyclic(2))
    yield "A5xC7",direct(a,cyclic(7))
    yield "8:7",affine(7)
    yield "A5xC12",direct(a,cyclic(12))
    yield "16:A5",affine(5)
    yield "A6xC2",direct(b,cyclic(2))


def main():
    numeric()
    four_prime_check()
    overlap_check()
    chain_tests(tuple(map(int,CASES["A5"][-1].split())),(5,3,2))
    chain_tests((2,3,4,6,9,12,18,24,36),(3,2))
    saved = {}
    done = set()
    for name,m in groups():
        g = Group(m)
        g.lattice()
        if name in ("A5","A6"):
            assert len(g.normal)==2
            union_bound(g,R(8,7) if name=="A5" else R(6,5))
        elif name!="8:7":
            assert len(g.normal)>2
        support = {2,3,7} if name in ("SL2(7)","PSL2(7)xC2") else {2,3,5}
        f,local = g.check_local(support)
        ways,nodes = g.dicp()
        data = (g.n,len(g.subs),g.derived().bit_count(),f,ways," ".join(map(str,g.spec)))
        assert data==CASES[name], (name,data)
        assert name not in done
        done.add(name)
        print(name,"subgroups",len(g.subs),"candidate lists",ways,"DFS nodes",nodes,"local",local)
        if name in ("A5","A6","A5xC2","8:7","A5xC7"):
            saved[name] = g
    assert done==set(CASES)
    coprime_check(saved["A5"],saved["8:7"])
    product_tests(saved["A5"],saved["A6"],saved["8:7"])
    edge_cases(*(saved[name] for name in ("A5","A5xC2","8:7","A5xC7")))
    print("PASS. All finite certificates verified. No DICP in the tested groups.")


if __name__=="__main__":
    main()
