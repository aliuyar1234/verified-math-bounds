#!/usr/bin/env python3
"""Deterministic adversarial tests. All acceptance tests use integers or fractions."""
import argparse
import itertools
import math
import random
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache, reduce


@lru_cache(maxsize=256)
def primes_up_to(n):
    flags = bytearray(b'\x01')*(n+1)
    flags[:2] = b'\x00\x00'
    for p in range(2,math.isqrt(n)+1):
        if flags[p]:
            flags[p*p::p] = b'\x00'*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if flags[p]]


def root_hi(x, degree):
    scale=2**44
    k=math.isqrt(x.numerator*scale**degree//x.denominator)
    if degree==4: k=math.isqrt(k)
    return F(k+1,scale)


@lru_cache(maxsize=None)
def divisors(v):
    return tuple(i for i in range(1, v+1) if v % i == 0)


@lru_cache(maxsize=None)
def phi(v):
    return sum(math.gcd(i, v) == 1 for i in range(1, v+1))


def normalize(V):
    g = reduce(math.gcd, V)
    return tuple(sorted({v//g for v in V}))


def height(u, v):
    return max(u, v)//math.gcd(u, v)


def positive_sum(t):
    k = t.numerator//t.denominator
    return k*t - k*(k+1)//2


@lru_cache(maxsize=150000)
def pair_q(a, b, d):
    return 2*(positive_sum((b+a)*d)-positive_sum((b-a)*d))/(a*b)


def moment(V, d):
    n = len(V)
    total = F()
    same = F()
    for u,v in itertools.combinations(V, 2):
        g = math.gcd(u,v)
        q = pair_q(u//g,v//g,d)
        assert max(0,4*d*d-4*d*g/v) <= q <= 4*d*d
        a,b = u//g,v//g
        a1,a2 = ((a+b)*d)%1,((b-a)*d)%1
        error = q - (4*d*d-2*d/b)
        assert error == (a1*(1-a1)-a2*(1-a2))/(a*b)
        assert abs(error) <= F(1,4*a*b)
        total += 2*q
        same += 4*d*g/v
    assert total <= 4*d*d*n*(n-1)
    return total, same


def sweep(V, d):
    """Histogram of arc multiplicity using integer endpoint coordinates."""
    L = math.lcm(*V)
    period = d.denominator*L
    event = defaultdict(int)
    for v in V:
        scale = L//v
        for j in range(v):
            c = j*d.denominator
            event[(c-d.numerator)*scale % period] += 1
            event[(c+d.numerator)*scale % period] -= 1
    hist = [0]*(len(V)+1)
    active = len(V)
    prev = 0
    for pos, diff in sorted(event.items()):
        hist[active] += pos-prev
        active += diff
        prev = pos
    hist[active] += period-prev
    assert active == len(V) and sum(hist) == period
    return [F(value, period) for value in hist]


def type_i(V, independent=True):
    n = len(V)
    owners = {}
    shared = []
    for index,v in enumerate(V):
        kept = 0
        for q in divisors(v):
            if q not in owners:
                kept += phi(q)
                owners[q] = v
        pv = F(v-kept,v)
        if independent:
            ds = Counter(height(u,v) for u in V[:index])
            assert all(count <= phi(h) for h,count in ds.items())
            assert pv == F(sum(any(j%h == 0 for h in ds) for j in range(v)), v)
        shared.append(pv)
    r = sum(shared)/n
    assert r == 1-sum(F(phi(q),v) for q,v in owners.items())/n
    return r, shared


def exact_ml(V):
    # A maximum occurs at a peak of one triangle or where opposite slopes meet.
    best = F(0)
    for h in {u+v for i,u in enumerate(V) for v in V[i:]}:
        for k in range(1, h//2+1):
            low = min(min((v*k)%h,(-v*k)%h) for v in V)
            if low*best.denominator > h*best.numerator:
                best = F(low,h)
    return best


def test_geometry(V, sample, rng):
    n = len(V)
    r, shared = type_i(V)
    base = F(1,2*n)
    xs = [F(1), F(57,50), F(99,70)]
    z = F(rng.randrange(101,140),100)
    xs = sorted(set(xs+[z]))
    profiles = []
    for x in xs:
        d = x*base
        hist = sweep(V,d)
        q, same = moment(V,d)
        assert sum(k*w for k,w in enumerate(hist)) == x
        assert sum(k*(k-1)*w for k,w in enumerate(hist)) == q+same
        layers = [sum((k-b)*hist[k] for k in range(b+1,n+1)) for b in range(1,n+1)]
        assert layers[0] == x-1+hist[0] and layers[0] >= x*r
        for prev_x, prev_h, prev_q, prev_layers in profiles:
            s = x/prev_x
            assert all(b >= s*a for a,b in zip(prev_layers,layers))
            assert q >= s*prev_q + 2*(layers[0]-s*prev_layers[0])
            assert hist[0] >= 1-s*(1-prev_h)
            assert prev_h >= 1-1/s - (q/s-prev_q)/2
        profiles.append((x,hist[0],q,layers))
    g = profiles[0][1]
    H = [height(u,v) for u,v in itertools.combinations(V,2)]
    weighted = 2*sum(min(F(1),F(2*n,h)) for h in H)/n**2
    assert g >= F(3,35)-weighted/2
    points = sorted({F(0),F(1),*(min(F(1),F(2*n,h)) for h in H)})
    integral = F(0)
    peak = F(0)
    for a,b in zip(points,points[1:]):
        rho = F(2*sum(h*b <= 2*n for h in H),n**2)
        integral += (b-a)*rho
        peak = max(peak,b**512*rho**1025)
    assert integral == weighted
    if weighted >= F(171,1000):
        assert peak > F(1,2**14)**256
    for cutoff in (2,7,23):
        kept = [v for v,p in zip(V,shared) if p < F(1,cutoff)]
        assert all(height(u,v)>cutoff for u,v in itertools.combinations(kept,2))
        assert len(V)-len(kept) <= n*cutoff*r
        mass = 2*sum(min(F(1),F(2*n,height(u,v))) for u,v in itertools.combinations(kept,2))/n**2
        assert weighted-mass <= 2*F(n-len(kept),n)
    if n > 1 and sum(h<=64*n for h in H)*64 <= n*n:
        assert g >= F(390473,7096320)
        assert next(row[1] for row in profiles if row[0]==F(57,50)) >= F(20359,591360000)
    if sample:
        ml = exact_ml(V)
        assert ml > base and ml >= base/(1-g)
        if V == tuple(range(1,n+1)):
            assert ml == F(1,n+1)
    return r, profiles[0][2], g


def speed_sets(rng, count):
    ps = primes_up_to(113)
    smooth = [a for a in range(1,121) if all(p in (2,3,5) for p in primes_up_to(a) if a%p==0)]
    dpool = [d for d in divisors(2520) if d<=140]
    boxes = sorted({60*a//b for a in range(1,10) for b in (1,2,3,4,5,6,10,12) if 60*a//b<=140})
    for i in range(count):
        n = rng.randint(2,9)
        mode = i%10
        if mode == 0:
            start = rng.randrange(1,80)
            V = range(start,start+n)
        elif mode == 1:
            V = rng.sample(ps,n)
        elif mode == 2:
            V = rng.sample(smooth,n)
        elif mode == 3:
            V = rng.sample(dpool,n)
        elif mode == 4:
            V = rng.sample(boxes,n)
        elif mode == 5:
            k = rng.randrange(2,30)
            V = [k*a for a in rng.sample(range(1,80),n)]
        elif mode == 6:
            V = [*range(1,n),rng.choice(ps[4:])]
        elif mode == 7:
            t = rng.randrange(1,60)
            V = rng.sample(range(t,t+2*n+1),n)
        else:
            V = rng.sample(range(1,121),n)
        yield normalize(V)
    for n in (*range(2,17),32,48,64):
        yield tuple(range(1,n+1))
    # Huge separated pairs exercise the sparse Type II condition in every run.
    for n in range(3,10):
        big_primes = [p for p in primes_up_to(780) if p>64*n]
        for _ in range(8):
            yield tuple(sorted(rng.sample(big_primes,n)))
    for a in range(1,33):
        for b in (257,521,1031):
            yield normalize((a,b))


def evolution(rng):
    for metric in ('type I','distinct-center pair moment'):
        for n in (4,7,9):
            V = tuple(sorted(rng.sample(range(1,110),n)))
            def score(v):
                return type_i(v,False)[0] if metric=='type I' else moment(v,F(1,2*n))[0]
            current = score(V)
            for i in range(180):
                child = list(V)
                child[rng.randrange(n)] = rng.randrange(1,121)
                if len(set(child)) < n:
                    continue
                child = normalize(child)
                value = score(child)
                if value <= current or rng.randrange(24)==0:
                    V,current = child,value
                yield child


def mobius(n):
    if any(n% (p*p)==0 for p in primes_up_to(math.isqrt(n))):
        return 0
    return (-1)**sum(n%p==0 for p in primes_up_to(n))


def test_sieve(z):
    mu = [0]+[mobius(d) for d in range(1,z+1)]
    G = sum(F(mu[r]**2,phi(r)) for r in range(1,z+1))
    H = sum(F(1,k) for k in range(1,z+1))
    assert G >= H
    w = {d:d*sum(F(mu[r//d]*mu[r],phi(r)) for r in range(d,z+1,d))/G for d in range(1,z+1)}
    assert w[1]==1 and max(map(abs,w.values()))<=1
    assert sum(a*b/math.lcm(d,e) for d,a in w.items() for e,b in w.items())==1/G
    for N in (z,2*z+3,10*z+1,19*z+7):
        rough = sum(all(m%p for p in primes_up_to(z)) for m in range(1,N+1))
        upper = sum(a*b*(N//math.lcm(d,e)) for d,a in w.items() for e,b in w.items())
        assert rough<=upper<=N/G+z*z


def test_coordinates(V, rng):
    n=len(V)
    p=rng.choice((2,3,5,7,11))
    arch=rng.randrange(2)
    def coord(v):
        if arch:
            return v.bit_length()-1
        i=0
        while v%p==0:
            i+=1;v//=p
        return i
    if arch:
        p=2
    T=rng.randrange(2,140)
    edges=[(u,v) for u in V for v in V if u!=v and height(u,v)<=T]
    if not edges:
        return
    sizes=Counter(map(coord,V));blocks=Counter((coord(u),coord(v)) for u,v in edges)
    M={2:F(5,2),3:F(2),5:F(5,3),7:F(3,2),11:F(7,5)}[p]
    assert p**512*((M*M-1)/(M*M+1))**1025>=1
    # F'/F = mu**q * (alpha*beta)**(-3q/4) * p**|i-j|.
    # Compare its 1024th power and the local norm budget by integer powers.
    assert any((F(k,len(edges))*M)**4100*p**(1024*abs(i-j)) >= F(sizes[i]*sizes[j],n*n)**3075 for (i,j),k in blocks.items())
    for u,v in edges:
        a,b=(w//math.gcd(u,v) for w in (u,v))
        assert a*b*2**abs((u.bit_length()-1)-(v.bit_length()-1)) <= 2*T*T
    # Product identity and rank bounds for a genuinely centered, arbitrary box.
    N=rng.choice(V);base=V[0];dyadic=[v for v in V if base<=v<2*base]
    complexity=lambda v:(v//math.gcd(v,N))*(N//math.gcd(v,N))
    ranks=sorted(map(complexity,dyadic))
    for i,vstar in enumerate(ranks,1):
        assert i*i<=2*vstar*vstar
    for u,v in itertools.combinations(V,2):
        if all(not ((u//math.gcd(u,N))%ell==0 and (v//math.gcd(v,N))%ell==0) and not ((N//math.gcd(u,N))%ell==0 and (N//math.gcd(v,N))%ell==0) for ell in primes_up_to(max(V))):
            assert complexity(u)*complexity(v)==u*v//math.gcd(u,v)**2



def arbitrary_intervals(rng):
    """Independent exact check of the real coloring and center-dilation steps."""
    intervals = [(rng.randrange(-9,10),rng.randrange(1,9)) for _ in range(rng.randint(3,14))]
    k = rng.randint(1,5)
    def analyze(scale):
        data = sorted((scale*c-r,scale*c+r,i) for i,(c,r) in enumerate(intervals))
        colors = {}; active = []
        for left,right,i in data:
            active = sorted(((r,j) for r,j in active if r>left),reverse=True)
            if len(active) >= k:
                color = colors[active[k-1][1]]
            else:
                color = next(h for h in range(k) if h not in {colors[j] for _,j in active})
            colors[i]=color;active.append((right,i))
        points=sorted({x for l,r,_ in data for x in (l,r)})
        integral=0
        for l,r in zip(points,points[1:]):
            live=[i for a,b,i in data if a<=l and b>=r]
            assert len({colors[i] for i in live})==min(len(live),k)
            integral+=(r-l)*min(len(live),k)
        return integral
    assert analyze(2)>=analyze(1)


def check_packing_instance(rng):
    # Small parameters deliberately make both cofactor and rough cases nonempty.
    P=rng.choice((2,3,5)); K=rng.randint(P+1,2*P+3); Y=rng.randint(K,3*K); M=K*Y
    A=rng.randint(30,320); B=rng.randint(2,15)
    rough=[i for i in range(1,A+1) if all(i%p for p in primes_up_to(P))]
    small=[i for i in rough if i<=B]
    pairs=[(rng.choice(rough),rng.choice(small)) for _ in range(28)]
    independent=[]
    for a,b in pairs:
        if all(height(a*d,b*c)>M for c,d in independent): independent.append((a,b))
    images=set(); exceptional=0
    for a,b in independent:
        choices=[d for d in divisors(a) if K<=d<=M]
        if choices:
            key=(a//choices[0],b); assert key not in images;images.add(key)
            assert key[0]*K<=A
        else:
            residual=a
            for p in primes_up_to(Y):
                while residual%p==0: residual//=p
            smooth=a//residual
            assert smooth<K and smooth in rough
            exceptional+=1
    assert len(images)<=A*B//K
    counted=sum(all(r%p for p in primes_up_to(Y)) for r in range(1,A+1))
    assert counted>=1
    # Count the actual exceptional parameter box to verify the row upper bound.
    upper=sum(sum(all(r%p for p in primes_up_to(Y)) for r in range(1,A//v+1)) for v in rough if v<K)*B
    assert exceptional<=upper


def symbolic_large_primes(rng, count):
    # Nonzero off-arm mass at actual primes exceeding P. These inputs exercise
    # concentration at scales a direct circle sweep could never enumerate.
    base=2**32; primes=[]; trial=primes_up_to(65538)
    for p in range(base+1,base+1500,2):
        if all(p%d for d in trial if d*d<=p): primes.append(p)
    for i in range(count):
        p=rng.choice(primes); m=math.isqrt(2*p)+rng.randrange(2,1800)
        t=F(1,m*m); tail=F(1,2*m**3)
        mu=(1-2*t,t-tail/2,t-tail/2,tail)
        assert min(mu)>0 and sum(mu)==1
        # All comparisons below imply the actual q-envelope since q>4.
        assert mu[0]**2 <= (1-t)**3 and mu[3]**2<=t**3
        assert p*mu[1]**4 <= (t*(1-t))**3
        assert (1-t)**2 > F(29,30) and p*t<3**4
        # p**(-3/2) is smaller than p**(-6/q).
        assert tail**2*p**3<737**2
        # The two-level split at this coordinate has F_ij/F <= 1.
        if i%90==0:
            prod=((1-t)**2,t*(1-t),t*(1-t),t*t)
            assert all(x**4100 * p**(1024*(j in (1,2))) <= v**3075 for j,(x,v) in enumerate(zip(mu,prod)))


def large_symbolic_graph(rng, count):
    # Exact on the original integer graph, without enumerating its huge periods.
    big=4294967311
    for _ in range(count):
        n=rng.randrange(3,13)
        c=rng.randrange(1,200)
        V=tuple(sorted({c*2**rng.randrange(7)*3**rng.randrange(4)*big**rng.randrange(4) for _ in range(n)}))
        if len(V)<2:continue
        denom=len(V)**2
        H=[height(u,v) for u,v in itertools.combinations(V,2)]
        T=rng.choice(H); edges=[(u,v) for u in V for v in V if u!=v and height(u,v)<=T]
        scale=2*T*T; a=b=len(V)
        def val(v,p):
            j=0
            while v%p==0:v//=p;j+=1
            return j
        row=col=V;processed=[]
        for p in ('size',2,3,big):
            level=(lambda v:v.bit_length()-1) if p=='size' else (lambda v:val(v,p))
            blocks=Counter((level(u),level(v)) for u,v in edges)
            i,j=rng.choice(list(blocks)); base=2 if p=='size' else p
            row=tuple(u for u in row if level(u)==i);col=tuple(v for v in col if level(v)==j)
            edges=[(u,v) for u,v in edges if level(u)==i and level(v)==j]
            scale=F(scale,base**abs(i-j));processed.append((p,i,j))
            for u,v in edges:
                g=math.gcd(u,v); ordinary=(u//g)*(v//g)*2**abs((u.bit_length()-1)-(v.bit_length()-1))
                fixed=math.prod((2 if l=='size' else l)**abs(x-y) for l,x,y in processed)
                assert ordinary%fixed==0 and ordinary//fixed<=scale
            assert len(edges)==blocks[i,j] and len(row)*len(col)<=a*b<=denom
            a,b=len(row),len(col)



def check_rank_count(rng):
    a,b=rng.randint(2,70),rng.randint(2,70)
    cap=rng.randint(1,2*a*b)
    edges=sum(min(b,cap//i) for i in range(1,a+1))
    assert 6*edges**4 <= 7*cap*(a*b)**3
    # An external edge list tests the rank argument with missing vertices.
    left=sorted(rng.sample(range(1,240),a))
    right=sorted(rng.sample(range(1,240),b))
    edges=[(u,v) for u in left for v in right if u*v<=cap]
    if edges:
        incident_x=sorted({u for u,v in edges});incident_y=sorted({v for u,v in edges})
        drop=sum(u==incident_x[0] or v==incident_y[0] for u,v in edges)
        assert drop<=a+b
        density=F(len(edges),a*b)
        assert all(u*v<=cap for u,v in edges)
        assert 32*cap>density**2*a*b


def check_kernel_inputs(rng, count):
    # Input probabilities given by fourth powers. Peak, central-cross estimates
    # and PSD Cauchy-Schwarz can then be checked with exact rational arithmetic.
    for _ in range(count):
        vec=[rng.randrange(0,8) for _ in range(rng.randint(2,8))];vec[rng.randrange(len(vec))]+=1
        other=[rng.randrange(0,9) for _ in vec];other[0]+=1
        l=F(rng.randrange(1,16),17)
        def bil(x,y):
            return sum(l**abs(i-j)*a**3*b**3 for i,a in enumerate(x) for j,b in enumerate(y))
        X=sum(a**4 for a in vec);Y=sum(a**4 for a in other)
        S=bil(vec,vec); S2=bil(other,other); both=bil(vec,other)
        assert both*both<=S*S2
        assert both**4*(1-l*l)**2<=(1+l*l)**2*(X*Y)**3
        a0=((1-l)/(1+l))**2
        h4=2*l**4/(1-l**4); h=root_hi(h4,4)
        bh=(1+h)*root_hi(F(1,2),2) if h>F(1,2) else 1+h4/(2*(1-2*root_hi(h4,2)))
        m=1+(bh-1)/(1-(1-a0)*root_hi(1-a0,2))
        assert S*S<=m*m*X**3 and both**4<=m**4*(X*Y)**3
        if S*S>=X**3:
            assert F(max(vec)**4,X)>=((1-l)/(1+l))**2
        k=vec.index(max(vec)); a=vec[k]**4;rest=X-a
        arm=sum(l**abs(k-j)*vec[k]**3*v**3 for j,v in enumerate(vec) if j!=k)
        assert arm**4 <= (2*l**4/(1-l**4))*(a*rest)**3

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cases', type=int, default=4000)
    parser.add_argument('--seed', type=int, default=161)
    args=parser.parse_args(); rng=random.Random(args.seed)
    seen=set(); minima=[(F(10),()) for _ in range(3)]; sparse=0; ml_count=0
    exhaustive=(normalize(v) for n in range(2,13) for v in itertools.combinations(range(1,13),n))
    for V in itertools.chain(speed_sets(rng,args.cases),evolution(rng),exhaustive):
        if V in seen: continue
        seen.add(V)
        n=len(V)
        use_ml = len(seen)%13==0 or V==tuple(range(1,n+1)) or n==2 or V[-1]<=12
        ml_count+=use_ml
        results=test_geometry(V,use_ml,rng)
        if len(seen)%3==0: test_coordinates(V,rng)
        sparse+=64*sum(height(u,v)<=64*n for u,v in itertools.combinations(V,2))<=n*n
        minima=[min(a,(b,V)) for a,b in zip(minima,results)]
    for V in rng.sample(sorted(seen),200):
        n=len(V);factor=rng.randrange(2,7); scaled=tuple(v*factor for v in V)
        d=F(1,2*n)
        assert sweep(V,d)==sweep(scaled,d)
        assert moment(V,d)==moment(scaled,d)
        assert type_i(V)==type_i(scaled)
    for z in range(2,45): test_sieve(z)
    for _ in range(2000):
        arbitrary_intervals(rng); check_packing_instance(rng); check_rank_count(rng)
    symbolic_large_primes(rng,2400)
    large_symbolic_graph(rng,2400)
    check_kernel_inputs(rng,2400)
    print('PASS: 2000 interval/packing/rank cases; 2400 each of large-prime distributions, symbolic restricted graphs and kernel inputs')
    for p in (7,31,127,509):
        assert all(height(u,p)==p for u in range(1,p)) and phi(p)==p-1
    print('PASS:',len(seen),'distinct normalized speed sets;',sparse,'sparse Type II cases;',ml_count,'exact maximum-loneliness computations')
    for label,record in zip(('Type I','Type II moment','uncovered'),minima): print('minimum',label,*record)


if __name__=='__main__':
    main()
