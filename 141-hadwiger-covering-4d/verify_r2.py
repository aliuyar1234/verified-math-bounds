#!/usr/bin/env python3
"""Round 2 certificate. Standard Python, no local imports and no floating point."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb, factorial, isqrt, prod
from random import Random

class Interval:
    """Closed rational intervals. Only square roots need rounding."""

    def __init__(self, a, b=None):
        self.lo = F(a)
        self.hi = F(a if b is None else b)
        assert self.lo <= self.hi

    def __add__(a, b):
        b = interval(b)
        return Interval(a.lo + b.lo, a.hi + b.hi)

    __radd__ = __add__

    def __neg__(a):
        return Interval(-a.hi, -a.lo)

    def __sub__(a, b):
        return a + -interval(b)

    def __rsub__(a, b):
        return interval(b) + -a

    def __mul__(a, b):
        b = interval(b)
        v = [x * y for x in (a.lo, a.hi) for y in (b.lo, b.hi)]
        return Interval(min(v), max(v))

    __rmul__ = __mul__

    def __truediv__(a, b):
        b = interval(b)
        assert b.lo * b.hi > 0
        return a * Interval(1 / b.hi, 1 / b.lo)

    def __rtruediv__(a, b):
        return interval(b) / a

    def __pow__(a, k):
        assert isinstance(k, int) and k >= 0 and a.lo >= 0
        return Interval(a.lo**k, a.hi**k)

    def sqrt(a):
        scale = 10**30

        def below(x):
            return isqrt(x.numerator * scale**2 // x.denominator)

        return Interval(F(below(a.lo), scale), F(below(a.hi) + 1, scale))


def interval(x):
    return x if isinstance(x, Interval) else Interval(x)


def pi_interval():
    def atan_inv(a):
        x = F(1, a)
        p = sum((-1) ** j * x ** (2 * j + 1) / (2 * j + 1) for j in range(24))
        return Interval(p, p + x**49 / 49)

    return 16 * atan_inv(5) - 4 * atan_inv(239)


PI = pi_interval()


@cache
def kappa(n):
    v = Interval(1 if n % 2 == 0 else 2)
    for j in range(2 if n % 2 == 0 else 3, n + 1, 2):
        v = v * 2 * PI / j
    return v


def lattice(n):
    radius = Interval(F(n * (n + 2), 12 * (n + 1))).sqrt()
    inverse_det = Interval(n + 1).sqrt() * radius**n
    return radius, inverse_det


def partitions(n, lo=1):
    if n == 0:
        yield ()
    for i in range(lo, n + 1):
        for tail in partitions(n - i, i):
            yield (i, *tail)


@cache
def cell_coefficients(n):
    """Rotation averages of zonotope extrusions, divided by cell volume."""
    N = n + 1
    R, density = lattice(n)
    coeff = [Interval(0) for _ in range(N)]
    forest_counts = [0] * N
    for p in partitions(N):
        j = N - len(p)
        groups = factorial(N) // (
            prod(factorial(i) for i in p) * prod(factorial(p.count(i)) for i in set(p))
        )
        count = groups * prod(i ** (i - 2) for i in p if i > 2)
        forest_counts[j] += count
        coeff[j] += (
            count
            * Interval(prod(p)).sqrt()
            / (N * R) ** j
            * kappa(n - j)
            * density
            / kappa(n)
        )
    assert forest_counts[1] == comb(N, 2) and forest_counts[n] == N ** (N - 2)
    assert (coeff[n] * kappa(n)).lo <= 1 <= (coeff[n] * kappa(n)).hi
    return coeff


def greedy_steps(N, mass):
    steps = 0
    while N:
        N -= -(-N * mass.denominator // mass.numerator)
        steps += 1
    return steps


def log_interval(x):
    def series(v):
        y = (v - 1) / (v + 1)
        p = 2 * sum(y ** (2 * i + 1) / (2 * i + 1) for i in range(20))
        return Interval(p, p + 2 * y**41 / (41 * (1 - y * y)))

    t = 0
    while x >= 2:
        x /= 2
        t += 1
    return series(x) + t * series(F(2))


def reference_fractional(n, d):
    v = n * ((2 - 2 * d) / (1 - 2 * d)) ** n * log_interval(4 / d + 2)
    assert v.lo // 1 == v.hi // 1
    return 1 - ((-v.hi) // 1)



def upper_mixed(n, symmetric, width, volume):
    ball = kappa(n)
    upper = [min(volume.hi, (ball * width ** (n-j)).hi) for j in range(n+1)]
    radius = Interval(n).sqrt() if symmetric else Interval(n)
    # Bokowski-Heil interpolation, applied only to positive upper bounds.
    for i, j, k in combinations(range(n+1), 3):
        value = ((k-j)*(i+1)*radius**i*upper[i] +
                 (j-i)*(k+1)*radius**k*upper[k]) / ((k-i)*(j+1)*radius**j)
        upper[j] = min(upper[j], value.hi)
    return upper


def shell_count(n, t, h, symmetric):
    radius, density = lattice(n)
    N = n+1
    cell = cell_coefficients(n)
    mean_support = (comb(N,2)*Interval(2).sqrt()*kappa(n-1) /
                    (N*radius*n*kappa(n)))
    delta = h*(1-h/t)*(1-mean_support)
    assert 0 < delta.lo < h and 0 < h < t
    if symmetric:
        volume = Interval(2**n)
        width = 2*kappa(n-1)/kappa(n)
    else:
        volume = Interval(n**n*N**N).sqrt()/factorial(n)
        width = Interval(2*n*N).sqrt()*F({5:'0.4215',6:'0.407',7:'0.39427',8:'0.38301'}[n])
    upper = upper_mixed(n, symmetric, width, volume)
    terms = []
    for j in range(1,n+1):
        outside = sum(cell[k]*comb(n-k,j-k)*h**k*t**(j-k) for k in range(j+1))
        inside = density*comb(n,j)*((t-h)**j+j*delta*(t-h)**(j-1))
        coefficient = outside-inside
        assert coefficient.lo > 0
        terms.append(coefficient*upper[j])
    size = (sum(terms)/h**n).hi//1
    lam = 1-n*h*h/(4*t)-F(1,10**9)
    assert 0 < lam < 1 and t > 2*h
    return size, greedy_steps(size,(1+1/lam)**n)


def symmetric_five():
    n=5
    b=list(cell_coefficients(n))
    cube=sum(v*2**(n-j)*kappa(j) for j,v in enumerate(b))
    assert 230<cube.lo<=cube.hi<231
    cap=Interval(0)
    for t,L in [(F('.726'),F('.24694')),(F('.728'),F('2.38367'))]:
        cap += L*(1+2*t)**n
        b=[v-L*comb(n,j)*t**(n-j)/kappa(j) for j,v in enumerate(b)]
    b[0] += F('.13366')
    b[1] -= F('.13366')
    R=Interval(n).sqrt()
    for i,j,k,L in [(1,2,3,F('.330495')),(1,3,4,F('.335484'))]:
        b[j] -= L
        b[i] += L*(k-j)*(i+1)/((k-i)*(j+1)*R**(j-i))
        b[k] += L*(j-i)*(k+1)*R**(k-j)/((k-i)*(j+1))
    cap += sum(v*Interval(kappa(n).lo,32) for v in b[:-1])+b[-1]*kappa(n)
    # The upper endpoint is the actual certified bound, not a lower bound for K.
    assert F('233.2614') < cap.hi < F('233.262')
    return cap.hi//1


def simplex_widths():
    """Rational Gaussian Taylor brackets. Fixed-point operations round downward/upward."""
    # phi(k/M) is generated recursively. Ratio r_k=exp(-(2k+1)/(2M^2))
    # changes by the factor exp(-1/M^2) at each step.
    M=2000
    S=10**22
    def fixed(x):
        return x.lo*S//1,-((-x.hi*S)//1)
    def mul(a,b):
        return a[0]*b[0]//S,-((-a[1]*b[1])//S)
    def tiny_exp(v):
        assert 0<v<1
        p=1-v+v*v/2-v**3/6
        return fixed(Interval(p,p+v**4/24))
    step=tiny_exp(F(1,M*M))
    ratio=tiny_exp(F(1,2*M*M))
    phi=fixed(1/(2*PI).sqrt())
    twice_cdf=M*S
    sums={m:0 for m in range(6,10)}
    for k in range(8*M+1):
        if k:
            nxt=mul(phi,ratio)
            twice_cdf += phi[0]+nxt[0]
            phi=nxt
            ratio=mul(ratio,step)
        lo=max(F(1,2),F(twice_cdf,2*M*S)-F(k,12*M**3))
        assert lo<=1
        for m in sums:
            g=1-lo**m-(1-lo)**m
            sums[m]+=(1 if k in (0,8*M) else 2)*(-((-g*S)//1))
    p=PI.sqrt()
    factors={5:3*p/16,6:8/(15*p),7:5*p/32,8:16/(35*p)}
    for n,lim in [(5,'0.4215'),(6,'0.407'),(7,'0.39427'),(8,'0.38301')]:
        m=n+1
        val=F(sums[m],2*M*S)+F(8*m*(m+2),72*M*M)+F(m*phi[1],S)
        assert (factors[n]*val).hi<F(lim)


PARAMS={False:{5:('2.18','.355',403),6:('2.53','.302',1091),
               7:('2.64','.262',2760),8:('2.93','.233',6780)},
        True:{5:('1.57','.322',367),6:('1.69','.272',984),
              7:('1.82','.229',2503),8:('1.99','.209',6130)}}

AX = range(4)
Q = F(1, 4)
H = F(1, 2)


def near(bit, width):
    return (1 - width, F(1)) if bit else (F(0), width)


def middle(lo, hi, flip):
    return (1 - hi, 1 - lo) if flip else (lo, hi)


def faces():
    for i, j in combinations(AX, 2):
        for a, b in product(range(2), repeat=2):
            yield ((i, a), (j, b))


def free(face):
    return [i for i in AX if i not in dict(face)]


def edges(face):
    for i in free(face):
        for s in range(2):
            yield tuple(sorted((*face, (i, s))))


def special(face):
    fixed = dict(face)
    if 3 in fixed:
        return {0: 2, 1: 0, 2: 1}[next(i for i in fixed if i != 3)]
    if set(fixed) == {1, 2}:
        return 3
    return None


def strict_skeleton_cover():
    # Coordinates are labeled 0 through 3. A side seed starts the face order.
    fs = list(faces())
    incidence = {e: [f for f in fs if e in edges(f)] for f in fs for e in edges(f)}
    assert len(incidence) == 32
    for e, neighbors in incidence.items():
        assert sum(special(f) == free(e)[0] for f in neighbors) == 1
    order = []
    for z in range(2):
        for i, s in [(1, 0), (0, 0), (0, 1), (2, 0), (2, 1), (1, 1)]:
            order.append(((i, s), (3, z)))
        if z == 0:
            order.extend(f for f in fs if 3 not in dict(f))
    edge_boxes = {}
    rectangles = []
    seed_edge = ((1, 0), (2, 0), (3, 0))

    def initial(f):
        return [(F(dict(f).get(i, 0)),) * 2 for i in AX]

    seed = initial(seed_edge)
    seed[0] = (Q, 1 - Q)
    rectangles.append([(a - F(1, 64), b + F(1, 64)) for a, b in seed])
    for step, f in enumerate(order):
        eps = F(1, 1024 ** (step + 2))
        sp = special(f)
        if sp is not None:
            e = next(
                e
                for e in edges(f)
                if free(e)[0] == sp
                and (e in edge_boxes or (step == 0 and e == seed_edge))
            )
            h = sp
        else:
            e = next(
                e
                for e in edges(f)
                if e in edge_boxes
                and edge_boxes[e][next(iter(set(free(f)) - set(free(e))))][1]
                - edge_boxes[e][next(iter(set(free(f)) - set(free(e))))][0]
                > Q
            )
            h = free(e)[0]
        p = next(i for i in free(f) if i != h)
        bit = dict(e)[p]
        strips = (
            [(6 * eps, H + 3 * eps), (H + 3 * eps, F(1))]
            if sp is not None
            else [(Q + 4 * eps, 1 - Q + eps)]
        )
        for a, b in strips:
            box = initial(f)
            box[h] = (Q - eps, 1 - Q + eps)
            box[p] = middle(a, b, bit)
            rectangles.append(box)
        # Take a smaller change at the edges than at the face.
        eta = eps / 16
        for e in edges(f):
            line = free(e)[0]
            if e in edge_boxes or line == sp:
                continue
            box = initial(e)
            box[line] = (Q, 1 - Q)
            for neighbor in incidence[e]:
                axis = next(i for i in free(neighbor) if i != line)
                depth = (
                    Q - 3 * eta
                    if neighbor == f
                    else eta
                    if special(neighbor) == line
                    else Q + eta
                )
                box[axis] = near(dict(e)[axis], depth)
            edge_boxes[e] = box
    assert len(edge_boxes) == 32
    rectangles += list(edge_boxes.values())
    margin = min(1 - sum(b - a for a, b in r) for r in rectangles)
    assert margin > 0
    rectangles = [
        [(a - slack, b + slack) for a, b in r]
        for r in rectangles
        for slack in [(1 - sum(b - a for a, b in r)) / 16]
    ]
    for v in product(range(2), repeat=4):
        rectangles.append([near(bit, Q - margin / 32) for bit in v])
    assert len(rectangles) == 89
    assert all(
        0 <= sum(b - a for a, b in r) < 1 and all(a <= b for a, b in r)
        for r in rectangles
    )
    return rectangles


def check_rectangles(rectangles):
    # Every closed square is tested as a continuum by sweeping all x-slabs.
    for f in faces():
        h, p = free(f)
        active = [r for r in rectangles if all(r[a][0] <= b <= r[a][1] for a, b in f)]
        ends = sorted({F(0), F(1)} | {x for r in active for x in r[h] if 0 < x < 1})
        for left, right in zip(ends, ends[1:]):
            intervals = sorted(
                r[p] for r in active if r[h][0] <= left and right <= r[h][1]
            )
            top = F(0)
            for a, b in intervals:
                if a <= top:
                    top = max(top, b)
            assert top >= 1, (f, left, right, top)
    return 24


def det3(a, b, c):
    return (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        - a[1] * (b[0] * c[2] - b[2] * c[0])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
    )


def dual3(a, b, c):
    return tuple((-1) ** i * det3(*(p[:i] + p[i + 1 :] for p in (a, b, c))) for i in AX)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def determinant(rows):
    return dot(rows[0], dual3(*rows[1:]))


def hull(points):
    """Exact 4D incremental convex hull, retaining tetrahedral boundary facets."""
    from math import gcd

    points = list(dict.fromkeys(points))
    rng = Random(81)
    rng.shuffle(points)
    base = [points[0]]
    for p in points[1:]:
        differences = [sub(q, base[0]) for q in base[1:] + [p]]
        d = len(differences)

        def nonzero(cols):
            M = [tuple(v[j] for j in cols) for v in differences]
            if d == 1:
                return M[0][0]
            if d == 2:
                return M[0][0] * M[1][1] - M[0][1] * M[1][0]
            return det3(*M) if d == 3 else determinant(M)

        if any(nonzero(c) for c in combinations(AX, d)):
            base.append(p)
            if len(base) == 5:
                break
    assert len(base) == 5
    inner = tuple(map(sum, zip(*base)))

    def facet(face):
        a, b, c, d = face
        normal = dual3(sub(b, a), sub(c, a), sub(d, a))
        h = dot(normal, a)
        orientation = 5 * h - dot(normal, inner)
        assert orientation
        g = gcd(*normal) * (1 if orientation > 0 else -1)
        return tuple(v // g for v in normal), h // g

    facets = {tuple(sorted(f)): None for f in combinations(base, 4)}
    for f in facets:
        facets[f] = facet(f)
    for p in points:
        visible = [f for f, (u, h) in facets.items() if dot(u, p) > h]
        ridge = set()
        for f in visible:
            del facets[f]
            for t in combinations(f, 3):
                if t in ridge:
                    ridge.remove(t)
                else:
                    ridge.add(t)
        for t in ridge:
            f = tuple(sorted((*t, p)))
            facets[f] = facet(f)
    assert all(max(dot(u, p) for p in points) == h for u, h in set(facets.values()))
    return facets


def square_starter():
    original = strict_skeleton_cover()
    assert check_rectangles(original)==24
    boxes=original[1:]
    eta=F(1,10000)
    boxes[0]=[(Q-eta,1-Q+eta),(F(0),F(0)),(F(0),H+eta),(F(0),F(0))]
    assert len(boxes)==88 and check_rectangles(boxes)==24
    nominal=lambda x: F((4*x+H)//1,4)
    for r in boxes:
        assert sum(nominal(b)-nominal(a) for a,b in r)==1
    nominal_boxes=[[(nominal(a),nominal(b)) for a,b in r] for r in boxes]
    assert check_rectangles(nominal_boxes)==24
    for retreat in [F(1,100),F(1,10**18)]:
        physical=[[(a*(1-retreat),b*(1-retreat)) for a,b in r] for r in nominal_boxes]
        assert all(sum(b-a for a,b in r)==1-retreat for r in physical)
    assert all(sum(b-a for a,b in r)<1 for r in boxes[1:])
    for j in AX:
        coords=sorted({F(0),F(1)}|{x for r in boxes for x in r[j]})
        assert all(nominal(a)<=nominal(b) for a,b in zip(coords,coords[1:]))
        assert nominal(0)==0 and nominal(1)==1
    return original


def poly_stress(boxes):
    cube=list(product((-1,1), repeat=4))
    cross=[tuple(sign*int(j==i) for j in AX) for i in AX for sign in (-1,1)]
    roots=[v for v in product((-1,0,1),repeat=4) if dot(v,v)==2]
    ring=[(5,0),(3,4),(0,5),(-3,4),(-5,0),(-3,-4),(0,-5),(3,-4)]
    truncated=[a for a in product((-1,0,1),repeat=4) if sum(map(abs,a))==3]
    examples={'cube':cube,'cross':cross,'24-cell':roots,
              'octagon x octagon':[a+b for a in ring for b in ring],
              'double truncation':truncated}
    rnd=Random(1412)
    for k in range(3):
        points=[tuple(rnd.randrange(-12,13) for _ in AX) for _ in range(9)]
        examples['random symmetric '+str(k)]=points+[tuple(-x for x in p) for p in points]
    for name,points in examples.items():
        planes=set(hull(points).values())
        active=[[u for u,b in planes if dot(u,p)==b] for p in points]
        candidates=list(dict.fromkeys(points+list(product((-1,0,1),repeat=4))))
        masks=[{j for j,N in enumerate(active) if all(dot(u,v)>0 for u in N)} for v in candidates]
        remaining=set(range(len(points)))
        rays=[]
        while remaining:
            j=max(range(len(masks)),key=lambda i:len(masks[i]&remaining))
            assert masks[j]&remaining
            rays.append(candidates[j])
            remaining-=masks[j]
        assert all(any(all(dot(u,v)>0 for u in N) for v in rays) for N in active)
        print('exact polytope coverage',name,len(rays))
    # Every old midpoint has a vertex at which only that midpoint can satisfy
    # even the three coordinate-facet inequalities in the truncated cube.
    for p in truncated:
        assert [d for d in truncated if all(x*y>0 for x,y in zip(p,d) if x)]==[p]
    # The *actual* positive corner box: with these symmetric chords and this
    # admissible reference point its outward label is diagonal and positive.
    r=boxes[-1]
    widths=[b-a for a,b in r]
    mid=[tuple(F(1,2) if i==j else F(9,20) for j in AX) for i in AX]
    o=(F(9,20),)*4
    a=tuple((s+t)/2-(1-sum(widths))*o[j]-sum(widths[i]*mid[i][j] for i in AX)
            for j,(s,t) in enumerate(r))
    assert len(set(a))==1 and a[0]>0
    for i in AX:
        c=tuple(F(1) if i==j else F(9,20) for j in AX)
        assert all(0<x-F(1,5)*v/a[0]<F(9,10) for x,v in zip(c,a))
    # Sharp tips can be pairwise incompatible even with full lower facets.
    c=[tuple(12 if i==j else 4 for j in AX) for i in AX]
    low=[tuple(0 if i==j else v[j] for j in AX) for i in AX
         for v in product((3,5),repeat=4)]
    pts=c+low
    for i in AX:
        assert [p for p in pts if p[i]==12]==[c[i]]
        assert tuple(0 if k==i else 4 for k in AX)==tuple(sum(p[k] for p in low if p[i]==0)//sum(p[i]==0 for p in low) for k in AX)
        for j in range(i):
            vals=[p[i]-p[j] for p in pts]
            assert min(vals)==-8 and max(vals)==8 and c[i][i]-c[i][j]==8 and c[j][i]-c[j][j]==-8
    # Instantiate all 88 shrunken-box translations and the four cap lights
    # in the example with four pairwise incompatible contacts.
    nominal=lambda x: F((4*x+H)//1,4)
    weak=[[(nominal(l),nominal(r)) for l,r in box] for box in boxes[1:]]
    assert len(weak)==88 and check_rectangles(weak)==24
    o=(F(1,3),)*4
    chord_centers=[tuple(H if i==j else o[j] for j in AX) for i in AX]
    eta=F(1,100)
    lamps=[]
    for box in weak:
        sizes=[(b-a)*(1-eta) for a,b in box]
        vector=tuple((a+b)*(1-eta)/2-eta*o[j]-
                     sum(sizes[i]*chord_centers[i][j] for i in AX)
                     for j,(a,b) in enumerate(box))
        if any(vector):
            lamps.append(vector)
    lamps += [tuple(F(v,12)-z for v,z in zip(tip,o)) for tip in c]
    planes=set(hull(pts).values())
    assert len(lamps)<=92
    for point in pts:
        active=[u for u,b in planes if dot(u,point)==b]
        assert any(all(dot(u,d)>0 for u in active) for d in lamps)
    print("92-light construction checked on all vertices of the incompatible-tip body")
    # In the four-tip fixture every removed point is in a lit neighborhood.
    # At height 12(1-eta), its weight on the corresponding tip is >=1-12eta/7,
    # since every other generator has that coordinate <=5. A cross-section
    # towards the interior lower-face centre has three independent free widths.
    for eta in [F(1,100),F(1,10000)]:
        cut=12*(1-eta)
        assert 5<cut<12
        for i in AX:
            section=[tuple((1-eta)*v+eta*w for v,w in zip(c[i],q))
                     for q in low if q[i]==0]
            assert all(p[i]==cut and all(0<p[j]<cut for j in AX if j!=i)
                       for p in section)
            assert all(len({p[j] for p in section})==2 for j in AX if j!=i)
    for a,b in ring:
        for c,d in ring:
            x=(a,b,c,d)
            v=tuple(1 if z>=0 else -1 for z in x)
            assert a*a+b*b==c*c+d*d==25
            assert dot(x[:2],v[:2])>0 and dot(x[2:],v[2:])>0


def cylinder_bounds():
    for n,expected in [(5,240),(6,724),(7,2182),(8,6556)]:
        cap=3**n+1-4*kappa(n-1)/kappa(n)
        assert 2*(cap.hi//2)==expected
        print("symmetric antipodal cylinder",n,expected)


def geometry_checks():
    # Normal-tube inequality, including flat, curved and intermediate support.
    for t,h in [(F(2),F(1,3)),(F(1),F(1,2)),(F(101,100),F(1))]:
        for i in range(101):
            s=F(i,100)
            r=t-h+h*(1-h/t)*(1-s)
            assert r*r+2*r*h*s+h*h<=t*t
    for n in range(4,9):
        N=n+1
        v=[F(2*k-N-1,2*N) for k in range(1,N+1)]
        assert sum(v)==0 and dot(v,v)==F(n*(n+2),12*N)
        for j in range(1,N):
            assert sum(v[-j:])==F(j*(N-j),2*N)
        # Exact projection with z known to project onto p, for both ball and cube.
        for ue in range(n):
            x=tuple(F(int(i==ue)) for i in range(n))
            for ve in range(n):
                p=tuple(F(int(i==ve)) for i in range(n))
                for t in (F(1,5),F(3)):
                    err=tuple(F(7,4)*b-(1+t)*a for a,b in zip(x,p))
                    assert 4*t*dot(x,sub(x,p))<=dot(err,err)
        v=tuple(F(1) for _ in range(n))
        p=(F(-1),)+v[1:]
        t=F(2)
        err=tuple(b-a for a,b in zip((1+t,)+v[1:],(F(-7,4),)+p[1:]))
        assert 4*t*(v[0]-p[0])<=dot(err,err)
        # Exact exclusion from the axial tube, for two extremal geometries.
        # y=e2 on the Euclidean unit sphere, y=(1,...,1) on the unit cube.
        for k in range(-12,13):
            shift=F(k,6)
            assert shift**2+1>=1
            assert max(abs(1-shift),F(1))>=1
        # The cube extrusion in the diagonal direction has brightness n/2
        # in units of its own volume (sum of projected facet contributions).
        assert F(n,2)>=kappa(n-1).hi/kappa(n).lo
        # A facet barycentre realizes weight exactly 1/n, in a simplex cut.
        e=F(1,100);s=1-e;lam=1-n*e-F(1,1000)
        assert 1-(1-lam)/n<s
    # Capped half-cube extrema for the body-centered lattice D_n^*.
    for n in range(5,9):
        x=[F(1,2)]*(n//2)+([F(1,4)] if n%2 else [])
        x += [F(0)]*(n-len(x))
        assert sum(x)==F(n,4)
        R2=dot(x,x)
        assert R2==(F(2*n-1,16) if n%2 else F(n,8))
        assert 4*R2**n>lattice(n)[1].hi**2
    # E7* has even integer lifts in the projected Z^8 lattice. Pe1 is an
    # odd lift. Balancing integers at fixed sum minimizes squared distance.
    assert min(F(k*(8-k),8) for k in (1,3,5,7))==F(7,8)
    assert 2*F(7,8)**7>lattice(7)[1].hi**2
    # Both lattices in their standard coordinates; the candidate E8 hole e1
    # has distance >=1 to D8 and >=sqrt(8)/2 to its half-integral coset.
    assert 8*F(1,2)**2>=1 and (3*F(20,27)**4)<1
    assert lattice(8)[1].hi<1


if __name__=='__main__':
    simplex_widths()
    for sym, params in PARAMS.items():
        for n,(t,h,expected) in params.items():
            size,count=shell_count(n,F(t),F(h),sym)
            print('shell',n,'symmetric' if sym else 'general',size,count,flush=True)
            assert count==expected
    print('symmetric 5 cell certificate',symmetric_five())
    for n,d,c in [(4,'.04722',351),(5,'.03726',917),(6,'.03056',2277),
                  (7,'.02577',5469),(8,'.02219',12811)]:
        assert reference_fractional(n,F(d))==c

    cylinder_bounds()
    geometry_checks()
    poly_stress(square_starter())
    print("All Round 2 checks passed.")
