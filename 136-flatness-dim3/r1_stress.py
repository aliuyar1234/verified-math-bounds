"""Exact geometric stress tests. Only the negative controls import the verifier."""
from fractions import Fraction as F
from functools import total_ordering
from itertools import combinations, product
from math import floor
from pathlib import Path
from random import Random
import runpy

R = F(247777, 62500)
rng = Random(136)


@total_ordering
class Quadratic:
    """A genuine irrational a + b sqrt(d); rational results collapse to Fraction."""

    def __init__(self, a, b, d):
        self.a, self.b, self.d = F(a), F(b), d

    def parts(self, other):
        if isinstance(other, Quadratic):
            assert self.d == other.d
            return other.a, other.b
        return F(other), F(0)

    def number(self, a, b):
        return Quadratic(a, b, self.d) if b else F(a)

    def __add__(self, other):
        a, b = self.parts(other)
        return self.number(self.a + a, self.b + b)

    __radd__ = __add__

    def __neg__(self):
        return self.number(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        a, b = self.parts(other)
        return self.number(self.a*a + self.d*self.b*b, self.a*b + self.b*a)

    __rmul__ = __mul__

    def __truediv__(self, other):
        a, b = self.parts(other)
        den = a*a - self.d*b*b
        return self * self.number(a/den, -b/den)

    def __rtruediv__(self, other):
        den = self.a*self.a - self.d*self.b*self.b
        return other * self.number(self.a/den, -self.b/den)

    def __pow__(self, n):
        value = F(1)
        for _ in range(n):
            value *= self
        return value

    def __eq__(self, other):
        return (isinstance(other, Quadratic) and
                (self.d, self.a, self.b) == (other.d, other.a, other.b))

    def __hash__(self):
        return hash((self.d, self.a, self.b))

    def __lt__(self, other):
        a, b = self.parts(other)
        a, b = self.a-a, self.b-b
        if not b:
            return a < 0
        if b > 0:
            return a < 0 and a*a > self.d*b*b
        return a <= 0 or a*a < self.d*b*b

    def __abs__(self):
        return -self if self < 0 else self

    def __floor__(self):
        radius = floor(abs(self.a) + self.d*abs(self.b)) + 2
        lo, hi = -radius, radius
        while hi-lo > 1:
            mid = (lo+hi)//2
            if self < mid:
                hi = mid
            else:
                lo = mid
        return lo

    def __repr__(self):
        return f"({self.a} + {self.b} sqrt({self.d}))"


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x-y for x, y in zip(a, b))


def mul(c, a):
    return tuple(c*x for x in a)


def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def det(a, b):
    return a[0]*b[1]-a[1]*b[0]


def hull(points):
    pts = sorted(set(points))
    if len(pts) < 3:
        return pts
    def chain(order):
        out = []
        for point in order:
            while len(out) >= 2 and det(sub(out[-1], out[-2]), sub(point, out[-1])) <= 0:
                out.pop()
            out.append(point)
        return out
    return chain(pts)[:-1] + chain(reversed(pts))[:-1]


def edges(poly):
    return zip(poly, poly[1:] + poly[:1])


def area(poly):
    return abs(sum(det(p, q) for p, q in edges(poly)))/F(2)


def differences(points):
    return set(sub(p, q) for p in points for q in points)


def polar2(poly):
    points = []
    for p, q in edges(poly):
        a, b = sub(q, p)
        n = (b, -a)
        points.append(mul(F(1)/dot(n, p), n))
    return hull(points)


def integers_in_box(points):
    return product(*(range(-floor(-min(axis)), floor(max(axis))+1) for axis in zip(*points)))


def shortest(support, feasible):
    """The <= incumbent sublevel is incumbent times the supplied polar vertices."""
    dim = len(support[0])
    incumbent = min(max(p[i] for p in support) for i in range(dim))
    vertices = [mul(incumbent, p) for p in feasible]
    return min((max(dot(p, v) for p in support), v)
               for v in integers_in_box(vertices) if any(v))


def hollow2(poly):
    return not any(all(det(sub(q, p), sub(v, p)) > 0 for p, q in edges(poly))
                   for v in integers_in_box(poly))


def planar(points):
    poly = hull(points)
    diff = hull(differences(poly))
    polar = polar2(diff)
    w, _ = shortest(diff, polar)
    lam, _ = shortest(polar, diff)
    return poly, diff, polar, w, lam


def contacts(t):
    x, y, z = t
    D = x*y*z+(1-x)*(1-y)*(1-z)
    # First contact at 0, second e1, third e2.
    return [(x*z/D, (1-x)*(1-y)/D), (-(1-z)*x/D, x*y/D),
            ((1-x)*(1-z)/D, -(1-x)*y/D)]


def contract(vertices, weights):
    return [tuple(sum(w*v[i] for w, v in zip(row, vertices)) for i in range(len(vertices[0])))
            for row in weights]


def test_planar_contact(t, sample):
    M = contacts(t)
    poly, diff, polar, w, lam = planar(sample)
    assert hollow2(poly)
    m = min(t)
    D = t[0]*t[1]*t[2] + (1-t[0])*(1-t[1])*(1-t[2])
    assert 2*area(hull(M))*D == 1
    assert w <= m/D
    assert w <= 1 or 3*(w-1)**2 <= 4
    if w <= 2:
        return w, lam
    assert lam >= m
    forms = [lambda p: 1-p[0]-p[1], lambda p: p[0], lambda p: p[1]]
    z = [min(poly, key=f) for f in forms]
    err = [(t[(i-1)%3]-w*D)/(1-t[(i+1)%3]) for i in range(3)]
    for i, f in enumerate(forms):
        gaps = sorted(f(v)-f(M[i]) for j,v in enumerate(M) if j != i)
        assert gaps == [(1-t[(i+1)%3])/D, t[(i-1)%3]/D]
        others = [M[(i+1)%3], M[(i+2)%3]]
        weight = area(hull(others+[z[i]])) / area(hull(M))
        assert weight >= 1-err[i]
    lower = 1-sum(err)
    assert area(hull(z)) >= lower*area(hull(M))
    if lower > 0:
        assert w*w*area(polar)/4 <= 3*m*w/(4*lower)
    assert w*w*area(polar) <= 4
    return w, lam


def projected(point, k):
    return tuple(x for i, x in enumerate(point) if i != k)


def facet_contribution(verts, normal):
    """Signed pyramid volume, using orthogonal coordinate projection."""
    vals = [dot(normal, p) for p in verts]
    height = max(vals)
    face = [p for p, v in zip(verts, vals) if v == height]
    if len(face) < 3:
        return F(0)
    k = next(i for i, n in enumerate(normal) if n)
    return area(hull([projected(p, k) for p in face]))*height/(3*abs(normal[k]))


def normals_of_difference(K):
    chords = [sub(p,q) for p,q in combinations(K, 2)]
    rays = set()
    for a,b in combinations(chords,2):
        n = cross(a,b)
        lead = next((t for t in n if t), None)
        if lead is not None:
            rays.add(mul(1/lead, n))
    return [mul(sign,n) for n in rays for sign in (-1,1)]


def bezout(a, b):
    if b == 0:
        return (abs(a), 1 if a >= 0 else -1, 0)
    g, p, q = bezout(b, a%b)
    return g, q, p-(a//b)*q


def adapted(v):
    a,b,c = v
    d,p,q = bezout(a,b)
    if not d:
        return ((1,0,0),(0,1,0),(0,0,c))
    g,k,l = bezout(d,c)
    assert g == 1
    return ((b//d,-a//d,0),(p*c,q*c,-d),(p*k,q*k,l))


def max_chord_projection(K, v, lam, polar):
    functional = max(polar, key=lambda u: dot(u,v))
    rows = adapted(v)
    # An exposed face containing v/lam. Reconstruct the chord by convex
    # combinations of endpoint pairs with zero projected displacement.
    def project(p):
        return (dot(rows[0],p),dot(rows[1],p))
    faces = [(project(sub(p,q)), project(q)) for p in K for q in K
             if dot(functional,sub(p,q)) == 1]
    for p,y in faces:
        if not any(p):
            return y
    for (p,y),(q,z) in combinations(faces,2):
        if det(p,q) == 0 and dot(p,q) < 0:
            i = next(i for i in (0,1) if p[i])
            k = p[i]/(p[i]-q[i])
            return tuple((1-k)*a+k*b for a,b in zip(y,z))
    for (p,y),(q,z),(r,h) in combinations(faces,3):
        div = det(sub(q,p),sub(r,p))
        if not div:
            continue
        coefficients = [det(q,r)/div,det(r,p)/div,det(p,q)/div]
        if min(coefficients) >= 0:
            return contract([y,z,h],[coefficients])[0]
    raise AssertionError("exposed face failed to supply a maximal chord")


def test_solid(K, expected=None):
    K = [tuple(x if isinstance(x,Quadratic) else F(x) for x in p) for p in K]
    D = sorted(differences(K))
    rays = normals_of_difference(K)
    support = [(n,max(dot(n,p) for p in K)) for n in rays]
    assert not any(all(dot(n,v)<h for n,h in support) for v in integers_in_box(K))
    polar = []
    volD = F(0)
    for n in rays:
        contribution = facet_contribution(D,n)
        if contribution:
            polar.append(mul(1/max(dot(n,p) for p in D),n))
            volD += contribution
    # A true face of the polar is indexed by a vertex of D. Normalize rays
    # first, since non-extreme difference points can lie on the same ray.
    dual_normals = {mul(1/abs(next(t for t in p if t)),p) for p in D if any(p)}
    volP = sum(facet_contribution(polar,n) for n in dual_normals)
    if len(K) == 4:
        a, b, c = [sub(p,K[0]) for p in K[1:]]
        assert volD == F(10,3)*abs(dot(a,cross(b,c)))
        assert volD*volP == F(40,3)
    w,_ = shortest(D,polar)
    lam,v = shortest(polar,D)
    if expected is not None:
        assert w == expected,(w,expected)
    assert w < R and volD*volP >= F(32,3)
    assert lam**3*volD <= 8 and w**3*volP <= 8
    x = w*lam
    assert x**3 <= 6 and F(32,3)*x**3 <= lam**3*volD*w**3*volP
    rows = adapted(v)
    assert abs(dot(rows[2],cross(rows[0],rows[1]))) == 1
    P = hull([(dot(rows[0],p),dot(rows[1],p)) for p in K])
    sec = polar2(hull(differences(P)))
    A = w*w*area(sec)/4
    assert A <= 1
    if 1 <= x < 2:
        assert w**3*volP/8 <= 1-(2-x)*(1-A)
        assert x**3 <= 6*(1-(2-x)*(1-A))
    if lam < 1:
        y = max_chord_projection(K,v,lam,polar)
        T = hull([tuple((1-lam)*a+lam*b for a,b in zip(p,y)) for p in P])
        _,_,Tpolar,wt,_ = planar(T)
        assert hollow2(T) and wt >= w-x
        assert (w-x)**2*area(Tpolar)/4 == A
        assert wt<=1 or 3*(wt-1)**2 <= 4
    return w, x


def fcc_tetra(root):
    # The published tetrahedron uses an affine index-16 lattice. Invert the
    # basis p2-p1,p3-p1,p4-p1 before enumerating ordinary integer points.
    A = 2+root
    raw = [(A,root,A),(-root,A,-A),(-A,-root,A),(root,-A,-A)]
    return [((x-y+z+1)/4,(x+y-z+1)/4,(-x+y+z+1)/4) for x,y,z in raw]


def negative_controls():
    ns = runpy.run_path(str(Path(__file__).with_name("r1_cert.py")))
    check = ns["verify"]
    for target in [F(395,100),F(3964,1000),F(34,10)]:
        try:
            check(target)
        except ValueError:
            continue
        raise AssertionError("corrupted target accepted")
    original = check.__globals__["X_MAX"]
    try:
        check.__globals__["X_MAX"] = F(18,10)
        try:
            check()
        except ValueError:
            return
        raise AssertionError("invalid root enclosure accepted")
    finally:
        check.__globals__["X_MAX"] = original


def named_shapes():
    r2, r3 = Quadratic(0,1,2), Quadratic(0,1,3)
    w,x = test_solid(fcc_tetra(r2), 2+r2)
    assert 1 < x < 2
    print("Codenotti–Santos affine-lattice tetrahedron:", w, flush=True)
    t = r3/3
    H = contacts((t,t,t))
    wh, lh = test_planar_contact((t,t,t),H)
    assert wh == 1+2*r3/3 and lh == t
    test_solid([(*v,z) for v in H for z in (0,3)], wh)
    test_solid(list(product((0,1), repeat=3)), F(1))
    axes = [(1,0,0),(0,1,0),(0,0,1)]
    center = (F(1,2),)*3
    octa = [tuple(a+sign*F(3,2)*b for a,b in zip(center,e))
            for e in axes for sign in (-1,1)]
    octa_w, octa_x = test_solid(octa, F(3))
    assert octa_x == 1 and octa_w > 1+2*r3/3+octa_x/2
    # A skew cross-polytope from a lattice automorphism and contraction.
    test_solid([(p+q,q+r,r) for p,q,r in octa], F(3))
    cubocta = [tuple(F(1,2)+F(i,2) for i in p)
               for p in product((-1,0,1),repeat=3) if sum(map(abs,p))==2]
    test_solid(cubocta,F(1))
    # A distorted hollow body with more than four exposed vertices.
    test_solid([(0,0,0),(4,0,1),(0,3,1),(1,1,0),(3,2,1),(0,1,0)])
    print("Hurkens prism, cube, octahedra, cuboctahedron and slab hull passed",flush=True)


def planar_suite(count):
    hard, quadrilaterals = 0, 0
    for i in range(count):
        if i%4 != 3:
            center = rng.randint(5640,5900)
            t = tuple(F(center+rng.randrange(-3,4),10000) for _ in range(3))
            vertices = contacts(t)
            # Unequal cuts move each exposed point by a different amount.
            den = rng.choice((1000,10000,50000))
            weights = []
            for j in range(3):
                left,right = F(rng.randrange(1,8),den),F(rng.randrange(1,8),den)
                row = [left,right]
                row.insert(j,1-left-right)
                weights.append(row)
            sample = contract(vertices,weights)
            # Add an independently perturbed point at a corner to make a quad.
            if i%3==0:
                row = [1-F(1,den),F(1,den),F(0)]
                sample += contract(vertices,[row])
            w,lam = test_planar_contact(t,sample)
            hard += w >= F(2147,1000)
            quadrilaterals += len(hull(sample))==4
            if lam <= F(1,2):
                assert w*(1-lam)<=1
            elif 3*lam*lam<=1:
                assert w*(1-3*lam+3*lam*lam)<=lam
        else:
            # Four outward protrusions over a square, with all four corner
            # products bounded by the contact inequalities.
            l,r,t,u = (F(rng.randrange(5,96),100) for _ in range(4))
            a,b = (F(rng.randrange(30,151),100) for _ in range(2))
            c = min((1-l)*t/a,(1-r)*(1-t)/b) * F(rng.randrange(30,101),100)
            d = min(l*u/a,r*(1-u)/b) * F(rng.randrange(30,101),100)
            # The protrusions alone need not contain the four corners.
            square = list(product((F(0),F(1)),repeat=2))
            body = hull(square+[(-a,l),(1+b,r),(t,1+c),(u,-d)])
            assert hollow2(body) and (a+b)*(c+d)<=1
            assert min(1+a+b,1+c+d)<=2
            # A genuine random hollow quadrilateral in a coordinate strip.
            quad = [(F(0),-a),(F(1),-b),(F(1),1+c),(F(0),1+d)]
            assert hollow2(hull(quad))
            quadrilaterals += 1
    for k in range(501,578):
        t = F(k,1000)
        w,lam = test_planar_contact((t,t,t), contacts((t,t,t)))
        assert lam == t and w == t/(1-3*t+3*t*t)
    for k in range(1,51):
        alpha = F(k,100)
        legs = [(F(0),F(0)),(1/alpha,F(0)),(F(0),1/(1-alpha))]
        tri,_,_,w,lam = planar(legs)
        assert hollow2(tri) and w == 1/(1-alpha) and lam==alpha
    assert hard > count//5 and quadrilaterals >= count//4
    print(f"{count} random planar cases ({hard} above 2.147), "
          f"{quadrilaterals} quadrilaterals, 50 right-triangle endpoints",flush=True)


def random_solids(count):
    # A triangle with rational contact parameters is hollow. Prisms and
    # pyramids with this projection can have arbitrary height without gaining
    # an interior lattice point. These families allow long exact cases.
    for i in range(count):
        t = tuple(F(rng.randrange(53,63),100) for _ in range(3))
        base,D,dual,w,lam = planar(contacts(t))
        assert hollow2(base)
        height = F(rng.randint(10,7000),7)
        height = max(height, 1/lam, w)
        # Horizontal base and a vertical chord of full height. A nonvertical
        # lattice direction projects to a nonzero integer planar direction.
        # Thus width w and first minimum 1/height follow separately.
        x = w/height
        s = w-x
        point = tuple(sum(p[j] for p in base)/3 for j in (0,1))
        if i%2:
            raw = [(*p,z) for p in base for z in (0,height)]
            volume_C,volume_Bpolar = 2*height*area(D), 2*area(dual)/(3*height)
        else:
            weights = [F(rng.randint(1,100)) for _ in base]
            point = tuple(sum(a*p[j] for a,p in zip(weights,base))/sum(weights)
                          for j in (0,1))
            raw = [(*p,0) for p in base]+[(*point,height)]
            volume_C = F(20,3)*area(base)*height
            volume_Bpolar = F(40,3)/volume_C
        if i < 12:
            generic_w,generic_x = test_solid(raw,w)
            assert generic_x == x
        small = hull([tuple((1-1/height)*a+b/height for a,b in zip(p,point)) for p in base])
        assert hollow2(small)
        assert volume_C*volume_Bpolar >= F(32,3)
        assert volume_C <= 8*height**3 and w**3*volume_Bpolar <= 8
        assert x**3 <= 6 and w < R
        sec = w*w*area(dual)/4
        assert sec<=1 and (w-x)**2*area(polar2(hull(differences(small))))/4 == sec
        if 1 <= x < 2:
            assert w**3*volume_Bpolar/8 <= 1-(2-x)*(1-sec)
        assert s <= 1 or 3*(s-1)**2 <= 4
    print(f"{count} random rational 3D prisms and pyramids passed",flush=True)


def tetra_neighborhood(count):
    # Rational inner approximations to the published example. Accept each
    # sample only after independently enumerating its interior lattice points.
    big = fcc_tetra(F(14142,10000))
    hits = 0
    for _ in range(count):
        weights = []
        for j in range(4):
            row = [F(rng.randrange(2,70),1000) for _ in range(3)]
            row.insert(j,1-sum(row))
            weights.append(row)
        K = contract(big,weights)
        w,x = test_solid(K)
        hits += 1<x<2
    assert hits == count
    print(f"{count} independently perturbed tetrahedra exercised the two-layer case",flush=True)


if __name__ == "__main__":
    negative_controls()
    named_shapes()
    planar_suite(2400)
    random_solids(2048)
    tetra_neighborhood(64)
    print("All exact geometric tests and four certificate corruption controls passed.")
