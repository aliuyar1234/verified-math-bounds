#!/usr/bin/env python3
"""Exact certificates for Track 151. Run with python3 verify_r1.py."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def optimal_scale(a, b):
    return 3 * b / (2 * a)


def cubic(a, b):
    return 4 * a**3 / (27 * b**2)


def sample(a, b, p):
    check(0 < p <= 1, "invalid retention probability")
    return a / p**2, b / p**3


def peel_at_seven(a, b):
    # Optimize the incoming line at density 7 with a fixed sampling probability.
    p = optimal_scale(a, b) / 7
    slope, intercept = sample(a, b, p)
    check(slope <= 6, "wrong sign when replacing residual edges by 7n")
    outgoing_b = (6 - slope) * 7 + intercept
    check(outgoing_b == 42 - 343 * cubic(a, b), "anchor identity")
    return F(6), outgoing_b


def integer_improvement(a, b, t):
    check(a.denominator == 1 and a > 0, "integer slope required")
    r = b % 1
    check(0 < r < 1 and 0 < t < 1, "invalid lattice or probability")
    # On g in r+Z, the secant L(g)=r*g+r*(1-r) lies below max(0,g).
    # At the two nearest lattice points equality holds. Farther away,
    # the slack increases by r per negative step or 1-r per positive step.
    for g in (r - 1, r):
        check(max(F(0), g) == r*g + r*(1-r), "lattice support")
    for k in range(5):
        # Probability that at least one of k marked endpoints is deleted.
        hit = 1 - (1-t)**k
        check(hit >= k*t - comb(k, 2)*t*t, "crossing double-count bound")
        check(comb(k, 2) <= 6, "number of crossing endpoint pairs")
    for k in range(3):
        check(1-(1-t)**k <= k*t, "edge-removal union bound")
    den = 1 - 4*r*t + 6*t*t
    check(den > 0, "positive divisor")
    return a*(1-2*r*t)/den, (b-r*t*(b+1-r))/den


def headline():
    a5, b5 = F(5), F(203, 9)
    old = cubic(F(6), b5+7)
    check(old == F(648, 17689), "published baseline")
    check(cubic(a5, b5) == F(1500, 41209), "Bungener--Kaufmann baseline")
    p = optimal_scale(a5, b5)/7
    check(p == F(29, 30), "fixed inner sample")
    check(sample(a5, b5, p) == (F(4500, 841), F(21000, 841)), "inner affine bound")
    a6, b6 = peel_at_seven(a5, b5)
    check(b6 == F(24822, 841), "six-crossing charge")
    clean = cubic(a6, b6)
    check(clean == F(5658248, 154032921) and clean > old, "two-stage improvement")
    check(optimal_scale(a6, b6) == F(12411, 1682), "two-stage threshold")

    # New weighted two-plane inequality and BK's packed configurations.
    check(F(35,2)+(5-F(25,6))*6 == F(45,2), "improved five-slope intercept")
    improved5 = F(45,2)
    a6, b6 = peel_at_seven(a5, improved5)
    main = cubic(a6, b6)
    check(optimal_scale(a5, improved5)/7 == F(27,28), "improved inner sample")
    check(cubic(a5, improved5) == F(80,2187), "improved slope-five cubic")
    check(b6 == F(64414,2187), "improved six-slope intercept")
    check(main == F(38263752,1037290849), "structural plus sampling theorem")
    check(F("27.10896") < 1/main < F("27.10898"), "structural reciprocal interval")
    check(optimal_scale(a6,b6) == F(32207,4374), "structural threshold")
    a, b = integer_improvement(a5, improved5, F(1,474))
    a6, b6 = peel_at_seven(a,b)
    a,b = integer_improvement(a6, b6, F(1,642))
    exact = cubic(a,b)
    q = optimal_scale(a,b)
    advertised = F(10000,271081)
    check(exact > advertised > main > clean > old, "headline ordering")
    check(q == F(728329169908341,98846111724976), "final threshold")
    check(q < F(7369,1000) < F(133,18) < F(739,100), "threshold ordering")
    check(F('27.108070') < 1/exact < F('27.108071'), "reciprocal interval")
    check(F('0.69') < 100*(advertised/old-1) < F('0.71'), "relative improvement")
    for n in range(3):
        check(5 * comb(n,2) - improved5*n <= 0, "source line on small samples")
    print("Black-box two-stage constant:", clean, "threshold:", F(12411,1682))
    print("Weighted two-plane plus sampling constant:", main, "threshold:", F(32207,4374))
    print("Strengthened constant:", exact)
    print("Strengthened threshold:", q)
    print("Readable theorem: c =", advertised, "for m/n >= 7369/1000")
    print("Strict gain over GD 2026:", advertised-old)


def budgets(a, w):
    """All scalar case families of BFKP v3, Section 4 and Appendix A.

    Variables are charge a per incidence and wedge payment w. Side payment
    s=a-w covers the remaining demand. Each row is a sufficient inequality
    with nonnegative left side. Dominated integer ranges are reduced at
    their monotone endpoints. Structural case exclusions are paper inputs.
    """
    s = a-w
    rows = {
        "incidence nonnegative": a, "incidence at most one": 1-a,
        "wedge nonnegative": w, "side nonnegative": s,
        "two side payments at most one wedge payment": w-2*s,
        "Q10 generic pentagon (x=0,y=5)": 1-5*w,
        "Q10 generic y>=5 length increment": 1-w,
        "Q10 generic original-vertex increment": 1-a,
        "Q10 ordinary 3-triangle": 2-3*a,
        "Q10 generic quadrilateral x>=2": 2-4*w-2*a,
        "Q8-9 1-triangle wedge plus side": w+s-a,
        "Q10 2-triangle, four side receivers": 1-4*s-2*a,
        "Q10 0-quadrilateral": F(0),
        "Q10 1-quadrilateral": 1-2*w-2*s-a,
    }
    # Counted block incidences: initial 8, six corner payments, 2a per
    # removed edge except shared HH edges, which cost a at each paying end.
    def h(count, shared):
        return 8-(6+2*count-shared)*a

    # Lemmas 11-12. For t<=11 the worst case is (11,0). For t=12 and
    # h>=2 the worst case is (12,2). The same row occurs independently.
    rows["H12 eleven edges, none shared"] = h(11, 0)
    rows["H12 twelve edges, two shared"] = h(12, 2)
    rows["H13 added boundary edge"] = h(12, 0)+2*a
    rows["H13 adjacent ordinary 6-hexagon"] = h(12, 0)+(8-6*a)/6
    base = h(12, 0)
    # Appendix A, k = number of charging neighbors of the donor Q face.
    rows["A14 k=1,y=4"] = base + 2-w-3*s-2*a
    rows["A14 k=1,y>=5"] = base + 2*(1-a)
    rows["A14 k>=2,y>=5"] = base + 1+w-a
    rows["A14 k=2,y=4"] = base + (3-2*w-3*a)/2
    for k in (3, 4):
        rows[f"A14 k={k},y=4"] = base + (4-4*a)/k

    # Lemmas 15-16. A triangle with two original vertices has at most
    # three, two or one remaining side payments. A 3-triangle shares
    # its residual among at most three neighbors.
    one = 1-2*a-3*s
    two = 1-2*a-2*s
    triple = 1-2*a-s
    full = (2-3*a)/3
    for name, val in (("weak", one), ("two edges", two), ("three crossings", triple),
                      ("ordinary 3-triangle", full)):
        rows["Q15 nonnegative "+name] = val
    # A fully original triangle has donation >= the weak 2-triangle
    # budget; the other two special 2-triangle budgets dominate it as well.
    for name, val in (("two", two), ("triple", triple), ("full", full)):
        rows["Q15 weak minimum "+name] = val-one
    # One charging side, and two opposite sides, are excluded for twelve
    # edges by Lemma 16. In the two other two-side configurations each
    # Q side pays the strong budget, or the 3-triangle budget instead.
    for donors in product((("strong", triple), ("full", full)), repeat=2):
        names = " ".join(name for name, _ in donors)
        rows["H16 two Q sides "+names] = base + sum(val for _, val in donors)
    for name, val in (("strong", triple), ("full", full)):
        rows["H16 one shared, one Q side "+name] = h(12,1)+val
    rows["H16 three sides, one shared"] = h(12,1)+2*one
    rows["H16 four or more Q sides"] = base+4*one
    rows["H16 three Q sides, one multi-edge donor"] = base+2*one+two
    rows["H16 three Q sides, one full donor"] = base+2*one+full
    rows["H16 three singleton donors, nine interior edges"] = base+3*triple
    return rows


def discharge_lp():
    # Recover exact affine coefficients of every row. The explicit vertex
    # enumeration is a two-variable LP solver with no floating arithmetic.
    origin = budgets(F(0), F(0))
    da = budgets(F(1), F(0))
    dw = budgets(F(0), F(1))
    planes = {name:(v, da[name]-v, dw[name]-v) for name,v in origin.items()}
    distinct = sorted(set(planes.values()))
    vertices = set()
    for (c,i,j), (d,k,l) in combinations(distinct, 2):
        det = i*l-j*k
        if not det:
            continue
        a, w = (j*d-c*l)/det, (c*k-i*d)/det
        if all(z+u*a+v*w >= 0 for z,u,v in distinct):
            vertices.add((a,w))
    a, w = F(2,7), F(1,5)
    slacks = budgets(a, w)
    check(all(v >= 0 for v in slacks.values()), "published primal point")
    check(max(x for x,_ in vertices) == a, "exact LP optimum")
    for name in ("H12 eleven edges, none shared", "H12 twelve edges, two shared",
                 "H13 added boundary edge"):
        c,i,j = planes[name]
        # One nonzero dual multiplier: this row / 28 is 2/7-a.
        check((c/28,i/28,j/28)==(a,-1,0), "dual certificate: "+name)
    check(slacks["H16 three sides, one shared"] == F(2,35), "shared slack")
    check(slacks["H16 three singleton donors, nine interior edges"] == F(16,35),
          "singleton slack")
    check(slacks["H16 three Q sides, one multi-edge donor"] == F(1,35),
          "mixed slack")
    check(slacks["Q10 2-triangle, four side receivers"] == F(3,35),
          "generic 2-triangle donor surplus")
    print("Source-rule LP:", len(planes), "rows; max alpha =", a,
          "at wedge =", w, "and side =", a-w)


def weighted_faces():
    # 3y+x-11 on ordinary faces, with 11 per extra boundary component.
    # A donation uses a 0-edge occurrence. Its amount is <=1.
    third = F(1,3)
    check(3*3-11+3*2*third == 0, "0-triangle")
    check(3*3+1-11+1 == 0, "1-triangle")
    check(all(9+x-11 >= 0 for x in (2,3)), "other triangles")
    check(12-11 >= 0, "relay 0-quadrilateral")
    check(12+1-11-2 == 0, "1-quadrilateral")
    for x in (2,3,4):
        check(12+x-11-(4-x) >= 0, "quadrilateral x>=2")
    check(15-11-4 == 0 and 15-11-5+1 == 0, "pentagon and full pentagon")
    check(15+1-11-5 >= 0, "pentagon x>=1")
    check(2*6-11 >= 0 and 2 > 0, "arbitrary y>=6, affine base and increment")
    check(11-11 == 0 and 3-1 >= 0, "multiple boundary components")
    # Euler: E=m+2X, V=n+X, F=E-V+1+c, sum extra boundary counts=c-1.
    def face_sum(n,m,x,components):
        e, v = m+2*x,n+x
        return 6*e+2*m-11*(e-v+1+components)+11*(components-1)
    for n,m,x,k in [(0,0,0,0),(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]:
        check(face_sum(n,m,x,k)==11*(n-2)-3*m+x, "Euler affine identity")


def gadget_certificate():
    # A model of BK Figure 8. A homeomorphism of each of the two divided
    # quadrilaterals realizes the identical crossing pattern in its disk.
    vertices = {'u':(-3,0),'v':(3,0),'a':(-2,3),'b':(2,3),
                'c':(2,-3),'d':(-2,-3),'w':(F(-1,10),F(1,8))}
    old = ['uv','ub','av','uc','dv']
    star = ['wu','wv','wa','wb','wc']
    def orientation(i,j,k):
        (x,y),(xx,yy),(xxx,yyy) = (vertices[t] for t in (i,j,k))
        return (xx-x)*(yyy-y)-(yy-y)*(xxx-x)
    def cross(e,f):
        if set(e)&set(f):
            return False
        i,j = e
        k,l = f
        signs = (orientation(i,j,k),orientation(i,j,l),orientation(k,l,i),orientation(k,l,j))
        check(all(signs), "gadget model degeneracy")
        return signs[0]*signs[1] < 0 and signs[2]*signs[3] < 0
    check(sum(cross(e,f) for e,f in combinations(old,2)) == 2, "two Xs")
    check([sum(cross(e,f) for f in old) for e in star] == [0,0,1,1,2],
          "four added crossings in BK Figure 8")
    check(max(sum(cross(e,f) for f in old+star) for e in old+star)<=2,
          "gadget remains 2-plane")


def structural_certificate():
    # Verify an affine identity on its coordinate basis, including its
    # constant term. T and P are eliminated via exact identities.
    for index in range(-1,9):
        N,A,B,C,U,H,L,Z,W = [F(i==index) for i in range(9)]
        # Z is slack in B <= C+H+4L+2T. W is unused triangle capacity.
        T = (B-C-H-4*L+Z)/2
        P = (2*N-4*C-4*H-T-W)/3
        M = 5*N+A+B+C
        remaining = 5*N-2*C-U
        cost = 5*A+4*B+9*C+3*U
        final_edges = remaining+L+5*C-P-H
        final_vertex_units = N+C
        # The BK vertex gadget introduces four crossings; the subsequent
        # independent deletions each remove two from a saturated pattern.
        new_bound = cost+3*final_edges-11*final_vertex_units-4*C+2*(P+H)
        target = F(25,6)*M-F(35,2)*N
        check(new_bound-target == F(5,6)*A+H/6+F(7,3)*L+Z/6+W/3,
              "sparse theorem exact nonnegative combination")
    check(F(25,6)-F(7,3)==F(11,6), "sparse small-m comparison")
    check(F(35,2)-F(25,3)==5*F(11,6), "small-m pivot")
    for sides in (5,6):
        edges = F(sides,2) + F(sides*(sides-3),2)
        units = F(sides-2,2)
        check(F(comb(sides,4)) == F(25,6)*edges-F(35,2)*units,
              "filled pentagon/hexagon equality")
    print("Weighted face budgets, Euler identity and sparse-theorem certificate passed.")


def convex_disk_tests():
    # Independent exhaustive falsification test of the boundary version.
    # No enumeration of planar embeddings is assumed in the proof.
    total = 0
    for sides in range(3,9):
        chords = [(i,j) for i,j in combinations(range(sides),2)
                  if 1 < j-i < sides-1]
        conflict = []
        for a,b in chords:
            conflict.append(sum(1<<j for j,(c,d) in enumerate(chords)
                                if a<c<b<d or c<a<d<b))
        pentagrams = []
        for vertices in combinations(range(sides),5):
            diagonals = [tuple(sorted((vertices[i],vertices[(i+2)%5]))) for i in range(5)]
            pentagrams.append(sum(1<<chords.index(e) for e in diagonals))
        def visit(start,mask,count,x):
            nonlocal total
            total += 1
            lhs = 3*count-x-4*sides+11
            if lhs > 0:
                check(lhs <= sum(mask&p == p for p in pentagrams), "convex disk counterexample")
            for j in range(start,len(chords)):
                neighbors = mask&conflict[j]
                if neighbors.bit_count() > 2:
                    continue
                new = mask|(1<<j)
                bits = neighbors
                while bits:
                    bit = bits & -bits
                    if (new&conflict[bit.bit_length()-1]).bit_count() > 2:
                        break
                    bits -= bit
                else:
                    visit(j+1,new,count+1,x+neighbors.bit_count())
        visit(0,0,0,0)
    check(total == 29188, "convex enumeration completeness regression")
    print("Exhaustive labeled convex chord subsets (3 to 8 boundary vertices):", total)


def route_audit():
    # Equality witness for the numerical B-K Section 5 relaxation.
    m5, m4, m3, tail3 = F(0), F(1), F(0), F(1,6)
    pent, hexa, missing, triangles = F(1,2), F(0), F(0), F(1,2)
    check(pent+hexa == F(2,3)-F(4,3)*m3-tail3+missing, "BK Prop. 21")
    check(2 == 4*m3+3*pent+4*hexa+triangles, "BK triangulation")
    check(m4 == m3+hexa+4*missing+2*triangles, "BK Prop. 23")
    cr4 = 5*m5+4*m4+F(13,3)*m3+F(2,3)*tail3+F(10,3)
    check(5+m5+m4+m3 == 6 and cr4 == F(67,9), "BK equation 3")
    check(30-cr4 == F(203,9), "BK five-slope intercept")

    for n in (3, 4):  # linear differences are certified by slope and intercept at n=3
        check(F(31,5)*n-F(92,5) <= 7*(n-2), "5-planar construction")
        check(F(34,5)*n-F(114,5) <= 9*(n-2), "6-planar construction")
    check(6 <= 7 and F(31,5) < 7 and F(34,5)<9, "construction slope checks")
    # Theorem 19 at k=6: no Q-to-H transfers; its maximum block binds.
    a, w = F(2,9), F(1,5)
    s = a-w
    check(8-36*a == 0 and 4*s <= w, "6-plane block and per-side budget")
    check(1-2*w-4*s-a >= 0 and 1-6*s-2*a >= 0, "6-plane exceptional Q faces")

    old = F(648,17689)
    b = F(266,9)
    k7 = cubic(F(7), b+9)
    check(k7 < old, "unrefined seven-slope route")
    c = F(38263752,1037290849)
    check(3*c*F('7.95')**2 < 7 < 3*c*F('7.96')**2, "slope-seven contact interval")
    print("BK normalized equality witness: m4=1, tail3=1/6, pent=triangles=1/2")
    print("Seven-slope constant from published density steps:", k7)


if __name__ == "__main__":
    weighted_faces()
    gadget_certificate()
    structural_certificate()
    convex_disk_tests()
    headline()
    discharge_lp()
    route_audit()
    print("All exact checks passed.")
