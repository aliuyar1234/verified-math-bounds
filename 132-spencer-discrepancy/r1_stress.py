"""Adversarial finite checks for the auxiliary statements in R1_PROOF.md."""
import sys
sys.dont_write_bytecode = True

from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import comb
from random import Random

import r1_cert as cert

rng = Random(132)
check = cert.check
dot = lambda a, b: sum(x*y for x, y in zip(a, b))


def hadamard(n):
    return [tuple(1 - 2*((i & j).bit_count() % 2) for j in range(n)) for i in range(n)]


def hamming():
    negative = [(), (4,5,6,7), (3,5,6), (3,4,7), (2,5,7), (2,4,6), (2,3,6,7), (2,3,4,5)]
    return [tuple(-1 if j in s else 1 for j in range(1,8)) + (0,) for s in negative]


def log_interval(x):
    # Positive x >= 1. Reduce to [1,2], then use the atanh series.
    def near(y):
        t = (y-1)/(y+1)
        low = 2*sum(t**(2*i+1)/(2*i+1) for i in range(18))
        return low, low + 2*t**37/(37*(1-t*t))
    x = Q(x)
    check(x >= 1, "log range")
    k = (x.numerator // x.denominator).bit_length()-1
    a,b = near(x/2**k)
    c,d = near(Q(2))
    return a+k*c, b+k*d


def weights(z):
    # Upper and lower enclosures for b and w. Include both sides at a knot.
    a, knots, pieces, (u, _, p) = cert.profile()
    if z < a:
        lo, hi = log_interval(a/z)
        return z*(cert.SLOPE+lo/cert.V), z*(cert.SLOPE+hi/cert.V), cert.V*z, cert.V*z
    if z > u:
        l,h = cert.sqrt_bounds(z/u)
        return cert.B, cert.B, 2*z*l/p, 2*z*h/p
    i = bisect_right(knots,z)-1
    f,s = cert.polynomial(z)
    b = 2*z*s-f
    w = a/pieces[i][3]
    if z == knots[i]:
        w = max(w, a/pieces[i-1][3] if i else cert.V*a)
    if z == u:
        w = max(w, 2*u/p)
    return b,b,w,w


def positive_definite(mat):
    # Rational LDL via Schur complements; a nonpositive pivot excludes PD.
    a = [list(row) for row in mat]
    for i in range(len(a)):
        if a[i][i] <= 0:
            return False
        for j in range(i+1,len(a)):
            factor = a[j][i]/a[i][i]
            for k in range(i+1,len(a)):
                a[j][k] -= factor*a[i][k]
    return True


def perpendicular_basis(x):
    i = next((i for i,v in enumerate(x) if v), len(x)-1)
    basis = []
    for j in range(len(x)):
        if j != i:
            v = [Q(0)]*len(x)
            v[j] = Q(1)
            v[i] = -Q(x[j], x[i]) if x[i] else Q(0)
            basis.append(v)
    return basis


def spectral():
    trials = 0
    for k in (3,4,5,8):
        matrices = [hadamard(8)[:k], hamming()[:k],
                    [tuple([1]*k)]*k,
                    [tuple(int(i==j) for j in range(k)) for i in range(k)],
                    [tuple(Q(rng.randrange(-4,5),4) for _ in range(k)) for _ in range(k)]]
        for rows in matrices:
            rows = [r[:k] for r in rows]
            signed = rows + [tuple(-v for v in r) for r in rows]
            for extreme in (0,1,2,3):
                x = [rng.randrange(-3,4) for _ in range(k)] if extreme else [0]*k
                basis = perpendicular_basis(x)
                gram = [[dot(i,j) for j in basis] for i in basis]
                d = k-1-Q(extreme,11)
                raw = ([1]*(2*k) if extreme==0 else
                       [10**5 if i<extreme else rng.randrange(1,5) for i in range(2*k)])
                masses = [d*a/sum(raw) for a in raw]
                bounds = [weights(z) for z in masses]
                # Round the upper weights up, charges down. The extra budget
                # accounts explicitly for these enclosures in operator norm.
                unit = 2**40
                w = [Q(-(-v[3]*unit//1),unit) for v in bounds]
                b = sum(Q(v[0]*unit//1,unit) for v in bounds)
                err_w = k*sum(t-s[2] for t,s in zip(w,bounds))
                err_b = sum(s[1] for s in bounds)-b
                projected = [[dot(r,e) for e in basis] for r in signed]
                m = [[sum(wi*r[i]*r[j] for wi,r in zip(w,projected))
                      for j in range(k-1)] for i in range(k-1)]
                for limit in (k*cert.V, (b+err_b)*k/(k-1), b+err_b+cert.V):
                    test = [[m[i][j]-(limit+err_w)*gram[i][j] for j in range(k-1)]
                            for i in range(k-1)]
                    check(not positive_definite(test), "low eigenvalue on tilted face")
                trials += 1
    return trials


def quadratic_drift():
    # Engineering the initial logits from masses gives an exact optimizer.
    # Re-solve the perturbed KKT equations inside their quadratic cells.
    a, knots, pieces, _ = cert.profile()
    root = Q(3,2)
    d = root**2
    raw = [5,7,9,11,13,16,19,23]
    z = [d*i/sum(raw) for i in raw]
    cells = [bisect_right(knots,v)-1 for v in z]
    values, slopes = zip(*(cert.polynomial(v) for v in z))
    row_w = [a/pieces[i][3] for i in cells]
    y = [-root*p for p in slopes]
    base = sum(v*t/d+f/root for v,t,f in zip(z,y,values))
    b = sum(2*v*p-f for v,p,f in zip(z,slopes,values))
    perturbations = [(1,)*8, (1,-1,1,-1,-1,1,-1,1),
                     (Q(1,3),0,1,-1,Q(-1,3),0,-1,1)]
    for r in perturbations:
        grad = dot(z,r)/d
        curv = (dot(row_w,[v*v for v in r])-dot(row_w,r)**2/sum(row_w))/root**3
        check(0 <= curv <= dot(row_w,[v*v for v in r])/root**3, "rank-one Hessian correction")
        if len(set(r)) == 1:
            check(curv == 0, "translation invariance")
        for moving in (False,True):
            for t in (Q(1,2**24), Q(1,2**30)):
                h = 2*root*t/(1+t*t)
                rp = root*(1-t*t)/(1+t*t) if moving else root
                dp = rp**2
                check(not moving or dp==d-h*h, "tangent energy")
                vals = []
                for sign in (-1,1):
                    yp = [v+sign*h*s for v,s in zip(y,r)]
                    g = [y1+rp*s for y1,s in zip(yp,slopes)]
                    lam = (dot(row_w,g)-(dp-d)*rp)/sum(row_w)
                    zp = [v+w*(u-lam)/rp for v,w,u in zip(z,row_w,g)]
                    check(sum(zp)==dp and all(bisect_right(knots,v)-1==i
                          for v,i in zip(zp,cells)), "exact perturbed optimizer")
                    value = sum(v*t1/dp + cert.polynomial(v)[0]/rp for v,t1 in zip(zp,yp))
                    vals.append(value)
                    if not moving:
                        check(value==base+sign*h*grad+h*h*curv/2, "exact fixed-scale drift")
                expected = curv-(b/root**3 if moving else 0)
                check(abs((sum(vals)-2*base)/h**2-expected) <= 100*h*h,
                      "moving-scale symmetric difference")
    return len(perturbations)*4


def row_counts():
    cases = 0
    for n in range(1,9):
        for row in combinations_with_replacement((0,1,2,3),n):
            hist = Counter(sum(a*s for a,s in zip(row,x)) for x in product((-1,1), repeat=n))
            for cutoff in range(3*n+1):
                size = sum(v for s,v in hist.items() if s>cutoff)
                check(size <= cert.diameter_volume(n,n-cutoff//3-1), "real-weight row count")
                cases += 1
        # The diametric counts are attained by all-one or one-zero rows.
        for diam in range(n):
            zero = diam%2
            row = (1,)*(n-zero)+(0,)*zero
            size = sum(dot(row,x)>n-diam-1 for x in product((-1,1),repeat=n))
            check(size == cert.diameter_volume(n,diam), "sharp parity case")
    return cases


def signings():
    def histogram(rows):
        return Counter(max(abs(dot(row,x)) for row in rows)
                       for x in product((-1,1),repeat=len(rows)))
    check(histogram(hamming())=={5:224,7:32}, "Hamming certificate")
    for n in (1,2,4,8):
        h = hadamard(n)
        check(all(dot(r,s)==n*(i==j) for i,r in enumerate(h) for j,s in enumerate(h)),
              "independent Gaussian rows")
        check(min(histogram(h))**2 <= cert.ALL_N**2*n, "Hadamard signing")
    # All ternary 3x3 matrices modulo row signs and row permutations.
    types = sorted({min(r,tuple(-v for v in r)) for r in product((-1,0,1),repeat=3)})
    triples = list(combinations_with_replacement(types,3))
    for matrix in triples:
        check(min(histogram(matrix))**2 <= 3*cert.ALL_N**2, "small ternary matrices")
    for n in (4,6,8,10):
        for _ in range(8):
            rows = [[rng.randrange(-7,8) for _ in range(n)] for _ in range(n)]
            rows[0] = rows[1][:]
            rows[-1] = [7]+[0]*(n-1)
            check(min(histogram(rows))**2 <= 49*n*cert.ALL_N**2, "mixed rational rows")
    return len(triples)


def comparisons_and_rounding():
    for k in (32,128,512):
        exact = Q(sum(2*k-j+1 for j in range(k//2,k)), k//2)
        # Exact integral after multiplying by (2k)^(3/2).
        check(exact**2 > Q(k*k,2), "PV uniform-support ray at q=1/2")
    n=1024
    tail = Q(2*sum(comb(n,j) for j in range((n-64)//2)),2**n)
    check(Q(1,32) < tail < Q(1,4), "quantized Rademacher tail at two")
    for x in product((Q(0), Q(1,4), Q(1,2), Q(3,4), Q(1)),repeat=5):
        d = sum(1-v*v for v in x)
        actual = sum(1-v for v in x)
        m = d//1
        check((m+1-actual)>=0 and (m+1-actual)**2>=1-(d-m), "nearest-vertex cost")


def main():
    cert.verify_profile()
    print("PASS spectral frames and mass patterns:", spectral())
    print("PASS exact-KKT potential drift cases:", quadratic_drift())
    print("PASS row/threshold counts:", row_counts())
    print("PASS ternary matrix representatives:", signings())
    comparisons_and_rounding()
    cert.comparisons()
    print("PASS Gaussian, entropy, PV and nearest-rounding probes.")


if __name__ == "__main__":
    main()
