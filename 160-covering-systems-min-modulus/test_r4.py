"""Independent integer and Fraction checks for the R4 certificate."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import subprocess

from test_r3 import A, S, chain_upper, hinge

ROOT = Path(__file__).resolve().parent


def divisors(n):
    from math import isqrt
    small = [d for d in range(1, isqrt(n) + 1) if n % d == 0]
    return small + [n // d for d in small if d * d != n]


def load(divs, q, k):
    value = F()
    for d in divs:
        power = q
        while d * power < k:
            power *= q
        value += F(q, power * (q - 1))
    return value


def check_r4(binary):
    rows = defaultdict(list)
    for line in subprocess.check_output([binary, "--r4-fixtures"], cwd=ROOT, text=True).splitlines():
        key, *v = line.split()
        rows[key].append(tuple(map(int, v)))
    assert set(rows) == {"jets", "extend", "floor", "wide", "profilechain", "triple", "corelayers", "twobands"}
    for n, e, f, q, r, lo, hi, *incs in rows["jets"]:
        # Form all divisors explicitly. The virtual column r^v is independent.
        ds = divisors(n * 29**e * 31**f)
        z = load(ds, q, 13278)
        assert lo == int(S * min(1, z))
        assert hi == -int((-S * min(1, z)) // 1)
        old = hinge(z, F(17, 100))
        for v, observed in enumerate(incs, 1):
            z += load([d * r**v for d in ds], q, 13278)
            val = hinge(z, F(17, 100))
            assert observed == int(A * (val - old))
            old = val
    for v, h, start, observed in rows["extend"]:
        assert observed == min(2**62, v * h // start)
    masks = defaultdict(list)
    for p, r, s, t, miss, hit in rows["triple"]:
        masks[p].append((tuple(v for v in (r,s,t) if v), miss, hit))
    nxt, later = [()], 503
    for p in sorted(masks, reverse=True):
        records = masks[p]
        possible = sorted(r for r in masks if r < p and r <= 13277 // p)
        assert {xs for xs,_,_ in records} == {
            xs for length in range(4) for xs in combinations(possible, length)
        }
        for xs, miss, hit in records:
            for extended, index in ((xs,miss), (xs+(p,),hit)):
                dest = tuple(r for r in extended if r <= 13277 // later)
                if len(dest) > 3:
                    assert index == -1
                else:
                    assert index >= 0 and nxt[index] == dest
        nxt, later = [xs for xs,_,_ in records], p
    bounds = {}
    for n, tau, width, observed in rows["profilechain"]:
        if n not in bounds:
            bounds[n] = chain_upper(n,tau)
        assert 0 < F(observed,A) <= bounds[n]
    # At the two-prime root, evaluate the complete affine tail of the last hinge.
    for a, observed in rows["floor"]:
        p,q,k = 29,31,1200
        delta = F(a,10000)
        c = 1/(1-delta)
        old = load([1],p,k)
        kap = 1/(1-min(old,delta))
        def value(e):
            return hinge(load([p**i for i in range(e+1)],q,k),delta)
        b = sum((value(e)-value(e-1))/p**e for e in range(1,9))
        tail = value(9)-value(8)
        assert value(10)-value(9) == tail == c/(q-1)
        b += tail/(p**8*(p-1))
        actual = value(0)+max(hinge(old,delta)+kap*b,c*(old-delta)+c*b)
        assert 0 <= F(observed,S) <= actual
    for p,n,q,observed in rows["corelayers"]:
        # For w=2 the worst allowed old rough prime in every excluded column is 29.
        # Enumerate both histories and all four virtual columns directly.
        kernels = []
        for active in (False,True):
            ds = divisors(n) + ([d*29 for d in divisors(n)] if active else [])
            z = load(ds,q,13278)
            last = hinge(z,F(6,100))
            steps = []
            for v in range(1,5):
                z += load([d*p**v for d in ds],q,13278)
                val = hinge(z,F(6,100))
                steps.append(val-last)
                last = val
            kernels.append(steps)
        steps = [int(S*(a+b)/2) for a,b in zip(*kernels)]
        exact = sum(F(steps[e-1],p**e) for e in range(1,4))+F(steps[3],p**3*(p-1))
        assert observed == int(exact)
    def exponent_mass(q,c,e):
        return 1-c/q if not e else c*(q-1)/q**(e+1)
    c1,c2=F(10,9),F(50,27)
    mean=(1+c1/502)*(1+c2/508)
    for cut,observed in rows["twobands"]:
        h=1
        while h**32<2**cut:
            h+=1
        small=sum((e+1)*(v+1)*exponent_mass(503,c1,e)*exponent_mass(509,c2,v)
                  for e in range(h) for v in range(h) if (e+1)*(v+1)<h)
        assert F(observed,S)>=mean-small
    for a, observed in rows["wide"]:
        h,p = 2**30,100000007
        exact = F(S//100,h) * hinge(F(h,p-1),F(a,10000))
        assert observed == -((-exact.numerator)//exact.denominator)
    # Interpolate two valid upper bounds on expectations on the same law.
    for first,cost,joint,rough,t in product(range(4),range(4),range(4),range(4),(F(0),F(1,5),F(3,5))):
        x = first+cost-joint
        y = cost-rough
        assert (1-t)*x+t*y == x-t*(first-joint+rough)
    # Normalized universal sources increase with height for all three layers.
    for q,r,old,mix,delta in product((29,31,101),(1,2,3),(0,1,7,30),(0,1,3),(F(0),F(1,5),F(1,2))):
        prev = 0
        for h in range(1,65):
            b = F(h,q-1)
            raw = max(0,min(b-(mix if r==1 else 0), (r+1)*b-min(b,old)-mix-delta))
            assert raw/h >= prev
            prev = raw/h
    return len(rows["triple"]), len(rows["jets"]), len(rows["profilechain"])


if __name__ == "__main__":
    import sys
    if len(sys.argv) == 2:
        print("R4 exact checks", check_r4(Path(sys.argv[1]).resolve()))
    else:
        subprocess.run([sys.executable,"-B",str(ROOT/"verify_r4.py"),"--tests-only"],check=True,cwd=ROOT)
