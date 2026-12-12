#!/usr/bin/env python3
"""Exact three-point energy checks for the eight-vertex weighted drawing lemma."""
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as Q
from itertools import product, combinations
from math import comb, lcm
from pathlib import Path
import json


def must(b, msg):
    if not b:
        raise ArithmeticError(msg)


def gram(M,n):
    must(len(M)==n and all(len(r)==n for r in M) and
         all(type(x) is int for r in M for x in r), "matrix entries")
    must(M==[list(r) for r in zip(*M)], "symmetry")
    d=1
    while M:
        a=M[0][0]
        must(a>0, "positive leading minor")
        Y=[[a*x-r[0]*y for x,y in zip(r[1:],M[0][1:])] for r in M[1:]]
        must(all(x%d==0 for r in Y for x in r), "Bareiss division")
        M=[[x//d for x in r] for r in Y]
        d=a


# 8 P_l for l = 1,...,4, in ascending powers.
LEGENDRE=((0,8),(-4,0,12),(0,-12,0,20),(3,0,-30,0,35))


@lru_cache(maxsize=None)
def harmonics(vertex, degree):
    # 128 (abc)^4 P_l of the angle at vertex 'vertex'.
    v=vertex
    a,b=v-1,v-2
    terms=Counter()
    for k,W in enumerate(LEGENDRE[degree-1]):
        if not W:
            continue
        for i in range(k+1):
            for j in range(k+1-i):
                h=k-i-j
                idx=[4,4,4]
                idx[a]+=2*i-k
                idx[b]+=2*j-k
                idx[v]+=2*h
                terms[tuple(idx)]+=W*2**(4-k)*comb(k,i)*comb(k-i,j)*(-1)**h
    return tuple(terms.items())


def direct(obj,colors,ends,X):
    # Evaluate separately using linear interpolation, Legendre recurrence and
    # the law of cosines. This is a second test of the polynomial construction.
    g=obj['g']
    d=obj['den']
    def coords(k,label):
        i=ends[k]
        if i==0 or i==len(g):
            return []
        r=i-1+len(g)*label
        delta=Q(X[k]-g[i-1],g[i]-g[i-1])
        return [(r,1-delta),(r+1,delta)]
    result=-obj['a'][sum(colors)]
    for v in range(3):
        i,j=(v+1)%3,(v+2)%3
        c,a,b=X[v],X[i],X[j]
        W=Q(1,2) if colors[i]*colors[j] else 1
        result+=d*W*(Q(7,12) if c<=1000 else -Q(3,4))*(Q(1000,c)-1)
        x=Q(a*a+b*b-c*c,2*a*b)
        y,z=coords(i,colors[j]),coords(j,colors[i])
        last,h=Q(1),x
        for ell,M in enumerate(obj['blocks'][colors[v]],1):
            def form(t,u):
                return sum((p*q*M[k][l] for k,p in t for l,q in u),Q(0))
            result-=form(y,z)*h+(form(y,y)+form(z,z))/12
            last,h=h,((2*ell+1)*x*h-ell*last)/(ell+1)
    J=lcm(*(b-a for a,b in zip(g,g[1:])))
    return result*12*128*J**2*(X[0]*X[1]*X[2])**4


def make_poly(obj,colors,ends):
    # Distances in thousandths. Each side x_v is opposite vertex v.
    knots=obj['g']
    d=obj['den']
    mats=obj['blocks']
    h=len(knots)
    J=lcm(*(b-a for a,b in zip(knots,knots[1:])))
    factor=12*128*J**2
    multi=len(mats)==2
    def hat(idx,t):
        i=ends[idx]
        if i==0 or i==h:
            return []
        a,b=knots[i-1:i+1]
        f=J//(b-a)
        j=i-1+h*t
        return [(j,0,b*f),(j,1,-f),(j+1,0,-a*f),(j+1,1,f)]
    P=Counter()
    start=(4,4,4)
    P[start]-=factor*obj['a'][sum(colors)]
    for v in range(3):
        cost=factor*d//(2 if multi and colors[v-1]==colors[v-2]==1 else 1)
        w=7 if ends[v]<=knots.index(1000) else -9
        power=list(start)
        power[v]-=1
        P[tuple(power)]+=cost*w*1000//12
        P[start]-=cost*w//12
        y,z=v-1,v-2
        fy=hat(y,colors[z])
        fz=hat(z,colors[y])
        for ell,M in enumerate(mats[colors[v]],1):
            # Diagonal terms per ordered pair, spread over six triangles.
            for k,phi in ((y,fy),(z,fz)):
                for (i,u,a),(j,q,b) in product(phi,repeat=2):
                    power=list(start)
                    power[k]+=u+q
                    P[tuple(power)]-=128*M[i][j]*a*b
            # One cross term at the current vertex.
            t=Counter()
            for (i,u,a),(j,q,b) in product(fy,fz):
                t[u,q]+=12*M[i][j]*a*b
            for ex,fac in harmonics(v,ell):
                for (u,q),val in t.items():
                    power=list(ex)
                    power[y]+=u
                    power[z]+=q
                    P[tuple(power)]-=val*fac
    P={i:x for i,x in P.items() if x}
    grid=[0]+knots+[5200]
    X=[(grid[i]+grid[i+1])//2 for i in ends]
    ref=direct(obj,colors,ends,X)
    must(ref==sum(x*X[0]**i*X[1]**j*X[2]**k for (i,j,k),x in P.items()),
         "direct check of polynomial")
    return P


@lru_cache(maxsize=None)
def expansion(a,b,n):
    # A positive common scale times all Bernstein coefficients of x^j.
    scale=lcm(*(comb(n,k) for k in range(n+1)))
    return tuple(tuple(sum(comb(i,k)*comb(j,k)*a**(j-k)*(b-a)**k*(scale//comb(n,k))
                    for k in range(min(i,j)+1)) for i in range(n+1)) for j in range(n+1))


def bernstein(P,box):
    # Sparse-to-dense univariate transformations, one axis at a time.
    deg=tuple(map(max,zip(*P)))
    for k in range(3):
        a,b=box[k]
        powers=expansion(a,b,deg[k])
        records={}
        for idx,w in P.items():
            col=powers[idx[k]]
            key=idx[:k]+idx[k+1:]
            if key not in records:
                records[key]=[w*z for z in col]
            else:
                r=records[key]
                for i,z in enumerate(col): r[i]+=w*z
        P={k0[:k]+(i,)+k0[k:]:w for k0,col in records.items() for i,w in enumerate(col) if w}
    return deg,P


def determinant(A):
    a,b,c=A
    return sum(a[i]*(b[i-2]*c[i-1]-b[i-1]*c[i-2]) for i in range(3))


def simplices(box):
    # All rows are interpreted as normal dot position >= bound.
    planes=[]
    for i,(l,h) in enumerate(box):
        p=tuple(int(i==j) for j in range(3))
        planes.extend([(p,l),(tuple(-a for a in p),-h),
                       (tuple(1-2*a for a in p),0)])
    def at(v,e):
        q,h=e
        return sum(a*b for a,b in zip(q,v))-h
    V=set()
    for B in combinations(planes,3):
        A,b=zip(*B)
        d=determinant(A)
        if not d:
            continue
        coords=[]
        for i in range(3):
            T=[r[:i]+(s,)+r[i+1:] for r,s in B]
            p=determinant(T)
            must(p%d==0,'nonintegral intersection')
            coords.append(p//d)
        if all(at(coords,e)>=0 for e in planes):
            V.add(tuple(coords))
    must(len(V)>=4, ('incomplete polyhedron',box))
    apex=max(sorted(V),key=lambda v:sum(at(v,e)==0 for e in planes))
    for e in planes:
        if at(apex,e)==0:
            continue
        f=[v for v in V if not at(v,e)]
        if len(f)<3:
            continue
        i,j=[a for a in range(3) if a!=next(k for k,t in enumerate(e[0]) if t)]
        f.sort(key=lambda v:(v[i],v[j]))
        def chain(seq):
            h=[]
            for w in seq:
                while len(h)>1:
                    a,b=h[-2:]
                    if (b[i]-a[i])*(w[j]-a[j])>(b[j]-a[j])*(w[i]-a[i]):
                        break
                    h.pop()
                h.append(w)
            return h[:-1]
        cycle=chain(f)+chain(reversed(f))
        for k in range(2,len(cycle)):
            yield (apex,cycle[0],cycle[k-1],cycle[k])


def transform(poly,vertices):
    # Homogeneous power coefficients in the four tetrahedron weights.
    n=max(map(sum,poly))
    P={(n-sum(a),)+a:z for a,z in poly.items()}
    A=[list(map(Q,col)) for col in zip(*[(1,)+v for v in vertices])]
    scale=1
    for k in range(4):
        r=next(i for i in range(k,4) if A[i][k])
        if r!=k:
            A[k],A[r]=A[r],A[k]
            ix=list(range(4))
            ix[k],ix[r]=ix[r],ix[k]
            P={tuple(key[j] for j in ix):z for key,z in P.items()}
        pivot=A[k][k]
        if pivot!=1:
            A[k]=[y/pivot for y in A[k]]
            p,q=pivot.as_integer_ratio()
            scale*=q**n
            mult=[p**j*q**(n-j) for j in range(n+1)]
            P={a:z*mult[a[k]] for a,z in P.items()}
        for i in range(4):
            if k==i or not A[i][k]:
                continue
            t=A[i][k]
            A[i]=[x-t*y for x,y in zip(A[i],A[k])]
            # Inverse of row_i <- row_i - t*row_k.
            p,q=t.as_integer_ratio()
            scale*=q**n
            coeff=[[comb(v,j)*p**j*q**(n-j) for j in range(v+1)] for v in range(n+1)]
            R=defaultdict(int)
            for key,z in P.items():
                a=list(key)
                for w in coeff[key[i]]:
                    R[tuple(a)]+=z*w
                    a[i]-=1
                    a[k]+=1
            P={a:z for a,z in R.items() if z}
    must(A==[[int(i==j) for i in range(4)] for j in range(4)],'matrix reduction')
    # Compare one interior evaluation in both bases.
    x,y,z=[sum(j*b for j,b in enumerate(col,1)) for col in zip(*vertices)]
    left=sum(v*10**(n-i-j-k)*x**i*y**j*z**k for (i,j,k),v in poly.items())
    right=sum(v*2**j*3**k*4**h for (i,j,k,h),v in P.items())
    must(right==left*scale, "homogeneous transformation")
    return P,n


def on_simplex(P,n,V,depth=0):
    if min(P.values())>=0:
        return 1
    must(depth<42,('simplex depth',V))
    for ix,v in P.items():
        if n in ix and v<0:
            raise ArithmeticError(('negative simplex vertex',V[ix.index(n)],1<<depth))
    i,j=max(combinations(range(4),2),key=lambda ij:sum((x-y)**2 for x,y in zip(V[ij[0]],V[ij[1]])))
    count=0
    for target,other in ((i,j),(j,i)):
        W=[tuple(2*x for x in v) for v in V]
        W[target]=tuple(x+y for x,y in zip(V[i],V[j]))
        # Replace variable target by half itself, other by other+target/2.
        Z=defaultdict(int)
        for key,z in P.items():
            a=list(key)
            for h in range(key[other]+1):
                Z[tuple(a)]+=z*comb(key[other],h)<<(n-a[target])
                a[other]-=1
                a[target]+=1
        count+=on_simplex(Z,n,W,depth+1)
    return count


def provable(P,box):
    if any(box[k][0]>box[k-1][1]+box[k-2][1] for k in range(3)):
        return 0
    for k in range(3):
        if box[k][0]==box[k-1][1]+box[k-2][1]:
            x=[u[int(i!=k)] for i,u in enumerate(box)]
            must(sum(t*x[0]**a*x[1]**b*x[2]**c for (a,b,c),t in P.items())>=0,
                 ('single point',x))
            return 1
    deg,B=bernstein(P,box)
    if min(B.values())>=0:return 1
    total=0
    # Check that the exact volumes also add up. The three outside
    # regions x_i > x_j+x_k have disjoint interiors in the positive octant.
    lengths=[b-a for a,b in box]
    expected=6*lengths[0]*lengths[1]*lengths[2]
    for i in range(3):
        start=box[i][1]-box[i-1][0]-box[i-2][0]
        for sub in product((0,1),repeat=3):
            u=start-sum(x*d for x,d in zip(sub,lengths))
            expected-=(-1)**sum(sub)*max(0,u)**3
    volume=0
    for vertices in simplices(box):
        v,*rest=vertices
        volume+=abs(determinant([[x-y for x,y in zip(w,v)] for w in rest]))
        terms,degree=transform(P,vertices)
        total+=on_simplex(terms,degree,vertices)
    must(total>0 and volume==expected>0,'tetrahedron coverage')
    return total


def verify_one(obj,grouped):
    g=obj['g']
    blocks=obj['blocks']
    k=1+int(grouped)
    must(g==[500,810,1000,1280,1620,2110,2600] and len(blocks)==k,'knots')
    must(len(obj['a'])==(4 if grouped else 1) and all(type(z) is int for z in obj['a']), 'constants')
    must(type(obj['den']) is int and obj['den']>0, 'denominator')
    for family in blocks:
        must(len(family)==4,'harmonics')
        for M in family:
            gram(M,k*len(g))
    b=([10,30,15,1] if grouped else [56])
    value=Q(sum(x*y for x,y in zip(b,obj['a'])),6*obj['den'])
    must(value>=(Q(3,2) if grouped else Q(2)), 'energy target')
    knots=[0]+g+[5200]
    count=0
    for t in range(len(obj['a'])):
        colors=(1,)*t+(0,)*(3-t)
        for indices in product(range(len(knots)-1),repeat=3):
            if any(colors[j]==colors[j-1] and indices[j]<indices[j-1] for j in (1,2)):
                continue
            box=[(knots[i],knots[i+1]) for i in indices]
            if any(box[i][0]>box[i-1][1]+box[i-2][1] for i in range(3)):
                continue
            try:
                count+=provable(make_poly(obj,colors,indices),box)
            except ArithmeticError as exc:
                raise ArithmeticError((grouped,colors,indices,box,exc)) from exc
    return count,value


def verify(path=Path(__file__).with_name('weight8.json')):
    x,y=json.loads(Path(path).read_text())
    for i,rec in enumerate((x,y)):
        n,v=verify_one(rec,i)
        print('Eight-site energy, group case',i,'bound',v,'Bernstein boxes',n,flush=True)


if __name__=='__main__':
    import sys
    verify(*sys.argv[1:])
