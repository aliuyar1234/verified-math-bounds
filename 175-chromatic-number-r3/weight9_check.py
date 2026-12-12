#!/usr/bin/env python3
"""Rational three-site estimates for every normalized cost pattern on nine sites."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import lcm
from pathlib import Path
import sys
import json

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import partition_check as cells
from weight8_check import gram,harmonics,provable,must


def natural_vector(x,n):
    return type(x) is list and len(x)==n and all(type(v) is int for v in x)


def validate(O):
    d,g,L,H,C,T,W,t=(O[k] for k in ('den','g','L','H','C','T','W','t'))
    must(type(d) is int and d>0 and type(t) is int and t>0,'scale')
    must(len(W)==9 and all(natural_vector(r,9) and min(r)>=0 for r in W)
         and all(W[i][i]==0 for i in range(9)) and W==list(map(list,zip(*W))),'weights')
    must(natural_vector(L,len(L)) and len(L)==len(H) and all(1<=l<=4 for l in L),'degrees')
    must(len(C)==9 and all(len(r)==len(H) for r in C),'root blocks')
    for r in C:
        for B in r:
            gram(B,8)
    must(natural_vector(g,len(g)) and g==sorted(set(g)) and g[-1]==2600
         and g[0]>=0 and 1000 in g,'knots')
    for B in H:
        gram(B,len(g))
    must(len(T)==84,'triangle count')
    k=1+len(L)+(len(g) if g[0]==0 else 0)
    totals={e:[0]*k for e in cells.EDGES}
    for v,z in zip(combinations(range(9),3),T):
        must(len(z)==4 and type(z[0]) is int and
             all(natural_vector(r,k) and r[0]>=0 for r in z[1:]),'triangle fields')
        for i,row in enumerate(z[1:]):
            q=totals[v[:i]+v[i+1:]]
            for j,h in enumerate(row):
                q[j]+=h
    for (i,j),q in totals.items():
        must(q[0]<=7*d*W[i][j] and min(q[1:])>=0,'two-site balances')
    value=Q(sum(z[0] for z in T),7*d)
    missing=[i for i in range(9) if sum(W[i])==5]
    exception=t==1 and len(missing)==4 and all(W[i][j]==int(i not in missing or j not in missing)
                                               for i,j in cells.EDGES)
    target=Q(61,100) if exception else Q(t)
    must(value>=target,'normalized target')
    if g[0]==0:
        # Under the counterassumption every side is < 5/2. For each
        # hypothetical long edge there are at least four paid two-edge paths.
        must(target<=1 and all(sum(min(W[i][v],W[j][v]) for v in range(9))>=4
                               for i,j in cells.EDGES),'short side criterion')
        must(g[-2]<2500,'short side grid')
    return (cells.canonical(W),t),value


def local(O,tri,z):
    # Collect coefficients, multiplying the local inequality by 14*d^2.
    # A vertex row specifies the opposite side and the angle at this vertex.
    d,C,L=O['den'],O['C'],O['L']
    def pos(i,j):
        return j-int(j>i)
    parts=[]
    for i,side in enumerate(z[1:]):
        x,y,v=tri[i:]+tri[:i]
        diag=[];cross=[]
        for h in range(len(L)):
            diag.append(14*side[h+1]+C[y][h][pos(y,v)][pos(y,v)]+C[v][h][pos(v,y)][pos(v,y)])
            cross.append(14*C[x][h][pos(x,y)][pos(x,v)])
        hats=tuple(14*d*t for t in side[1+len(L):])
        parts.append((14*d*side[0],tuple(diag),tuple(cross),hats))
    return 14*d*z[0],tuple(sorted(parts))


def make_pieces(O):
    H,L,g=O['H'],O['L'],O['g']
    n=len(g)
    J=lcm(*(b-a for a,b in zip(g,g[1:])))
    unit=128*12*J**2
    short=g[0]==0
    grid=([0]+g+[5200]) if not short else (g[:-1]+[2500])
    def at(j):return j if short else j-1
    @lru_cache(maxsize=None)
    def basis(j):
        k=at(j)
        if k<0 or k>=n-1:
            return ()
        a,b=g[k:k+2]
        sc=J//(b-a)
        return ((k,b*sc,-sc),(k+1,-a*sc,sc))
    @lru_cache(maxsize=None)
    def form(j,k,l):
        a,b,c,d=0,0,0,0
        for u,p,q in basis(j):
            for v,s,t in basis(k):
                w=H[l][u][v]
                a+=p*s*w;b+=q*s*w;c+=p*t*w;d+=q*t*w
        return (a,b,c,d)
    @lru_cache(maxsize=None)
    def mono(j,diag,hats):
        a,b,c=0,0,0
        for h,v in enumerate(diag):
            x,y,z,t=form(j,j,h)
            a+=v*x;b+=v*(y+z);c+=v*t
        if hats:
            for u,p,q in basis(j):
                a+=J*hats[u]*p;b+=J*hats[u]*q
        return a,b,c
    def direct(rec,box,idx):
        # Independent check before changing polynomial basis.
        X=[(a+b)//2 for a,b in box]
        def h(i):
            k=at(idx[i])
            if k<0 or k>=n-1:
                return ()
            a,b=g[k:k+2]
            x=Q(X[i]-a,b-a)
            return ((k,1-x),(k+1,x))
        hats=list(map(h,range(3)))
        def dot(i,j,m):
            return sum((p*q*H[m][k][t] for k,p in hats[i] for t,q in hats[j]),Q(0))
        v=-rec[0]
        for i,(cost,diag,cross,weight) in enumerate(rec[1]):
            u,w=i-1,i-2
            a,b,c=X[u],X[w],X[i]
            v+=cost*(Q(7,12) if c<=1000 else Q(-3,4))*(Q(1000,c)-1)
            x=Q(a*a+b*b-c*c,2*a*b)
            p=[Q(1),x]
            for m in range(1,4):
                p.append(((2*m+1)*x*p[m]-m*p[m-1])/(m+1))
            for k,l in enumerate(L):
                v-=diag[k]*dot(i,i,k)+cross[k]*p[l]*dot(u,w,k)
            if weight:
                v-=sum(weight[j]*q for j,q in hats[i])
        return v*unit*(X[0]*X[1]*X[2])**4
    def poly(rec,idx,box):
        const,parts=rec
        P=Counter()
        key=(4,4,4)
        P[key]=-const*unit
        for i,(cost,diag,cross,weight) in enumerate(parts):
            z=cost*(7 if box[i][1]<=1000 else -9)*128*J**2
            m=list(key);m[i]=3
            P[tuple(m)]+=z*1000
            P[key]-=z
            for r,u in enumerate(mono(idx[i],diag,weight)):
                m[i]=4+r
                P[tuple(m)]-=128*12*u
            a,b=i-1,i-2
            for h,(l,w) in enumerate(zip(L,cross)):
                if not w:
                    continue
                A=form(idx[a],idx[b],h)
                for k,v in enumerate(A):
                    if v:
                        z=12*v*w
                        for term,q in harmonics(i,l):
                            j=list(term);j[a]+=k%2;j[b]+=k//2
                            P[tuple(j)]-=z*q
        return {k:z for k,z in P.items() if z}
    return grid,poly,direct


def verify_one(O,trace=False):
    key,value=validate(O)
    types=set(local(O,t,v) for t,v in zip(combinations(range(9),3),O['T']))
    grid,poly,direct=make_pieces(O)
    boxes=0;leaves=0
    for step,z in enumerate(sorted(types)):
        for idx in product(range(len(grid)-1),repeat=3):
            if any(z[1][k-1]==z[1][k] and idx[k-1]>idx[k] for k in (1,2)):
                continue
            box=tuple((grid[i],grid[i+1]) for i in idx)
            if any(box[k][0]>box[k-1][1]+box[k-2][1] for k in range(3)):
                continue
            if grid[-1]==2500:
                # A positive local cost implies an original edge weight >=1.
                # A violating drawing in the two short-grid cases costs <1.
                if any(z[1][k][0]>0 and box[k][1]<=250 for k in range(3)):
                    continue
            P=poly(z,idx,box)
            boxes+=1
            if (boxes%59==0 or all(a<=1000<=b for a,b in box)):
                X=[(a+b)//2 for a,b in box]
                want=direct(z,box,idx)
                got=sum(v*X[0]**i*X[1]**j*X[2]**k for (i,j,k),v in P.items())
                must(got==want,'rational point comparison')
            try:
                leaves+=provable(P,box) if P else 1
            except ArithmeticError as error:
                raise ArithmeticError(('triangle',step,'type',z,'box',box,error)) from error
        if trace:print(step+1,'of',len(types),boxes,leaves,flush=True)
    return key,value,len(types),boxes,leaves


def small(key):
    # Reuse the previously verified lower bounds at orders seven and eight.
    E=key[0];t=key[1]
    W=[[0]*9 for _ in range(9)]
    for (i,j),v in zip(cells.EDGES,E):
        W[i][j]=W[j][i]=v
    s=[i for i in range(9) if any(W[i])]
    if len(s)==7 and t==1 and all(W[i][j]==1 for i,j in combinations(s,2)):
        return True
    if len(s)!=8:
        return False
    if t==2:
        return all(W[i][j]==1 for i,j in combinations(s,2))
    if t==3:
        return any(all(W[i][j]==2-int(i in q and j in q) for i,j in combinations(s,2))
                   for q in combinations(s,3))
    return False


def verify(path=HERE/'weight9.json'):
    keys=cells.enumerate_weights()
    goal={k for k in keys if not small(k)}
    must(len(goal)==15,'geometric cases')
    n=bc=lc=0
    for i,O in enumerate(json.loads(Path(path).read_text())):
        key,value,a,b,c=verify_one(O)
        must(key in goal,'normalized weight pattern')
        goal.remove(key)
        n+=a;bc+=b;lc+=c
        print('Nine-site case',i,'bound',value,'triangle types',a,'boxes',b,flush=True)
    must(not goal,'missing geometry')
    # Choice II from WEIGHTED.md. The last three pairs have costs
    # a_1,a_2,a_3 and the final assignment may need two extra edges.
    for i in range(3):
        m=15-2*i
        floor=(m*(m-1)*Q(1979,10000)-m*Q(92555,100000))/2
        must(floor>=(7-i)+2*(1-Q(61,100)),'greedy surplus')
    print('Nine-site energy:',n,'triangle types,',bc,'boxes,',lc,'pieces.',flush=True)


if __name__=='__main__':
    if len(sys.argv)>1:
        for p in sys.argv[1:]:
            O=json.loads(Path(p).read_text())
            print(p,verify_one(O,True)[1:],flush=True)
    else:
        verify()

