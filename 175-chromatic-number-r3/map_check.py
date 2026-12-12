#!/usr/bin/env python3
"""Check all finite parts of the forbidden-interval sphere theorem. Stdlib only."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations
from math import comb
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parent


def check(ok,why):
    if not ok:
        raise ArithmeticError(why)


def connected(vertices,neighbors):
    todo=[next(iter(vertices))]
    done=set()
    while todo:
        v=todo.pop()
        if v not in done:
            done.add(v)
            todo.extend(neighbors[v]-done)
    return done==set(vertices)


def pairs(triple):
    return {frozenset(p) for p in combinations(triple,2)}


def cycle(vertices,edges):
    adj={v:set() for v in vertices}
    for a,b in edges:
        adj[a].add(b)
        adj[b].add(a)
    return all(len(n)==2 for n in adj.values()) and connected(vertices,adj)


def incidence(data):
    """Derive and check the possible third colors, their signs and the lift."""
    op=data['opposite']
    check(len(op)==12 and sorted(op)==list(range(12)) and
          all(v!=w and op[w]==v for v,w in enumerate(op)),'lift involution')
    def neg(A):
        return frozenset(op[v] for v in A)
    color=[min(v,w) for v,w in enumerate(op)]
    C=frozenset(color)
    def proj(A):
        return frozenset(color[v] for v in A)
    F=list(map(frozenset,data['faces']))
    check(len(F)==len(set(F))==20 and all(sorted(t)==row and len(t)==3 and
          all(0<=v<12 for v in t) and neg(t) in F and len(proj(t))==3
          for t,row in zip(F,data['faces'])),'twenty triangles')
    P=set(map(proj,F))
    check(len(P)==10 and all(C-t not in P for t in P),'ten triple types')
    adj={t:{u for u in P if len(t&u)==2} for t in P}
    check(connected(P,adj),'type connectivity')
    for t in P:
        actual=adj[t]
        check(len(actual)==3 and {t&u for u in actual}==pairs(t) and
              set.union(*(set(u-t) for u in actual))==C-t,'local bijection')
        # Once the three neighbors of t have been fixed, any neighbor u has
        # only one possible bijection back to the missing labels.
        for u in actual:
            options=[]
            for perm in permutations(C-u):
                cand={u-{a}|{b} for a,b in zip(sorted(u),perm)}
                if t in cand and all(C-v not in actual for v in cand):
                    options.append(cand)
            check(options==[adj[u]],'propagation of the local choice')

    def edge_sign(t,e):
        return (-1)**sorted(t).index(next(iter(t-e)))
    A={(t,s):set() for t in P for s in (-1,1)}
    for t,s in A:
        for u in adj[t]:
            w=-s*edge_sign(t,t&u)*edge_sign(u,t&u)
            A[t,s].add((u,w))
    check(connected(A,A),'orientation lift must have all twenty states')
    # Match the abstract signs to the supplied lift, using only adjacency.
    N={t:{u for u in F if len(t&u)==2} for t in F}
    check(connected(F,N),'lift connected')
    signs={F[0]:1}
    todo=[F[0]]
    while todo:
        t=todo.pop()
        check(len(N[t])==3 and {proj(u) for u in N[t]}==adj[proj(t)],'lifted adjacency')
        for u in N[t]:
            w,=(s for v,s in A[proj(t),signs[t]] if v==proj(u))
            if u not in signs:
                signs[u]=w
                todo.append(u)
            check(signs[u]==w,'consistent orientations')
    check(all(signs[t]==-signs[neg(t)] for t in F),'opposite signs')
    edges=set.union(*(pairs(t) for t in F))
    for v in range(12):
        link={t-{v} for t in F if v in t}
        check(len(link)==5 and cycle(set.union(*map(set,link)),link),'pentagonal link')
    for t in F:
        other=set(range(12))-t-neg(t)
        rest={e for e in edges if e<=other}
        check(len(rest)==6 and cycle(other,rest),'six-cycle of remaining lifts')
    return F,op


def positive(A):
    """Check all leading principal minors by exact Bareiss elimination."""
    check(len(A)==60 and all(len(r)==60 and all(type(x) is int for x in r) for r in A)
          and all(A[i][j]==A[j][i] for i,j in combinations(range(60),2)),'matrix data')
    old=1
    while A:
        v=A[0][0]
        check(v>0,'nonpositive principal minor')
        q=[[divmod(v*a-r[0]*b,old) for a,b in zip(r[1:],A[0][1:])] for r in A[1:]]
        check(not any(y for r in q for x,y in r),'inexact principal minor')
        A=[[x for x,y in r] for r in q]
        old=v


@lru_cache(maxsize=256)
def polynomial_upper(weights,lo,hi,N):
    """Full interval, no sampling. lo and hi are twice the endpoints."""
    a,b,c,d=weights
    # Power coefficients of a P_1 + ... + d P_4, scaled by 8.
    poly=[3*d-4*b,8*a-12*c,12*b-30*d,20*c,35*d]
    if lo==hi==2:
        return Q(sum(weights))
    check(-2<=lo<hi<=2,'correlation range')
    best=None
    for step in range(N):
        # x = (z + h u) / (2N), 0<=u<=1. Scale by 8(2N)^4.
        h=hi-lo
        z=N*lo+h*step
        power=[sum(comb(l,k)*poly[l]*z**(l-k)*(2*N)**(4-l) for l in range(k,5))*h**k
               for k in range(5)]
        for i in range(5):
            B=sum(comb(i,k)*(12//comb(4,k))*power[k] for k in range(i+1))
            if best is None or B>best:
                best=B
    return Q(best,12*8*(2*N)**4)


def verify(path=ROOT/'map_flags.json'):
    data=json.loads(Path(path).read_text())
    # cos(2pi/5) = (sqrt(5)-1)/4 < 1/3 < 1/2 = cos(pi/3).
    check(5<(1+Q(4,3))**2 and Q(1,3)<Q(1,2),'five steps short of a turn')
    F,op=incidence(data)
    blocks=data['blocks']
    N=data['steps']
    check(type(N) is int and 1<=N<=1000 and len(blocks)==4,'certificate shape')
    for b in blocks:
        positive(b)
    flags=[(t,v) for t in F for v in sorted(t)]
    total=Q(0)
    for i,(t,v) in enumerate(flags):
        opposite=frozenset(op[z] for z in t)
        for j,(u,w) in enumerate(flags):
            other=frozenset(op[z] for z in u)
            lo,hi=-2,2
            if i==j:
                lo=2
            else:
                if v in u or w in t:
                    lo=1
                if u==opposite:
                    hi=-1
                elif opposite&u:
                    hi=1
                if t&u or (v not in u|other or w not in t|opposite):
                    lo=max(lo,-1)
            total+=polynomial_upper(tuple(b[i][j] for b in blocks),lo,hi,N)
    check(total<0,'no separating margin')
    print('Sphere interval obstruction: 10 types, 20 signed faces, 60 flags,',
          'four positive matrices, strict negative sum',total,flush=True)
    return total


if __name__=='__main__':
    verify()

