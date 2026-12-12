#!/usr/bin/env python3
"""Exact blocker calculation for partitions of nine sites into six classes.

No library for linear programming, graph isomorphism, or polyhedra is used.
The geometry of each of the resulting weight arrays is checked separately.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import gcd


def require(test, why):
    if not test:
        raise ArithmeticError(why)


def matchings(V, k):
    if not k:
        yield ()
    elif len(V) >= 2*k:
        if len(V)>2*k:
            yield from matchings(V[1:],k)
        for j in range(1,len(V)):
            for rest in matchings(V[1:j]+V[j+1:],k-1):
                yield ((V[0],V[j]),)+rest


V=tuple(range(9))
EDGES=tuple(combinations(V,2))
PAIRS=list(matchings(V,3))
TRIPLES=[tuple(combinations(T,2))+(e,) for T in combinations(V,3)
         for e in combinations([v for v in V if v not in T],2)]


def canonical(W):
    """Relabel vertices by signatures followed by exhaustive tie resolution."""
    colors=[0]*9
    while True:
        t=[(colors[i],tuple(sorted((colors[j],W[i][j]) for j in V if i!=j))) for i in V]
        names=sorted(set(t))
        labels=[names.index(u) for u in t]
        if labels==colors:
            break
        colors=labels
    def order(group):
        if all(all(W[u][z]==W[v][z] for z in V if z not in (u,v))
               for u,v in combinations(group,2)):
            return [group]
        return permutations(group)
    groups=[order(tuple(v for v in V if colors[v]==u)) for u in sorted(set(colors))]
    def code(rows):
        p=sum(rows,())
        return tuple(W[p[i]][p[j]] for i,j in EDGES)
    return min(map(code,product(*groups)))


def weight_key(E,x,t):
    W=[[0]*9 for _ in V]
    for (i,j),a in zip(E,x):
        W[i][j]=W[j][i]=a
    return canonical(W),t


def value(x,row):
    a,b=row
    return sum(x[i] for i in b)-sum(x[i] for i in a)


def record(x,rows):
    s=0
    for j,r in enumerate(rows):
        y=value(x,r)
        require(y>=0,'infeasible generator')
        if y:
            s|=1<<j
    return x,s


def combine(x,y,v,w):
    # v and w are their opposite signed slacks, v>0>w.
    z=[v*b-w*a for a,b in zip(x,y)]
    h=gcd(*z)
    require(h>0,'opposite rays')
    return tuple(i//h for i in z)


def cross(data,row,bits):
    """Cut a 36-dimensional pointed cone, keeping all its extreme rays."""
    sv=[value(x,row) for x,i in data]
    if min(sv)>=0:
        return data,0
    plus=[];minus=[];keep=[]
    bit=1<<bits
    for (x,i),v in zip(data,sv):
        if v>0:
            plus.append((x,i,v))
            keep.append((x,i|bit))
        elif v==0:
            keep.append((x,i))
        else:
            minus.append((x,i,v))
    supp=[i for x,i in data]
    require(len(set(supp))==len(supp),'duplicate support')
    if len(plus)*len(minus)*len(supp)>100000:
        # Store for each row a bit vector of rays that are tight there.
        # The columns can be intersected without enumerating the third rays.
        index={i:j for j,i in enumerate(supp)}
        all_rays=(1<<len(supp))-1
        tight=[all_rays]*bits
        for j,s in enumerate(supp):
            m=1<<j
            while s:
                u=s&-s
                tight[u.bit_length()-1]^=m
                s-=u
        def adjacent(i,j,r):
            others=all_rays-(1<<index[i])-(1<<index[j])
            while others and r:
                u=r&-r
                others&=tight[u.bit_length()-1]
                r-=u
            return not others
    else:
        def adjacent(i,j,r):
            return not any(t!=i and t!=j and not t&r for t in supp)
    for x,i,v in plus:
        for y,j,w in minus:
            s=i|j
            if s.bit_count()<=bits-34 and adjacent(i,j,(bit-1)^s):
                keep.append((combine(x,y,v,w),s))
    require(keep,'empty cone')
    return keep,1


def label_rows(E,family):
    return [tuple(E.index(e) for e in row) for row in family]


def pair_cone():
    source=((0,1),(2,3),(4,5))
    E=source+tuple(e for e in EDGES if e not in source)
    M=(0,1,2)
    rows=[(M,b) for b in label_rows(E,PAIRS) if b!=M]+[((),M)]
    T=label_rows(E,TRIPLES)
    # Exact fixed-cardinality matching normals, before w_e >= 0.
    G=[(1,)*36]
    G.extend(tuple(int(i==j) for i in range(36)) for j in range(3,36))
    for v in range(6):
        G.append(tuple(1-3*(v in e) for e in E))
    for h in (1,2):
        for Q in combinations(V,2*h+1):
            if sum(i in Q and j in Q for i,j in source)==h:
                G.append(tuple(h-3*(i in Q and j in Q) for i,j in E))
    data=[record(x,rows) for x in G]
    data=[(x,i) for x,i in data if not any(j!=i and j&i==j for _,j in data)]
    bits=len(rows)
    for i in range(36):
        data,added=cross(data,((),(i,)),bits)
        bits+=added
    require(len(data)==471,'matching normal cone size')
    def strict(x):
        t=sum(x[:3])
        return t>0 and all(x[i]+x[j]+x[k]+x[l]>t for i,j,k,l in T)
    rays=Counter(weight_key(E,x,sum(x[:3])) for x,_ in data if strict(x))
    # With all triple inequalities strict, at most one quadruple can be tight.
    # The stabilizer of the chosen matching is transitive for each signature.
    tried=set()
    for q in combinations(V,4):
        kind=tuple(sorted(len(set(q)&set(e)) for e in source))
        if kind in tried:
            continue
        tried.add(kind)
        test=(M,tuple(E.index(e) for e in combinations(q,2)))
        clipped,_=cross(data,test,bits)
        require(not any(value(x,test)==0 and strict(x) for x,_ in clipped),
                'new four-point vertex with all triples strict')
    require(len(tried)==7,'quadruple orbits')
    return rays


def triple_cone():
    source=((0,1),(0,2),(1,2),(7,8))
    E=source+tuple(e for e in EDGES if e not in source)
    M=(0,1,2,3)
    pairs=[]
    for q in label_rows(E,PAIRS+TRIPLES):
        if q==M:
            continue
        a=tuple(sorted(set(M)-set(q)))
        b=tuple(sorted(set(q)-set(M)))
        pairs.append((a,b))
    pairs.sort(key=lambda t:(max(max(E[i]) for i in t[1]),len(t[1])-len(t[0]),len(t[0]),t[1],t[0]))
    data=[(tuple(int(i==j) for i in range(36)),1<<j) for j in range(36)]
    bits=36
    for row in pairs:
        data,added=cross(data,row,bits)
        bits+=added
    require(len(data)==522,'two-assignment normal cone size')
    # A vertex on the other side of a quadruple plane is already a
    # generator of this cone or lies on the plane. Check every plane.
    only_bad=set()
    remaining=list(data)
    for q in combinations(V,4):
        row=(M,tuple(E.index(e) for e in combinations(q,2)))
        neg=[x for x,_ in data if value(x,row)<0]
        if not neg:
            continue
        require(len(neg)==1,'multiple bad rays')
        x=neg[0]
        require(x==tuple(int(not(i in q and j in q)) for i,j in E)
                and sum(x[:4])==1,'complement of K4')
        only_bad.add(x)
        cut,_=cross(data,row,bits)
        require({w for w,_ in cut}=={w for w,_ in data if w!=x},'new ray on quadruple plane')
    require(len(only_bad)==6,'exceptional rays')
    return Counter(weight_key(E,x,sum(x[:4])) for x,_ in remaining if sum(x[:4]))


def enumerate_weights():
    require(len(PAIRS)==len(set(PAIRS))==1260 and len(TRIPLES)==len(set(TRIPLES))==1260,
            'partition lists')
    p=pair_cone()
    t=triple_cone()
    result=set(p)|set(t)
    require(len(result)==18,'weight types')
    print('Nine-site partitions:',sum(p.values()),'strict matching rays,',
          sum(t.values()),'triple rays,',len(result),'weight types.',flush=True)
    return result


if __name__=='__main__':
    enumerate_weights()

