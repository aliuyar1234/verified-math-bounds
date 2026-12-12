#!/usr/bin/env python3
"""Exhaustive link obstruction for nine spatial labels. No solver or external data."""
from itertools import combinations, permutations, product
from collections import Counter


def need(x,reason):
    if not x:
        raise ArithmeticError(reason)


def missing(H,n=None):
    if n is None:n=max(max(t) for t in H)+1
    F={0}
    for t in H:
        m=sum(1<<j for j in t)
        k=m
        while k:
            F.add(k);k=(k-1)&m
    out=[]
    for j in range(1,4):
        for v in combinations(range(n),j):
            m=sum(1<<i for i in v)
            if m not in F and all((m^(1<<i)) in F for i in v):
                out.append(m)
    return tuple(out)
def color(E,k):
    n=len(E)
    if n==0:return ()
    if len(E)<=k:return tuple(range(n))
    if k<=0:return None
    adj=[sum(1<<j for j,T in enumerate(E) if T&S==0) for S in E]
    col=[-1]*n
    def step(rem,forbidden):
        if not rem:return tuple(col)
        best=(-1,-1)
        tmp=rem
        while tmp:
            u=tmp&-tmp;tmp^=u
            i=u.bit_length()-1
            r=sum(bool(f&u) for f in forbidden)
            if r==k:return None
            val=(r,(adj[i]&rem).bit_count())
            if val>best:
                best=val
                h=i
        i=h
        T=rem^(1<<i)
        for c in range(min(k,len(forbidden)+1)):
            if c==len(forbidden):
                F=forbidden+[adj[i]]
            elif not forbidden[c]>>i&1:
                F=forbidden[:];F[c]|=adj[i]
            else:continue
            col[i]=c
            y=step(T,F)
            if y:return y
            col[i]=-1
    return step((1<<n)-1,[])
def test(H):
    n=max(max(t) for t in H)+1
    E=missing(H,n)
    mark=color(E,n-4)
    if mark is not None:
        need(len(mark)==len(E) and all(0<=j<n-4 for j in mark),"color range")
        need(all(mark[i]!=mark[j] or E[i]&E[j] for i,j in combinations(range(len(mark)),2)),"missing sets")
    return mark
def canonical(H):
    n=max(max(t) for t in H)+1
    links=[[] for i in range(n)]
    for a,b,c in H:
        links[a].append((b,c));links[b].append((a,c));links[c].append((a,b))
    a=[0]*n
    for _ in range(n):
        S=[(a[i],tuple(sorted((min(a[j],a[k]),max(a[j],a[k])) for j,k in L))) for i,L in enumerate(links)]
        U=sorted(set(S))
        V=[U.index(s) for s in S]
        if a==V:break
        a=V
    parts=[[i for i in range(n) if a[i]==j] for j in range(len(U))]
    best=None
    for cells in product(*(permutations(p) for p in parts)):
        order=sum(cells,())
        E=[order.index(i) for i in range(n)]
        need(sorted(E)==list(range(n)),"permutation")
        rep=tuple(sorted(tuple(sorted(E[i] for i in t)) for t in H))
        if best is None or rep<best:best=rep
    return best

def edge_counts(H):
    return Counter(e for t in H for e in combinations(t,2))


def count(H):
    return 1+max(max(t) for t in H)


def enumerate_cycles():
    # A branch is killed only with an actual, checked coloring of the
    # minimal missing sets, even if the search for that coloring is incomplete.
    seen=set()
    out=[]
    def visit(H):
        H=canonical(H)
        if H in seen:
            return
        seen.add(H)
        n=count(H)
        if n>=4 and test(H) is not None:
            return
        edges=edge_counts(H)
        odd=[e for e,w in edges.items() if w%2]
        if not odd:
            out.append(H)
            return
        def score(pair):
            a,b=pair
            return edges[pair],sum(v for p,v in edges.items() if a in p or b in p)
        i,j=max(odd,key=score)
        for k in range(min(n+1,9)):
            if k in (i,j):continue
            t=tuple(sorted((i,j,k)))
            if t not in H:
                visit(H+(t,))
    visit(((0,1,2),))
    print("Triangle families checked",len(seen),"residual cycles",len(out),flush=True)
    return out


def connected(nodes,adj):
    seen=set()
    queue=[next(iter(nodes))]
    while queue:
        v=queue.pop()
        if v not in seen:
            seen.add(v)
            queue.extend(adj[v]-seen)
    return seen==set(nodes)


def surface(H):
    n=count(H)
    edges=edge_counts(H)
    need(set(edges.values())=={2},"two faces per edge")
    need(n-len(edges)+len(H)==2,"Euler characteristic")
    adj={t:{s for s in H if len(set(s)&set(t))==2} for t in H}
    need(connected(H,adj),"edge-connected triangles")
    for v in range(n):
        nbrs={i for t in H if v in t for i in t if i!=v}
        link={i:{j for j in nbrs-{i} if tuple(sorted((i,v,j))) in H} for i in nbrs}
        need(all(len(x)==2 for x in link.values()) and connected(nbrs,link),"vertex link")


def unique(H):
    # Test each possible new triangle. New labels are consecutive here,
    # then all permutations of the outside labels are restored.
    n=count(H)
    edges=set(edge_counts(H))
    outside=[]
    for k in range(min(9-n,3)+1):
        for part in combinations(range(n),3-k):
            t=part+tuple(range(n,n+k))
            if t in H or test(H+(t,)) is not None:continue
            need(edges.isdisjoint(combinations(t,2)),"extra triangle on an old edge")
            outside.extend(part+s for s in combinations(range(n,9),k))
    # No nonzero two-cycle on the extra triangles can be added.
    # Enumerate binary supports, retaining only edge-even ones.
    need(len(outside)<=12,"small extra set")
    for mask in range(1,1<<len(outside)):
        added=tuple(t for i,t in enumerate(outside) if (mask>>i)&1)
        if any(m%2 for m in edge_counts(added).values()):continue
        relabel={x:i for i,x in enumerate(sorted(set().union(*H,*added)))}
        need(test(tuple(tuple(relabel[x] for x in t) for t in H+added)) is not None,
             "second local cycle")


def pair_states(H):
    n=count(H)
    edges=set(edge_counts(H))
    return tuple((1<<i)|(1<<j) for i,j in combinations(range(n),2) if (i,j) not in edges)


def check_mark(states,mark,k):
    need(mark is not None and len(mark)==len(states),"pair coloring")
    need(all(0<=i<k for i in mark),"pair range")
    need(all(mark[i]!=mark[j] or states[i]&states[j]
             for i,j in combinations(range(len(states)),2)),"pair disjointness")


def bipyramid(n):
    k=n-2
    return canonical(tuple(tuple(sorted((i,(i+1)%k,j))) for i in range(k) for j in (k,k+1)))


def remove_order_nine(H):
    need(count(H)==9,"order")
    if any(len(set().union(*s))==9 for s in combinations(H,3)):
        return "three"
    need(H==bipyramid(9),"heptagonal suspension")
    base=((0,1),(2,3),(4,5),(0,6))
    need(set().union(*base)==set(range(7)),"four base edges")
    mixed={s for s in product((7,8),repeat=4) if len(set(s))==2}
    need(len(mixed)==14 and all(set(s).union(*base)==set(range(9)) for s in mixed),
           "mixed choices")
    A={s:{t for t in mixed if sum(a!=b for a,b in zip(s,t))==1} for s in mixed}
    need(connected(mixed,A),"mixed orientations")
    for i in range(4):
        need(tuple(7 if j!=i else 8 for j in range(4)) in mixed,"one switch")
    return "four"


def verify():
    cycles=enumerate_cycles()
    need(Counter(map(count,cycles))=={5:1,6:2,7:5,8:14,9:50},"terminal counts")
    possible=[]
    for H in cycles:
        surface(H)
        unique(H)
        n=count(H)
        E=pair_states(H)
        mark=color(E,n-4)
        if mark is not None:
            check_mark(E,mark,n-4)
            continue
        need(all(tuple(sorted(t)) in H for t in combinations(range(n),3)
                 if all(e in edge_counts(H) for e in combinations(t,2))),"flag triangles")
        for i in range(len(E)):
            rest=E[:i]+E[i+1:]
            check_mark(rest,color(rest,n-4),n-4)
        possible.append(H)
    need(Counter(map(count,possible))=={6:1,7:1,8:2,9:4},"pair reduction")
    ruled=Counter(remove_order_nine(H) for H in possible if count(H)==9)
    need(ruled=={"three":3,"four":1},"order nine geometry")
    last=[H for H in possible if count(H)<9]
    need(all(bipyramid(n) in last for n in (6,7,8)),"suspensions")
    special=next(H for H in last if H!=bipyramid(count(H)))
    print("Full continuation cases by order",dict(sorted(Counter(map(count,last)).items())),
          "remaining nonsuspension",special,flush=True)
    return last


if __name__=="__main__":
    verify()
