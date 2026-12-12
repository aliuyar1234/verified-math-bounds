#!/usr/bin/env python3
"""Second finite proof of the link reduction. No imports from the search or other checks.

Vertices are bits. No isomorphism reduction occurs in the search for cycles.
Only a terminal surface is identified by a directed flag and propagation.
"""
from itertools import combinations, permutations
from collections import Counter


def guard(x,why):
    if not x:
        raise ArithmeticError(why)


def bits(x):
    while x:
        yield x & -x
        x &= x-1


V=511
triples=tuple(sum(s) for s in combinations(bits(V),3))
sides={t:tuple(t^v for v in bits(t)) for t in triples}
pairs=tuple(sum(p) for p in combinations(bits(V),2))


def cover(blocks,k):
    """Cover by at most k intersecting families, with a direct witness check."""
    if not blocks:
        return True
    if k<=0:
        return False
    incompatible=[sum(1<<j for j,y in enumerate(blocks) if not x&y) for x in blocks]
    n=len(blocks)
    # Vertices of large degree first. Index by a bit for each minimal nonface.
    ordering=sorted(range(n),key=lambda j:-incompatible[j].bit_count())
    colors=[0]*k
    avail=(1<<n)-1

    def assign(todo,opened):
        if not todo:
            return True
        if opened==k:
            occupied=avail
            for forbidden in colors:
                occupied&=forbidden
            if occupied&todo:
                return False
        for i in ordering:
            if todo & (1<<i):
                break
        for a in range(min(opened+1,k)):
            old=colors[a]
            if old & (1<<i):
                continue
            colors[a]=old|incompatible[i]
            masks[a]|=1<<i
            if assign(todo^(1<<i),max(opened,a+1)):
                return True
            masks[a]^=1<<i
            colors[a]=old
        return False
    masks=[0]*k
    if not assign(avail,0):
        return False
    guard(sum(masks)==avail,'coverage')
    live=set()
    for m in masks:
        group={blocks[b.bit_length()-1] for b in bits(m)}
        guard(all(x&y for x,y in combinations(group,2)), 'intersecting family')
        live.update(group)
    guard(live==set(blocks),'full witness')
    return True


def kills(tri,used,edges):
    nonedges=[s for s in pairs if not s&~used and s not in edges]
    holes=[t for t in triples if not t&~used and t not in tri and all(s in edges for s in sides[t])]
    return cover(nonedges+holes,used.bit_count()-4)


def signature(tri):
    # Propagate labels from any oriented initial triangle. Works on edge-connected
    # closed surfaces. This routine is never used to reject a partial search node.
    lookup={}
    for t in tri:
        for s in sides[t]:
            lookup.setdefault(s,[]).append(t^s)
    guard(all(len(z)==2 for z in lookup.values()),'two incident sides')
    used=sum(set(v for t in tri for v in bits(t)))
    guard(used.bit_count()-len(lookup)+len(tri)==2,'Euler')
    for v in bits(used):
        E={s^v for s in lookup if s&v}
        visited={min(E)}
        while True:
            new=visited|{u for w in visited for u in E if w|u|v in tri and w!=u}
            if new==visited:
                break
            visited=new
        guard(visited==E,'cyclic vertex link')
    def dfs(order):
        indices={v:1<<i for i,v in enumerate(order)}
        queue=[(order[i],order[j]) for i,j in ((0,1),(1,2),(0,2))]
        checked=set()
        for a,b in queue:
            if a|b in checked:
                continue
            checked.add(a|b)
            c,d=lookup[a|b]
            guard(c in indices or d in indices,'edge frontier')
            for x in sorted((c,d),key=lambda v:indices.get(v,1024)):
                if x not in indices:
                    indices[x]=1<<len(indices)
                queue.extend(((a,x),(b,x)))
        guard(checked==lookup.keys(),'connected surface')
        return tuple(sorted(sum(indices[x] for x in bits(t)) for t in tri))
    return min(dfs(p) for t in tri for p in permutations(bits(t)))


def suspension(k):
    return signature({(1<<i)|(1<<((i+1)%k))|(1<<j) for i in range(k) for j in (k,k+1)})


def surface_test(tri):
    # Test every possible label of every additional triangle, without relabeling.
    used=sum(set(v for t in tri for v in bits(t)))
    edges={s for t in tri for s in sides[t]}
    candidates=[]
    for t in triples:
        if t in tri:continue
        if kills(tri|{t},used|t,edges|set(sides[t])):continue
        guard(not edges.intersection(sides[t]),'triangle sharing a link edge')
        candidates.append(t)
    def extend(i,chosen,boundary):
        if i==len(candidates):
            if chosen and not boundary:
                alltri=tri|chosen
                guard(kills(alltri,sum(set(v for t in alltri for v in bits(t))),
                            {s for t in alltri for s in sides[t]}),'additional two-cycle')
            return
        extend(i+1,chosen,boundary)
        t=candidates[i]
        extend(i+1,chosen|{t},boundary.symmetric_difference(sides[t]))
    extend(0,set(),set())
    ne=[s for s in pairs if not s&~used and s not in edges]
    n=used.bit_count()
    if cover(ne,n-4):
        return False
    guard(all(cover(ne[:j]+ne[j+1:],n-4) for j in range(len(ne))),'criticality')
    if n==9:
        return not any(x|y|z==V for x,y,z in combinations(tri,3))
    return True


def verify():
    terminals={}
    count=Counter()
    def search(tri,used,edges,odd):
        n=used.bit_count()
        count[n]+=1
        if n>=4 and kills(tri,used,edges):
            return
        if not odd:
            code=signature(tri)
            if code not in terminals:
                terminals[code]=n
            return
        # A fixed odd side, favoring a pair of earlier vertices.
        chosen=min(odd)
        vertices=used if n==9 else used|(1<<n)
        for v in bits(vertices^chosen):
            t=chosen|v
            if t not in tri:
                search(tri|{t},used|v,edges.union(sides[t]),odd.symmetric_difference(sides[t]))
    search({7},7,set(sides[7]),set(sides[7]))
    remains={tri for tri in terminals if surface_test(set(tri))}
    exceptional=signature({sum(1<<int(i) for i in face) for face in
                            '014 015 046 056 147 157 236 237 246 247 356 357'.split()})
    guard(remains=={suspension(k) for k in range(4,8)}|{exceptional},'last types')
    print('Independent search, no early isomorphism pruning:', sum(count.values()),
          'families,',len(terminals),'surfaces, four suspensions including order nine, '
          'one exceptional link.',flush=True)


if __name__=='__main__':
    verify()
