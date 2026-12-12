#!/usr/bin/env python3
"""Finite sign and arithmetic checks for the octahedral link exclusion."""
from itertools import product, permutations, combinations
from fractions import Fraction as Q


def need(v,why):
    if not v:raise ArithmeticError(why)


def verify():
    R=range(4)
    V=((1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1))
    need({tuple(a*x for x in v) for v in V for a in (-1,1)}==set(product((-1,1),repeat=3)),"eight signs")
    patterns={(j,s):tuple(s*v[j] for v in V) for j in range(3) for s in (-1,1)}
    need(set(patterns.values())=={v for v in product((-1,1),repeat=4) if sum(v)==0},"six states")
    for a,b in combinations(patterns,2):
        need(sum(x!=y for x,y in zip(patterns[a],patterns[b]))==
             (4 if a[0]==b[0] else 2),"contact incidence")
    # At most two contact points per separator. All have to attain two,
    # by the count on each side of an arc with at most one puncture.
    possible=[]
    for e in combinations(list(combinations(R,2)),4):
        if all(sum(i in p for p in e)==2 for i in R):
            possible.append(e)
    need(len(possible)==3,"four-cycle supports")
    count=0
    for order in permutations(R):
        for signs in product((-1,1),repeat=4):
            # A contact indexed i lies on planes i and i+1. The entries
            # in the other positions should be opposite in a weight-two word.
            contacts=[]
            for i,a in enumerate(signs):
                values=[0]*4
                values[order[i-1]]=a
                values[order[(i+2)%4]]=-a
                states={key for key,v in patterns.items() if all(not x or x==y for x,y in zip(values,v))}
                need(len(states)==2,"contact options")
                contacts.append((values,states))
            if not all({v[j] for v,_ in contacts}=={-1,0,1} for j in R):continue
            count+=1
            groups=[{u for u,s in S} for _,S in contacts]
            common=set.intersection(*groups)
            need(len(common)==1,"one common label")
            y=next(iter(common))
            tag=[next(s for u,s in S if u==y) for _,S in contacts]
            need(all(tag[i]!=tag[i-1] for i in R),"alternating orientations")
            for i,(v,S) in enumerate(contacts):
                p=patterns[y,tag[i]]
                other=patterns[next(u for u in S if u[0]!=y)]
                need(all((p[j]==other[j])==bool(v[j]) for j in R),"wedge signs")
                a,b=order[i],order[(i+1)%4]
                pairs=[tuple(p[j]*(-1 if k!=2 else 1)*contacts[(i+k)%4][0][j]
                             for j in (a,b)) for k in (1,2,3)]
                need(set(pairs)=={(1,0),(1,1),(0,1)},"two sides and interior")
    need(count==48,"orientation count")
    for h in range(3):
        others=[j for j in range(3) if j!=h]
        for j in range(3):
            lift=lambda x:(x-j)%3+j
            a,b=others
            if abs(lift(a)-lift(b))==1:
                need(lift(a)-(a-h)%3==lift(b)-(b-h)%3,"anchor lift")
    need(all(abs(i-j)<3 for i,j in product((-1,0,1),repeat=2)),"transition size")
    cost=2*Q(1,3)**2-1
    need(cost==-Q(7,9) and Q(1,4)+Q(3,4)*cost==-Q(1,3),"wedge inequality")
    need(1/(2-2*Q(1,3))==Q(3,4),"opposite lens")
    print("Octahedral signs, 48 oriented tables, anchor residues and wedge comparisons passed.",flush=True)


if __name__=="__main__":
    verify()
