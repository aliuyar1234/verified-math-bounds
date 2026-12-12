#!/usr/bin/env python3
"""Finite sign tests for the five- and six-gonal suspensions."""
from fractions import Fraction as Q
from itertools import product, permutations, combinations


def check(ok,why):
    if not ok:
        raise ArithmeticError(why)


def verify():
    # cos(pi/3) > 1/3 > (sqrt(5)-1)/4, so 5 theta < 2 pi < 6 theta.
    check(5<(1+Q(4,3))**2 and Q(1,3)<Q(1,2),'angle range')
    for n in (5,6):
        base=[set((i,(i+1)%n)) for i in range(n)]
        pairs=[(i,j) for i,j in permutations(range(n),2)
               if all({i,j}!=e for e in base)]
        stars=[next(k for k in range(n-2) if k in p) for p in pairs]
        check(all(stars[u]!=stars[v] or set(pairs[u])&set(pairs[v])
                  for u,v in combinations(range(len(pairs)),2)), 'star cover')
        check(all(any(i in e for i,j in pairs) for e in base), 'incident base pairs')
        if n==5:
            pentagon=base
            directed=pairs
    cycle=[tuple((i-k//2)%5<2+k%2 for i in range(5)) for k in range(10)]
    states=[((1+k//2)%5,(3+(k+1)//2)%5) for k in range(10)]
    check(set(states)==set(directed),'orientation list')
    for s in product((False,True),repeat=5):
        allowed={(i,j) for i,j in directed if s[i-1] and s[i] and not s[j-1] and not s[j]}
        check(bool(allowed)==(s in cycle),'ten sign patterns')
        if allowed:
            k=cycle.index(s)
            check(allowed=={states[k],states[(k+1)%10]},'two consecutive orientations')
    for k,j in product(range(10),repeat=2):
        check(sum(x!=y for x,y in zip(cycle[k],cycle[j]))==min((j-k)%10,(k-j)%10),
              'Hamming metric')
        check(bool(set(states[k]).isdisjoint(states[j]))==((j-k)%10 in (2,3,7,8)),
              'four disjoint steps')
    for k in range(10):
        a,b=states[k]
        c,d=states[(k+2)%10]
        check(any({a,d}<=e or {b,c}<=e for e in pentagon),'double sign reversal')
        check(sum(cycle[k][i]!=cycle[(k+1)%10][i] for i in range(5))==1,'one flip')
    for k in range(10):
        check(len({next(i for i in range(5) if cycle[j%10][i]!=cycle[(j+1)%10][i])
                   for j in range(k,k+5)})==5,'five different coordinates')
    check([s for s in product((2,3),repeat=3) if sum(s)<=6]==[(2,2,2)],'three steps')
    print('Larger bipyramids: two star covers, 32 sign words, ten directed states, '
          '100 step and ten double-reversal tests passed.',flush=True)


if __name__=='__main__':
    verify()
