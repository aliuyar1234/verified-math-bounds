#!/usr/bin/env python3
"""Check the closed-support color tests and all remaining nonedges."""
from itertools import combinations, product, permutations


def need(ok,name):
    if not ok:
        raise ArithmeticError(name)


def gaps(H,F):
    labels=set().union(*H)-F
    return {tuple(sorted(e)) for e in combinations(labels,2) if all(not set(e)<=h for h in H)}


def verify():
    H=[set(map(int,t)) for t in '014 015 046 056 147 157 236 237 246 247 356 357'.split()]
    F={0,1,4}
    pairs=gaps(H,F)
    need(F in H and pairs=={(2,5),(6,7)},'eight-vertex face')
    for s,t in product(permutations((2,5)),permutations((6,7))):
        need(any({s[0],t[1]}<=h or {s[1],t[0]}<=h for h in H),'opposed orientations')
    H=[{i,(i+1)%5,p} for i in range(5) for p in (5,6)]
    F={0,1,5}
    need(F in H and gaps(H,F)=={(2,4)},'pentagonal face')
    options=({0,1},{1,2})
    for left,right in product(options,repeat=2):
        steps={int(b>a) for a,b in product(left,right) if a!=b}
        need((len(steps)==1)==(left!=right),'one sign or two-color patches')
    need(not any(all(v[j]<v[j+1] for j in range(3)) or
                 all(v[j]>v[j+1] for j in range(3))
                 for v in product(range(3),repeat=4)),'no four increasing or decreasing')
    print('Face-circle test: two induced pair lists, four orientations, '
          'four local palettes and 81 four-point words passed.',flush=True)


if __name__=='__main__':
    verify()
