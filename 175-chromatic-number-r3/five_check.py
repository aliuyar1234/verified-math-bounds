#!/usr/bin/env python3
"""Finite trace and sign cases in FIVE_PROOF.md. All arithmetic is exact."""
from itertools import combinations, product, permutations
from fractions import Fraction as Q


def check(ok,why):
    if not ok:
        raise ArithmeticError(why)


def square():
    # q(s) and q(2s) at the forbidden step in the inversion.
    cos=Q(1,3)
    q=lambda x:(5+3*x)/4
    check(q(cos)==Q(3,2) and q(2*cos*cos-1)==Q(2,3) and
          q(cos)*q(2*cos*cos-1)==1 and q(Q(-1))==Q(1,2),'circle speeds')
    diagonals=({0,2},{1,3})
    good=[]
    def state(z):
        free=lambda sign:{i for i in range(4) if z[i-1]==z[i]==sign}
        return [i for i,D in enumerate(diagonals) if D&free(0) and D&free(1)]
    for z in product((0,1),repeat=4):
        if not state(z):continue
        check(len(state(z))==1,'one possible diagonal')
        good.append(z)
        D=diagonals[state(z)[0]]
        for k in range(4):
            # One unspecified sign at the circle contact. The two
            # edges of a common sign leave a single old label.
            pairs=[{i,(i+1)%4} for i in range(4)]
            excluded=[set().union(*(pairs[i] for i in range(4)
                                    if i!=k and z[i]==a)) for a in range(2)]
            check(any(len(S)==3 and D-S for S in excluded),'one-sided pair')
    check(len(good)==4,'four square patterns')
    paths=0
    for z,order in product(good,permutations(range(4))):
        walk=[state(tuple(v^(i in order[:j]) for i,v in enumerate(z))) for j in range(5)]
        if [1-state(z)[0]] in walk:
            check((order[0]-order[1])%4==2 and walk==[state(z),[],[1-state(z)[0]],[],state(z)],
                  'sector order')
            paths+=1
    check(paths==32,'square crossing paths')
    # Both pure blocks would assign mutually antipodal endpoints.
    for a in product((False,True),repeat=4):
        if not any(a[i] and not a[(i+1)%4] for i in range(4)):
            check(len(set(a))==1,'block orientation')
    # The increasing and decreasing alternatives cannot overlap
    # without a diagonal at both ends or a common diagonal position.
    options=({0},{1},{2},{0,1},{1,2})
    for left,right in product(options,repeat=2):
        dirs={x<y for x,y in product(left,right) if x!=y}
        check(len(dirs)<2 or bool(left&right&{0,2}),'local chord order')
    print('Square: inversion lengths, 4 sign states,',paths,'crossing paths and final order checked.',flush=True)


def verify():
    # The strict comparison uses cos(2 pi/5)=(sqrt(5)-1)/4.
    check(5<(1+Q(4,3))**2 and Q(1,3)<Q(1,2),'angle range')
    square()
    for n in (4,5):
        e=[{i,(i+1)%n} for i in range(n)]
        states=[set(x) for k in (1,2) for x in combinations(range(5),k)
                if all(not set(x)<=a for a in e)]
        pairs=[s for s in states if s<=set(range(n))]
        check(len(pairs)==(2 if n==4 else 5) and all(len(s)==2 for s in pairs),'trace states')
        check(all(any(len(s&a)==len(s&b)==1 and s<=a|b for s in pairs)
                  for a,b in combinations(e,2)),'two incident continuations')
        if n==4:
            split=[[s for s in states if s&d] for d in pairs]
            check(sum(map(len,split))==6 and
                  all(x&y for v in split for x,y in combinations(v,2)),'square plus singleton')
        else:
            cycle=[{i,(i+2)%5} for i in range(5)]
            check(all((not (x&y))==((i-j)%5 in (1,4))
                      for i,x in enumerate(cycle) for j,y in enumerate(cycle)),'pentagon states')
    # Signs e_h,e_{h+1} positive at 2h, add e_{h+2} at 2h+1.
    order=[tuple((i-k//2)%5<2+k%2 for i in range(5)) for k in range(10)]
    check(len(set(order))==10,'ten patterns')
    for s in product((False,True),repeat=5):
        allowed=[]
        for a,b in combinations(range(5),2):
            if (a-b)%5 not in (2,3):
                continue
            if s[a-1]==s[a] and s[b-1]==s[b] and s[a]!=s[b]:
                allowed.append({a,b})
        check(bool(allowed)==(s in order),'pattern classification')
        if allowed:
            k=order.index(s)
            c=(1+3*k)%5
            check(len(allowed)==2 and all({c,(c+2*d)%5} in allowed for d in (-1,1)),
                  'anchor rule')
    for i,a in enumerate(order):
        for j,b in enumerate(order):
            check(sum(x!=y for x,y in zip(a,b))==min((i-j)%10,(j-i)%10),
                  'Hamming distance on ten-cycle')
    possibilities=[]
    for r,d,g in product(range(6),(-1,1),(-1,1)):
        A={1,(1+2*d)%5}
        B={(1+3*r)%5,(1+3*r+2*g)%5}
        if not A&B:
            check(r+int(g<0)-int(d<0) in (2,3),'corrected step')
            possibilities.append((r,d,g))
    check(len(possibilities)==8,'transition count')
    print('Five-color obstruction: two cycle types, 32 sign vectors, 10 admissible patterns,',
          len(possibilities),'disjoint transitions checked.',flush=True)


if __name__=='__main__':
    verify()

