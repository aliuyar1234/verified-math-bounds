#!/usr/bin/env python3
"""Finite increment, signed-chain and occupancy checks for the exact polygon case.

The matrix and lifted incidence data are verified separately by map_check.py.
"""
from fractions import Fraction as Q
from itertools import product, permutations


def need(v, msg):
    if not v:
        raise ArithmeticError(msg)


def boundary(triangle):
    a,b,c=triangle
    out=[]
    for i,j in [(a,b),(b,c),(c,a)]:
        out.append((min(i,j),max(i,j),1 if i<j else -1))
    return out


def verify():
    # A difference between consecutive integer blocks jumps over a multiple of 3.
    count=0
    for a,b in permutations(range(3),2):
        for i,j in product((-1,0,1),repeat=2):
            c,d=(a+i)%3,(b+j)%3
            if c==d:
                continue
            if (b-a)//3!=(b+j-a-i)//3:
                need(c==b and d==a and abs(i)==abs(j)==1,'simultaneous exchange')
            count+=1
    # Difference at two limiting endpoints. Same-side limits use -,- and +,+.
    for i,j in product((-1,0,1),repeat=2):
        low=min(0,j-i)
        for u,v in product((0,1),repeat=2):
            if i==j==1 and u>v:
                continue
            if i==j==-1 and u<v:
                continue
            need(j*v-i*u>=low,'one-sided two-step limit')
    # The crossing estimate would give 2(k+1) >= (k+1/3)*2pi/theta.
    need(5<(1+Q(4,3))**2 and 5*(1+Q(1,3))>4 and 5>2,'count comparison')
    A=(0,1,2)
    B=(3,4,5)
    for i in A:
        for b in B:
            x=(b,(i+1)%3,(i+2)%3)
            y=(i,3+(b+1)%3,3+(b+2)%3)
            need(set(x).isdisjoint(y) and len(set(x+y))==6,'complement')
            need(boundary(x)[1]==boundary(A)[(i+1)%3],'signed row')
            need(boundary(y)[1]==boundary(B)[(b+1)%3],'signed column')
            need(all(i not in e[:2] for e in boundary(x)),'mixed edges')
    # At z=0 a nonzero row of X needs >=2 occupied positions.
    for cols in product((-1,0,1,2),repeat=3):
        live={x for x in cols if x>=0}
        if len(live)>=2:
            possible=[i for i in A if cols.count(i)>=2]
            need(len(possible)<=1,'unique possible nonzero row')
            r=possible[0] if possible else min(live)
            required={int(b!=r) for b in cols if b>=0}
            need(required=={0,1},'a constant row cannot be zero and nonzero')
        if all(i in live for i in A):
            need(sorted(cols)==[0,1,2],'essential matching')
    print('Exact polygon argument:',count,'proper jump cases, endpoint limits,',
          'oriented boundary terms and 64 occupancy vectors passed.',flush=True)


if __name__=='__main__':
    verify()
