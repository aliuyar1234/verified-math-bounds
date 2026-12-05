#!/usr/bin/env python3
"""Exact certificate for the results in R1_REPORT.md. Python 3.10+, standard library."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, factorial, isqrt, lcm
import random

ZETA = F(18, 125)
SCALE = 10**8
N = 6
EDGES = list(combinations(range(N), 2))
BIT = {pair: 1 << h for h, pair in enumerate(EDGES)}
EDGE_BITS = [(1 << h, i, j) for h, (i, j) in enumerate(EDGES)]


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def orbit_partition():
    """Each orbit has uniform labelled representations under a uniform relabelling."""
    masks = set(range(1 << len(EDGES)))
    groups = []
    maps = [tuple(BIT[tuple(sorted((p[i], p[j])))] for i, j in EDGES)
            for p in permutations(range(N))]
    while masks:
        rep = min(masks)
        active = [h for h in range(len(EDGES)) if rep & (1 << h)]
        labels = {sum(mp[h] for h in active) for mp in maps}
        groups.append(sorted(labels))
        masks.difference_update(labels)
    require(len(groups) == 156 and sum(map(len, groups)) == 32768, "orbit partition")
    return groups


def upper_sqrt(x, scale=10**14):
    j = isqrt(x.numerator * scale**2 // x.denominator)
    return F(j, scale) if j*j*x.denominator == x.numerator*scale**2 else F(j+1, scale)


def g_lower(x):
    return x * (F(1, 2) - upper_sqrt(x)/6)


def sigma(a, z, kind):
    if kind == 'KP':
        return a*(1-2*z-a/2)
    return a*(1-2*z)*(1-a*(F(1, 2)+z))


def sign_old(z, kind):
    s = sigma(F(1), z, kind)
    # g(s) > z iff 3s-6z > s sqrt(s).
    return 3*s > 6*z and (3*s-6*z)**2 > s**3


def baseline():
    for kind, z in [('KP', F('0.113')), ('DP', F('0.119'))]:
        lo, hi = z, F(1, 4)
        require(sign_old(lo, kind) and not sign_old(hi, kind), "old root bracket")
        for _ in range(60):
            mid = (lo+hi)/2
            if sign_old(mid, kind):
                lo = mid
            else:
                hi = mid
        print(kind, "endpoint savings at printed constant >=", decimal_down(g_lower(sigma(F(1), z, kind))),
              "optimal scalar coefficient in", bracket_decimals(lo, hi))
        for a in map(F,['1/100','1/4','1/2','3/4','9/10','99/100','1']):
            print('  alpha',a,'normalized savings >=',decimal_down(g_lower(sigma(a,z,kind))/a,8))
    a = F(3, 4)
    require(g_lower(sigma(a, ZETA, 'DP'))/a > ZETA+F(1,1000), "small-alpha margin")


def decimal_down(x, places=10):
    k = (x*10**places).__floor__()
    return f"{k//10**places}.{k%10**places:0{places}d}"


def bracket_decimals(a, b, places=10):
    return (decimal_down(a, places), decimal_down(F((b*10**places).__ceil__(),10**places), places))


def objective_terms():
    """Monomials below use distinct additional samples for distinct factors."""
    one, two = defaultdict(F), defaultdict(F)
    def term(dst, coef, clique_size, *factors):
        dst[(clique_size, tuple(factors))] += coef
    term(one, F(1,2), 2)
    term(one, -F(1,6), 3)
    for i in range(2,5):
        term(one, F(1,3*2**i), 2, *('B',)*i)
    for i in range(1,4):
        term(one, (F(2,3)-F(1,3*2**i))/2, 2, 'D', *('B',)*i)
    for i in range(3):
        for j in range(3-i):
            for k in range(3-i-j):
                term(one, F(1,18*2**i*3**(j+k)), 3, 'I', *('B',)*i, *('Z',)*j, *('Y',)*k)
    for i in range(5):
        term(two, F(1,2**(1+i)), 2, *('B',)*i)
    for i in range(4):
        for j in range(4-i):
            coeff = 1 if i+j<3 else 6 if i==3 else 3
            term(two,-F(coeff,6*2**i*3**j),3,*('B',)*i,*('Y',)*j)
    for dst in (one, two):
        term(dst,F(1,30),4)
        term(dst,F(23,2160),4,'U')
        term(dst,F(355,144*1080),4,'U','U')
    denom=lcm(*(q.denominator for dst in (one,two) for q in dst.values()))
    return [[(n,fs,int(q*denom)) for (n,fs),q in dst.items()] for dst in (one,two)], denom


@lru_cache(None)
def flag_code_edges(t, side):
    k=(6-t)//2
    extra=range(t+side*k,t+(side+1)*k)
    return tuple(tuple(BIT[tuple(sorted((i,j)))] for i,j in
                       [(i,j) for i in range(t) for j in p]+list(combinations(p,2)))
                 for p in permutations(extra))


def encode(mask, bits):
    return sum(1 << j for j,b in enumerate(bits) if mask & b)


def square_code(mask,t,side):
    return min(encode(mask,bits) for bits in flag_code_edges(t,side))


def enumerate_coefficients(witnesses):
    groups=orbit_partition()
    terms,denom=objective_terms()
    names=set()
    for rows in witnesses.values():
        for key, value in rows:
            require(type(value) is int and value>=0, "negative multiplier")
            if key[0]=='q':
                names.add(('q',key[1],key[2],tuple(key[3])))
            else:
                names.add(tuple(key))
    structural=sorted((n for n in names if n[0]=='h'))
    squares=sorted((n for n in names if n[0]=='q'))
    generic=sorted((n for n in names if n[0] in ('s','sR')))
    # Integer features are summed over the distinct labelings of each orbit.
    active_by_type=defaultdict(list)
    for key in structural:
        _,t,r,sub,j=key
        active_by_type[t,r].append(key)
    sq_by_type=defaultdict(list)
    for key in squares:
        sq_by_type[key[1],key[2]].append(key)
    rootbits={t:tuple(BIT[i,j] for i,j in combinations(range(t),2)) for t in (0,1,2,3,4)}
    sqtypes=sorted({k[1] for k in squares})
    codes={t:sorted({square_code(mask,t,0) for mask in range(1<<15)}) for t in sqtypes}
    indices={t:{code:i for i,code in enumerate(codes[t])} for t in sqtypes}
    for _,t,_,vec in squares:
        require(len(vec)==len(codes[t]), "wrong square dimension")
    raw=[]
    for group in groups:
        totals=defaultdict(int)
        for mask in group:
            adj=[[0]*6 for _ in range(6)]
            for bit,i,j in EDGE_BITS:
                if mask&bit:
                    adj[i][j]=adj[j][i]=1
            q2=adj[0][1]
            q3=q2*adj[0][2]*adj[1][2]
            cl=(0,0,q2,q3,q3*adj[0][3]*adj[1][3]*adj[2][3])
            values={}
            for v in range(2,6):
                d2=adj[0][v]+adj[1][v]
                values['B',v]=int(d2==0)
                values['D',v]=int(d2==1)
                if v>=3:
                    nc=3-d2-adj[2][v]
                    values['I',v]=int(nc==3)
                    values['Z',v]=comb(nc,2)
                    values['Y',v]=max(0,nc-1)
                if v>=4:
                    values['U',v]=comb(4-sum(adj[i][v] for i in range(4)),2)
            for h,expr in enumerate(terms,1):
                val=0
                for n,fs,coef in expr:
                    if cl[n]:
                        prod=coef
                        for i,f in enumerate(fs):
                            prod*=values[f,n+i]
                        val+=prod
                totals['g'+str(h)] += val
            totals['edge']+=q2
            for t in (0,1,2,3,4):
                root=encode(mask,rootbits[t])
                totals['cond',t,root]+=1
                totals['edgeR',t,root]+=adj[t][t+1]
                rowkeys=active_by_type[t,root]
                if rowkeys:
                    cx=sum(adj[i][t]<<i for i in range(t))
                    cy=sum(adj[i][t+1]<<i for i in range(t))
                    for key in rowkeys:
                        ss=key[3]
                        if (ss>>cx)&1:
                            totals['x',key]+=1
                            totals['y',key]+=((ss>>cy)&1)*adj[t][t+1]
                sqkeys=sq_by_type[t,root]
                if sqkeys:
                    i=indices[t][square_code(mask,t,0)]
                    j=indices[t][square_code(mask,t,1)]
                    for key in sqkeys:
                        totals[key]+=key[3][i]*key[3][j]
        raw.append((len(group),group[0],totals))
    return raw,denom


@lru_cache(None)
def cost(j,lo,hi):
    v=F(j,20)
    # Max of convex function over an interval is at an endpoint.
    kp=max(2*ZETA*a*v+(v*v+(1-a)**2)/2 for a in (lo,hi))
    w=1-lo
    b1=min(v,2*w)
    b2=min(v,6*w)
    # Integral of the inverse slope of the peeling density bound.
    peel=(2*ZETA*hi*v + w*b1+b1*b1/2
          +3*w*(b2-b1)/2+3*(b2*b2-b1*b1)/8
          +3*w*(v-b2)/5+9*(v*v-b2*b2)/20)
    return min(kp,peel)


def prepare(raw,denom,rows):
    mixed=dict((key[0],mult) for key,mult in rows if key[0] in ('g1','g2'))
    require(mixed.get('g1',0)+mixed.get('g2',0)==SCALE, "convex objective mixture")
    prepared=[]
    for size,rep,t in raw:
        base=F(sum(mult*t[name] for name,mult in mixed.items()),denom)
        costs=defaultdict(int)
        for key,mult in rows:
            name=key[0]
            if name=='q':
                _,k,r,vec=key
                base-=F(mult*t['q',k,r,tuple(vec)],10000)
            elif name=='h':
                _,k,r,sub,j=key
                base-=mult*(t['y',tuple(key)]-F(j,20)*t['x',tuple(key)])
                costs[j]+=mult*t['cond',k,r]
            elif name=='s':
                threshold=F(str(key[1]))
                base-=mult*(t['edge']-threshold*size)
            elif name=='sR':
                _,k,r=key
                threshold=next(F(str(n[1])) for n,_ in rows if n[0]=='s')
                base-=mult*(t['edgeR',k,r]-threshold*t['cond',k,r])
        prepared.append((base/(SCALE*size),[(j,F(u,SCALE*size)) for j,u in costs.items() if u],rep))
    return prepared


def lower(rows,lo,hi):
    return min((base-sum(u*cost(j,lo,hi) for j,u in cs),rep) for base,cs,rep in rows)


def palette_budget():
    # A fixed rational schedule. h=1/10^6, R_T<=1/10^6 by (1-h)^m < 1/2 for m=1/h.
    h=F(1,10**6)
    require(F(1,2**20)<h,"residual scale")
    # Start lists, replenish using the decreasing list sizes, finish greedily.
    # ln(1/(1-h)) <= h/(1-h). Cost <= p + 2h/(1-h) + R_T + o(1).
    require(2*h/(1-h)+h<F(1,300000),"rational palette overhead")
    small_h=F(1,10**14)
    require(F(1,2**50)<small_h and 2*small_h/(1-small_h)+small_h<F(1,10**12),
            'uniform small-alpha schedule')
    return 2*h/(1-h)+h


# Sparse rational dual witnesses. Scalar multipliers are in units of 10^-8.
WITNESSES = {
    'A': [
        [['h', 2, 0, 15, 15], 682634],
        [['h', 4, 11, 1, 5], 87684422],
        [['h', 4, 63, 1, 5], 140637268],
        [['h', 3, 0, 127, 15], 26234868],
        [['h', 3, 3, 131, 16], 6203610],
        [['h', 4, 0, 27031, 15], 2823069],
        [['h', 4, 3, 131, 14], 95108768],
        [['h', 4, 7, 3, 14], 98224264],
        [['h', 4, 11, 105, 5], 14771523],
        [['h', 4, 31, 1, 16], 110853782],
        [['h', 3, 0, 183, 15], 20525368],
        [['h', 3, 3, 233, 13], 37133867],
        [['h', 4, 1, 2459, 15], 85300541],
        [['h', 4, 3, 107, 10], 15717182],
        [['h', 4, 11, 511, 15], 102608137],
        [['h', 4, 11, 119, 5], 24505023],
        [['h', 4, 15, 131, 15], 63336367],
        [['h', 4, 30, 32769, 16], 31878084],
        [['h', 4, 63, 279, 5], 57881214],
        [['h', 3, 3, 63, 14], 63569337],
        [['h', 4, 1, 59263, 15], 18562305],
        [['h', 4, 3, 10303, 13], 100753938],
        [['h', 4, 15, 535, 14], 273020379],
        [['q', 4, 3, [-70, 46, 36, 0, 36, 0, 0, 0, 0, 15, 0, 9, 0, 9, 0, 0]], 12300898],
        [['q', 4, 12, [-83, 0, 0, 0, 0, 0, 40, 0, 0, 40, 0, 0, 0, 0, 0, 5]], 41959471],
        [['q', 2, 1, [63, 0, 0, 0, -30, 0, 0, 0, 0, 0, -71, 0, 0, 0, 0, 0, 0, 0, 0, 2]], 332415],
        [['g1'], 98854441],
        [['g2'], 1145559],
    ],
    'B': [
        [['h', 4, 0, 279, 15], 29008],
        [['h', 4, 1, 1, 4], 47566082],
        [['h', 4, 11, 1, 4], 99187722],
        [['h', 4, 63, 1, 5], 69346708],
        [['h', 3, 0, 127, 15], 16482281],
        [['h', 4, 1, 7, 4], 2375009],
        [['h', 4, 1, 2179, 4], 46142361],
        [['h', 4, 3, 235, 14], 222283760],
        [['h', 4, 11, 32895, 4], 9889175],
        [['h', 4, 31, 2177, 6], 306890371],
        [['h', 4, 63, 383, 5], 103486610],
        [['q', 2, 1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -71, 0, 71, 0]], 24363037],
        [['h', 3, 0, 31, 15], 3680664],
        [['h', 3, 3, 127, 11], 107999916],
        [['h', 4, 1, 40959, 15], 18310542],
        [['h', 4, 1, 40673, 4], 7100724],
        [['h', 4, 3, 43197, 11], 4955636],
        [['h', 4, 15, 703, 15], 258445195],
        [['h', 4, 63, 5737, 5], 31362677],
        [['q', 2, 1, [0, 22, -53, -22, 0, 0, -35, 53, 35, 0, 0, 12, -19, -12, 0, 0, -1, 19, 1, 0]], 5568131],
        [['q', 4, 3, [29, 52, -3, -32, -3, -32, 22, -62, 0, 0, 0, -2, 0, -2, 0, -4]], 71494824],
        [['q', 4, 3, [25, -30, -9, -55, -9, -55, -35, 32, 0, 0, 0, 5, 0, 5, 0, 0]], 48562597],
        [['q', 4, 12, [0, 35, -35, 0, -35, 0, -50, 0, 35, 50, 0, 0, 0, 0, 0, 0]], 151344727],
        [['q', 2, 0, [19, 19, 0, 19, 0, 20, 0, 0, 0, 0, -53, 0, -53, 0, 0, 0, 0, -53, 0, 0]], 155338211],
        [['q', 2, 1, [86, 0, 0, 0, -43, 0, 0, 0, 0, 0, -27, 0, 0, 0, 0, 0, 0, 0, 0, 3]], 14828163],
        [['h', 3, 0, 191, 15], 53401470],
        [['h', 3, 3, 23, 8], 66633104],
        [['h', 4, 3, 59543, 13], 9677666],
        [['h', 4, 7, 43691, 9], 39672350],
        [['h', 4, 11, 32361, 4], 21681225],
        [['h', 4, 15, 54653, 10], 62774909],
        [['h', 4, 31, 287, 7], 173497063],
        [['h', 4, 63, 26755, 5], 21820734],
        [['q', 4, 3, [-62, 29, 17, 3, 17, 3, -6, 65, 0, 0, -2, 14, -2, 14, -2, 1]], 64228137],
        [['q', 2, 1, [84, -9, -1, -9, -40, -1, 0, -1, 0, 2, -33, 0, 1, 0, -3, 0, 4, 1, 4, 0]], 27883110],
        [['g2'], 100000000],
    ],
    'C': [
        [['h', 3, 0, 23, 15], 18435091],
        [['h', 4, 1, 1, 3], 37064594],
        [['h', 4, 11, 385, 15], 6220950],
        [['h', 4, 7, 3, 14], 34322105],
        [['h', 4, 11, 1, 4], 67988854],
        [['h', 4, 63, 1, 5], 128643702],
        [['q', 4, 12, [0, 0, 0, 0, 0, 0, 71, 0, 0, -71, 0, 0, 0, 0, 0, 0]], 39491660],
        [['h', 3, 0, 127, 15], 17283703],
        [['h', 4, 1, 3, 3], 39880576],
        [['h', 4, 3, 193, 14], 41196787],
        [['h', 4, 15, 32899, 13], 65997052],
        [['h', 4, 30, 9, 7], 187871448],
        [['q', 4, 3, [13, 0, 0, -38, 0, -38, -81, 20, 0, 0, 0, 0, 0, 0, 0, 0]], 223274417],
        [['q', 4, 7, [0, -11, 0, 57, 0, 57, 0, 0, 0, 57, 0, 0, 0, 0, 0, 0]], 28580668],
        [['q', 4, 15, [0, 0, 0, 0, 0, 0, 0, -71, 0, 0, 0, 0, 0, 0, 71, 0]], 39423745],
        [['h', 3, 3, 107, 9], 42763897],
        [['h', 4, 31, 32783, 13], 3185555],
        [['h', 4, 63, 30591, 5], 96688277],
        [['q', 2, 1, [0, -33, 2, 33, 0, 0, 6, -2, -6, 0, 0, 0, 5, 0, 0, 0, 62, -5, -62, 0]], 961682],
        [['q', 4, 3, [14, -81, 0, -36, 0, -36, 0, 24, 0, 0, 0, 0, 0, 0, 0, -7]], 63019972],
        [['q', 4, 31, [39, -10, -10, -73, 0, 0, 0, 9, 0, 0, 0, 9, 0, 28, 28, -33]], 125466246],
        [['h', 3, 3, 191, 16], 57566204],
        [['h', 4, 1, 65249, 3], 28797737],
        [['h', 4, 3, 32959, 12], 151650823],
        [['h', 4, 13, 15, 16], 118192244],
        [['h', 4, 31, 10383, 10], 159791107],
        [['h', 4, 63, 27135, 5], 816047],
        [['q', 2, 1, [0, 6, -20, -6, 0, 0, 57, 20, -57, 0, 0, -30, 5, 30, 0, 0, 19, -5, -19, 0]], 56347243],
        [['q', 4, 1, [0, -27, 27, 0, 0, 31, -31, 0, 0, 31, -31, 0, 0, 48, -48, 0]], 5418643],
        [['q', 4, 3, [38, 1, 15, -49, 15, -49, 0, -42, 0, -22, 0, -23, 0, -23, 0, 0]], 111151934],
        [['q', 4, 12, [0, 35, -35, 0, -35, 0, -50, 0, 35, 50, 0, 0, 0, 0, 0, 0]], 67436195],
        [['q', 4, 13, [63, 16, 16, -74, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], 192360710],
        [['q', 2, 0, [19, 19, 0, 19, 0, 20, 0, 0, 0, 0, -53, 0, -53, 0, 0, 0, 0, -53, 0, 0]], 148119447],
        [['h', 3, 0, 247, 15], 36982999],
        [['h', 3, 3, 59, 9], 42993719],
        [['h', 4, 1, 1919, 15], 23568282],
        [['h', 4, 3, 33519, 14], 76719892],
        [['h', 4, 7, 5187, 7], 13707055],
        [['h', 4, 11, 26729, 4], 70022619],
        [['h', 4, 13, 40687, 16], 5957600],
        [['h', 4, 15, 11263, 10], 155140018],
        [['q', 2, 1, [67, -8, -14, -8, -33, -35, 6, -14, 6, -8, -23, 13, -3, 13, -2, -21, -25, -3, -25, 2]], 64493630],
        [['g2'], 100000000],
    ],
    'D': [
        [['h', 3, 0, 23, 16], 8117112],
        [['h', 4, 1, 1, 3], 4941829],
        [['q', 4, 12, [0, 0, 0, 0, 0, 0, -71, 0, 0, 71, 0, 0, 0, 0, 0, 0]], 5902873],
        [['h', 3, 0, 127, 16], 30890571],
        [['h', 3, 3, 3, 15], 1241253],
        [['h', 4, 0, 6015, 16], 21363974],
        [['h', 4, 1, 7, 3], 80139597],
        [['h', 4, 3, 1, 15], 3601300],
        [['h', 3, 3, 107, 15], 11436743],
        [['h', 4, 7, 16387, 10], 26434781],
        [['h', 4, 11, 32895, 4], 37167614],
        [['h', 4, 30, 9, 7], 138004928],
        [['h', 4, 63, 279, 5], 25775634],
        [['q', 2, 0, [0, 0, 0, 0, 0, 0, 0, 0, 0, -98, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0]], 11894667],
        [['q', 4, 3, [-38, 68, 0, 11, 0, 11, 30, 53, 0, 0, 0, 0, 0, 0, 0, 0]], 113254794],
        [['h', 3, 3, 191, 11], 16974985],
        [['h', 4, 1, 36857, 16], 2471262],
        [['h', 4, 1, 34403, 3], 19503799],
        [['h', 4, 3, 32959, 13], 68830200],
        [['h', 4, 11, 447, 16], 13129222],
        [['h', 4, 13, 9, 15], 8693597],
        [['h', 4, 15, 16447, 17], 17834853],
        [['h', 4, 63, 26753, 5], 12325098],
        [['q', 2, 0, [-12, -11, 3, -11, -18, -13, 2, 3, 2, 11, 32, 34, 31, 34, 3, 2, 6, 31, 6, 60]], 378200208],
        [['q', 2, 1, [0, 7, 20, -7, 0, 0, 61, -20, -61, 0, 0, -8, 4, 8, 0, 0, 27, -4, -27, 0]], 21124604],
        [['q', 4, 3, [-59, -1, 8, 22, 8, 22, -42, 60, 0, 0, 0, 0, 0, 0, 0, 0]], 58864873],
        [['q', 4, 11, [0, 0, 0, -68, 0, 73, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0]], 33711670],
        [['q', 4, 31, [-6, 0, 0, 69, 0, 0, 0, 0, 0, 0, 0, 0, -44, 30, 30, -39]], 89492734],
        [['h', 3, 3, 127, 15], 33483962],
        [['h', 4, 0, 31223, 16], 12052140],
        [['h', 4, 7, 16663, 11], 8942569],
        [['h', 4, 11, 38401, 4], 88137902],
        [['h', 4, 11, 6123, 16], 4857579],
        [['h', 4, 13, 29255, 16], 341848433],
        [['h', 4, 15, 38677, 14], 25939937],
        [['h', 4, 63, 30319, 5], 81887697],
        [['q', 2, 1, [0, 37, 3, -37, 0, 0, -50, -3, 50, 0, 0, -32, 7, 32, 0, 0, -10, -7, 10, 0]], 1426423],
        [['q', 2, 1, [0, 0, 69, 0, 0, 0, 5, -69, -5, 0, 0, 2, 0, -2, 0, 0, -15, 0, 15, 0]], 74777083],
        [['q', 2, 1, [0, -2, 2, 2, 0, 0, -40, -2, 40, 0, 0, 56, -15, -56, 0, 0, 1, 15, -1, 0]], 60170880],
        [['q', 4, 1, [0, 34, -34, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -62, 62, 0]], 137073938],
        [['q', 4, 3, [36, -49, 8, -26, 8, -26, -10, 35, 0, -59, 0, 4, 0, 4, 0, 0]], 62182270],
        [['q', 4, 12, [0, -35, 35, 0, 35, 0, 50, 0, -35, -50, 0, 0, 0, 0, 0, 0]], 140357491],
        [['q', 4, 15, [-58, 0, 0, 0, 0, 0, 0, 3, 11, 75, 9, 0, 9, 0, 0, 25]], 34390090],
        [['q', 4, 31, [70, 0, 0, -5, 0, 0, 0, -50, 0, 0, 0, -50, 0, 0, 0, 8]], 212985702],
        [['h', 3, 3, 43, 8], 16812846],
        [['h', 4, 1, 27583, 16], 113644122],
        [['h', 4, 3, 33193, 8], 28436452],
        [['h', 4, 7, 43139, 10], 105392835],
        [['h', 4, 7, 60075, 15], 24701790],
        [['h', 4, 11, 26729, 4], 9777193],
        [['h', 4, 15, 16107, 11], 322887047],
        [['h', 4, 31, 30591, 5], 60762925],
        [['h', 4, 63, 135, 5], 104309513],
        [['q', 2, 1, [0, 21, 1, -21, 0, 0, -19, -1, 19, 0, 0, -2, 4, 2, 0, 0, -65, -4, 65, 0]], 45240424],
        [['q', 2, 1, [-86, 0, 0, 0, 41, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, -1]], 39968124],
        [['g2'], 100000000],
    ],
    'E': [
        [['h', 3, 0, 23, 16], 5775265],
        [['h', 4, 1, 1, 3], 53736446],
        [['h', 4, 11, 1, 3], 93336925],
        [['h', 3, 0, 127, 16], 38697622],
        [['h', 3, 0, 183, 16], 34893934],
        [['h', 4, 1, 2179, 3], 31356316],
        [['h', 4, 3, 195, 12], 129449172],
        [['h', 4, 7, 555, 11], 61597688],
        [['h', 4, 30, 2177, 10], 116956135],
        [['h', 4, 31, 2185, 14], 133713592],
        [['h', 4, 63, 4471, 4], 51116732],
        [['q', 2, 1, [0, 22, 28, -22, 0, 0, -1, -28, 1, 0, 0, 0, -54, 0, 0, 0, -29, 54, 29, 0]], 41494184],
        [['q', 4, 7, [0, -67, 0, -13, 0, -13, 0, 0, 0, -13, 0, 0, 0, 0, 0, 71]], 45956400],
        [['q', 4, 15, [-71, 0, 0, 0, 0, 0, 0, 71, 0, 0, 0, 0, 0, 0, 0, 0]], 33581036],
        [['h', 4, 3, 169, 16], 10871340],
        [['h', 4, 15, 641, 12], 92785287],
        [['h', 4, 63, 26753, 4], 12081913],
        [['q', 2, 1, [70, 3, 1, 3, -50, 0, -20, 1, -20, 3, 6, 0, -10, 0, -22, 1, 5, -10, 5, 33]], 9400051],
        [['q', 4, 31, [-38, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, -54, 24, 24, 66]], 37892352],
        [['h', 3, 3, 191, 15], 95885736],
        [['h', 4, 1, 30591, 16], 5442857],
        [['h', 4, 1, 61441, 3], 6330028],
        [['h', 4, 15, 1023, 16], 133732551],
        [['h', 4, 63, 2179, 4], 124535149],
        [['q', 4, 12, [0, 35, -35, 0, -35, 0, -50, 1, 35, 50, 0, -1, 0, -1, 1, 0]], 179285360],
        [['q', 4, 31, [-70, 0, 0, 62, 18, 0, 0, 0, 18, 0, 0, 0, 0, -3, -3, 25]], 115664949],
        [['h', 3, 3, 109, 6], 31889321],
        [['h', 4, 0, 65535, 16], 1454988],
        [['h', 4, 7, 279, 7], 51100451],
        [['h', 4, 15, 49045, 15], 27047404],
        [['h', 4, 63, 5867, 4], 66213954],
        [['q', 2, 0, [-19, -19, 13, -19, -1, -20, 6, 13, 6, 9, 49, 14, 50, 14, 4, 6, 5, 50, 5, 12]], 223375548],
        [['q', 4, 31, [1, 0, 0, -42, 0, 0, 0, -8, 0, 0, 0, -8, 0, -46, -46, 62]], 112278380],
        [['q', 2, 1, [82, 0, 0, 0, -51, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 26]], 28956152],
        [['g2'], 100000000],
    ],
    'F': [
        [['h', 4, 63, 1, 5], 82921997],
        [['h', 3, 0, 127, 16], 21463829],
        [['h', 4, 0, 6015, 16], 9333474],
        [['h', 3, 0, 247, 16], 43757986],
        [['h', 4, 3, 195, 10], 35948416],
        [['h', 4, 30, 2185, 11], 86950423],
        [['h', 4, 31, 2185, 13], 117259506],
        [['h', 4, 63, 831, 5], 67972956],
        [['h', 4, 63, 831, 4], 54974846],
        [['q', 2, 1, [0, 0, -46, 0, 0, 0, -1, 46, 1, 0, 0, 0, -1, 0, 0, 0, 54, 1, -54, 0]], 5940704],
        [['q', 2, 1, [0, 8, 0, -8, 0, 0, 68, 0, -68, 0, 0, 0, -17, 0, 0, 0, 1, 17, -1, 0]], 49255295],
        [['q', 4, 3, [-53, 74, 0, 0, 0, 0, 33, 25, 0, 0, 0, 0, 0, 0, 0, 0]], 6891848],
        [['q', 4, 15, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 51, -86]], 229586453],
        [['q', 4, 31, [0, 0, 0, -1, 0, 0, 0, -50, 0, 0, 0, -50, 71, 0, 0, 0]], 293777581],
        [['h', 4, 1, 2463, 16], 18265811],
        [['h', 4, 1, 2177, 3], 39820619],
        [['h', 4, 3, 43, 12], 91315907],
        [['h', 4, 7, 3, 5], 50549189],
        [['h', 4, 11, 127, 4], 63406965],
        [['q', 4, 3, [-52, 0, 0, 60, 0, 60, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0]], 12842754],
        [['h', 3, 3, 191, 16], 36047602],
        [['h', 4, 3, 32959, 12], 32363089],
        [['h', 4, 7, 33599, 17], 35552013],
        [['h', 4, 11, 5641, 4], 45985675],
        [['h', 4, 15, 16063, 15], 180509299],
        [['h', 4, 31, 26215, 12], 96972712],
        [['h', 4, 63, 24583, 5], 23423516],
        [['q', 2, 0, [16, 16, -21, 16, 4, 17, -24, -21, -24, -2, -40, -14, -41, -14, 3, -24, -21, -41, -21, -15]], 200457326],
        [['q', 4, 3, [-54, 15, 6, 13, 6, 13, -43, 58, 0, 36, 0, 0, 0, 0, 0, 0]], 90245548],
        [['q', 4, 3, [0, 0, 0, -71, 0, 71, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], 99893877],
        [['h', 3, 3, 127, 14], 56613712],
        [['h', 4, 1, 38783, 16], 43344463],
        [['h', 4, 1, 34403, 3], 53912237],
        [['h', 4, 3, 34943, 9], 106027150],
        [['h', 4, 7, 16107, 13], 38337412],
        [['h', 4, 13, 60591, 16], 65212975],
        [['h', 4, 63, 32489, 5], 5671212],
        [['q', 2, 0, [-17, -18, -16, -18, -21, -18, 3, -16, 3, 0, 44, -25, 45, -25, 10, 7, 12, 45, 12, 5]], 48766970],
        [['q', 4, 12, [0, 34, -34, 0, -34, 0, -52, 0, 34, 52, 0, 0, 0, 0, 0, 0]], 144786675],
        [['q', 2, 1, [-87, -5, 1, -5, 40, 1, 1, 1, 1, 2, 24, 1, 0, 1, 3, 6, 4, 0, 4, -3]], 39338915],
        [['g2'], 100000000],
    ],
    'G': [
        [['s', '0.28'], 32856855],
        [['sR', 3, 0], 12451805],
        [['sR', 4, 0], 1154666],
        [['sR', 3, 3], 16712126],
        [['q', 4, 31, [0, 0, 0, -18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 98]], 858105],
        [['g1'], 59060508],
        [['g2'], 40939492],
    ],
    'H': [
        [['s', '0.5'], 29448520],
        [['sR', 3, 0], 7254384],
        [['sR', 4, 0], 7483575],
        [['sR', 3, 3], 21189275],
        [['sR', 3, 1], 12700496],
        [['sR', 4, 31], 1935780],
        [['q', 0, 0, [38, -78, -43, 26]], 1963961],
        [['g1'], 95692661],
        [['g2'], 4307339],
    ],
    'I': [
        [['h', 4, 63, 1, 4], 35008403],
        [['h', 4, 63, 1, 5], 12782098],
        [['h', 4, 0, 6015, 16], 20676963],
        [['h', 4, 1, 2179, 3], 10156326],
        [['h', 4, 30, 2185, 6], 124676687],
        [['h', 4, 31, 9, 13], 46261049],
        [['h', 4, 63, 279, 4], 111284708],
        [['q', 4, 7, [0, 70, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, -71]], 27745904],
        [['h', 3, 3, 191, 13], 110631489],
        [['h', 4, 1, 2457, 16], 15054969],
        [['h', 4, 11, 5663, 4], 50276325],
        [['h', 4, 15, 5437, 10], 182501216],
        [['h', 4, 63, 10375, 4], 35835818],
        [['q', 2, 0, [18, 17, -14, 17, -19, 19, 2, -14, 2, 6, -48, -25, -46, -25, -7, 0, 0, -46, 0, 8]], 246043096],
        [['q', 2, 1, [0, -29, 38, 29, 0, 0, 22, -38, -22, 0, 0, -4, 2, 4, 0, 0, -47, -2, 47, 0]], 6807075],
        [['q', 2, 1, [0, 4, -37, -4, 0, 0, 57, 37, -57, 0, 0, 17, 2, -17, 0, 0, -6, -2, 6, 0]], 11712740],
        [['h', 3, 0, 255, 16], 32558644],
        [['h', 3, 3, 123, 12], 49172423],
        [['h', 4, 1, 28959, 16], 84059910],
        [['h', 4, 1, 61443, 3], 83730486],
        [['h', 4, 11, 1, 4], 50494886],
        [['h', 4, 63, 5871, 5], 55191678],
        [['q', 4, 3, [27, -73, 0, -17, 0, -17, -38, 42, 0, -13, 0, 4, 0, 4, 3, 4]], 76812275],
        [['q', 4, 12, [0, -35, 35, 0, 35, 0, 50, 1, -35, -50, 0, -1, 0, -1, 1, 0]], 177351014],
        [['q', 4, 31, [71, 0, 0, -11, 0, 0, 0, -47, 0, 0, 0, -47, 0, 2, 2, -19]], 35619972],
        [['h', 4, 0, 3007, 16], 27882715],
        [['h', 4, 1, 26495, 16], 33736450],
        [['h', 4, 13, 37455, 16], 83828292],
        [['q', 2, 1, [83, 0, 0, 0, -50, 0, 0, 0, 0, 0, -9, 0, 0, 0, 0, 0, 0, 0, 0, 22]], 36385751],
        [['g2'], 100000000],
    ],
    'J': [
        [['h', 3, 0, 23, 16], 6769529],
        [['h', 4, 1, 1, 3], 71656915],
        [['q', 4, 12, [0, 0, 0, 0, 0, 0, -71, 0, 0, 71, 0, 0, 0, 0, 0, 0]], 36512346],
        [['h', 4, 63, 1, 4], 47760621],
        [['h', 4, 63, 1, 5], 20467870],
        [['h', 3, 0, 127, 16], 12676327],
        [['h', 4, 0, 27127, 16], 530826],
        [['h', 4, 3, 195, 10], 121052977],
        [['h', 4, 63, 383, 5], 110095316],
        [['q', 4, 3, [-51, 76, 0, 1, 0, 1, 32, 25, 0, 0, 0, 0, 0, 0, 0, 0]], 34572598],
        [['h', 4, 1, 2463, 16], 75386381],
        [['h', 4, 1, 2177, 3], 22443155],
        [['h', 4, 3, 32939, 15], 162044578],
        [['h', 4, 11, 127, 4], 40074742],
        [['h', 4, 15, 701, 13], 55794933],
        [['h', 4, 30, 8, 4], 74231999],
        [['h', 4, 63, 26753, 4], 29970295],
        [['q', 2, 1, [0, -6, 69, 6, 0, 0, 2, -69, -2, 0, 0, -12, 2, 12, 0, 0, 1, -2, -1, 0]], 10237312],
        [['q', 2, 1, [0, 1, 1, -1, 0, 0, -64, -1, 64, 0, 0, -1, 30, 1, 0, 0, 4, -30, -4, 0]], 48298811],
        [['q', 4, 3, [-52, 0, 0, 58, 0, 58, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0]], 182305861],
        [['q', 4, 7, [-32, 80, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 3, -51, 0]], 108959378],
        [['q', 4, 31, [-56, 0, 0, -10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 82]], 10509530],
        [['h', 3, 3, 191, 15], 38915956],
        [['h', 4, 1, 30591, 16], 96495262],
        [['h', 4, 3, 10367, 11], 140986950],
        [['h', 4, 11, 5641, 4], 69151111],
        [['h', 4, 15, 49047, 17], 167952792],
        [['h', 4, 31, 28393, 13], 105130574],
        [['h', 4, 63, 7915, 5], 30570013],
        [['q', 2, 0, [-16, -17, -8, -17, -4, -18, 18, -8, 18, 0, 43, 8, 43, 8, 44, 19, 6, 43, 6, 4]], 171997040],
        [['q', 4, 12, [0, 35, -35, 0, -35, 0, -50, 0, 35, 50, 0, 0, 0, 0, 0, 0]], 84968876],
        [['h', 3, 3, 127, 14], 90685540],
        [['h', 4, 0, 32767, 16], 54166208],
        [['h', 4, 1, 34809, 16], 22059377],
        [['h', 4, 3, 65001, 11], 46093031],
        [['q', 2, 0, [20, 19, -4, 19, -7, 21, -4, -4, -4, -3, -50, -13, -51, -13, 16, -4, -5, -51, -5, -3]], 48500244],
        [['q', 2, 1, [-87, 9, 1, 9, 42, 2, 1, 1, 1, 0, 22, 0, 0, 0, -1, -2, 0, 0, 0, -5]], 38351231],
        [['g2'], 100000000],
    ],
    'K': [
        [['h', 3, 0, 23, 16], 3265465],
        [['h', 4, 1, 1, 3], 26940396],
        [['q', 4, 12, [0, 0, 0, 0, 0, 0, -71, 0, 0, 71, 0, 0, 0, 0, 0, 0]], 56340527],
        [['h', 4, 63, 1, 5], 79044359],
        [['h', 3, 0, 127, 16], 65695582],
        [['h', 4, 1, 7, 3], 27597563],
        [['h', 3, 3, 67, 8], 48081651],
        [['h', 4, 1, 2179, 3], 40189842],
        [['h', 4, 3, 195, 10], 69495660],
        [['h', 4, 31, 2185, 14], 96527842],
        [['h', 4, 63, 383, 5], 10144136],
        [['h', 4, 63, 383, 4], 57500875],
        [['q', 4, 3, [-53, 75, 0, 0, 0, 0, 33, 25, 0, 0, 0, 0, 0, 0, 0, 0]], 44900060],
        [['q', 4, 30, [0, 0, 0, 10, 0, 0, 0, 50, 0, 0, 0, 50, -10, -50, -50, 0]], 203693890],
        [['q', 4, 31, [0, 0, 0, -2, 0, 0, 0, -50, 0, 0, 0, -50, 71, 0, 0, 0]], 238093963],
        [['h', 3, 3, 43, 12], 9583711],
        [['h', 4, 0, 33047, 16], 5715062],
        [['h', 4, 1, 2463, 16], 12838045],
        [['h', 4, 3, 43, 13], 55646140],
        [['h', 4, 7, 26753, 5], 87356828],
        [['h', 4, 11, 127, 4], 24755384],
        [['h', 4, 15, 49193, 9], 8586001],
        [['h', 4, 63, 27031, 5], 4483686],
        [['q', 4, 15, [0, 0, 0, 0, 0, 0, 0, -16, 0, -68, 0, 0, 0, 0, 0, 72]], 72916627],
        [['q', 4, 31, [-68, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 74]], 26815076],
        [['h', 3, 3, 191, 13], 5077595],
        [['h', 4, 3, 32959, 12], 15243882],
        [['h', 4, 7, 33047, 13], 2878986],
        [['h', 4, 11, 5641, 4], 30211722],
        [['h', 4, 13, 591, 16], 92352499],
        [['h', 4, 15, 5823, 16], 269439642],
        [['h', 4, 30, 36873, 14], 6753442],
        [['h', 4, 31, 28673, 13], 625198],
        [['h', 4, 63, 2183, 5], 83358141],
        [['q', 2, 1, [0, 1, -52, -1, 0, 0, -6, 52, 6, 0, 0, 10, 43, -10, 0, 0, -18, -43, 18, 0]], 16028853],
        [['q', 4, 1, [0, -40, 40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 58, -58, 0]], 40469138],
        [['q', 4, 3, [-49, 4, 7, 16, 7, 16, -52, 59, 0, 29, 0, 0, 0, 0, 0, 0]], 109324317],
        [['q', 4, 3, [0, 0, 0, 71, 0, -71, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], 128032219],
        [['q', 4, 30, [71, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, -70]], 44691045],
        [['h', 3, 3, 127, 14], 60200033],
        [['h', 4, 1, 37151, 16], 29922161],
        [['h', 4, 3, 33387, 9], 58637968],
        [['h', 4, 7, 22123, 14], 17520186],
        [['h', 4, 11, 59415, 4], 56604109],
        [['h', 4, 13, 61167, 16], 251979488],
        [['h', 4, 15, 47999, 11], 224893124],
        [['h', 4, 31, 26495, 11], 43022623],
        [['q', 2, 1, [0, -30, 57, 30, 0, 0, 23, -57, -23, 0, 0, -13, 14, 13, 0, 0, -4, -14, 4, 0]], 22758177],
        [['q', 4, 12, [0, 35, -35, 0, -35, 0, -50, 0, 35, 50, 0, 0, 0, 0, 0, 0]], 42294406],
        [['q', 2, 0, [-20, -20, 2, -20, 3, -21, 0, 2, 0, 1, 52, 12, 52, 12, 3, -2, 3, 52, 3, 4]], 163341929],
        [['q', 2, 1, [-87, -4, 0, -4, 41, 1, 0, 0, 0, 3, 23, -1, 1, -1, 2, 5, 8, 1, 8, -5]], 38698404],
        [['g2'], 100000000],
    ],
}


def run_certificates():
    raw,denom=enumerate_coefficients(WITNESSES)
    rows={label:prepare(raw,denom,ws) for label,ws in WITNESSES.items()}
    for key,threshold in [('G',F('0.13009')),('H',F('0.21809'))]:
        value,rep=lower(rows[key],F(0),F(0))
        require(value>threshold,'generic certificate '+key)
        print('general',key,'>=',decimal_down(value),'limiting six-vertex mask',rep)
    leaves=[]
    def cover(a,b,depth=0):
        best,key,rep=max((val,key,rep) for key in 'ABCDEFIJK'
                         for val,rep in [lower(rows[key],a,b)])
        margin=best-ZETA*b
        if margin>F(1,100000):
            leaves.append((margin,a,b,key,rep))
            return
        require(depth<16,f"uncovered {a} .. {b}; margin {margin}")
        mid=(a+b)/2
        cover(a,mid,depth+1)
        cover(mid,b,depth+1)
    cover(F(3,4),F(1))
    worst=min(leaves)
    print('Reed coefficient',ZETA,'covered',len(leaves),'adjacent intervals')
    print('weakest accepted interval',str(worst[1]),str(worst[2]),'witness',worst[3],
          'mask',worst[4],'exact margin',str(worst[0]),'>=',decimal_down(worst[0]))
    by_ratio=min(leaves,key=lambda item:item[0]/item[2])
    print('weakest step-curve ratio at alpha',by_ratio[2],'=',ZETA+by_ratio[0]/by_ratio[2])
    require(worst[0]>palette_budget(),"palette costs outside margin")
    for a in map(F, ['3/4','19/20','24/25','49/50','1']):
        val,key=max((lower(rows[key],a,a)[0],key) for key in 'ABCDEFIJK')
        print('alpha',a,'six-vertex savings >=',decimal_down(val,8),'witness',key)
    return rows


def graph(n,adjacent):
    rows=[0]*n
    for i,j in combinations(range(n),2):
        if adjacent(i,j):
            rows[i]|=1<<j
            rows[j]|=1<<i
    return rows


def induced(rows,vertices):
    return graph(len(vertices),lambda i,j:rows[vertices[i]]&(1<<vertices[j]))


def complement(rows):
    return [((1<<len(rows))-1)^(1<<i)^row for i,row in enumerate(rows)]


def schlafli():
    labels=[('a',i) for i in range(6)]+[('b',i) for i in range(6)]
    labels.extend(('c',pair) for pair in combinations(range(6),2))
    def skew(i,j):
        k,x=labels[i]
        l,y=labels[j]
        if k==l=='c':
            return bool(set(x)&set(y))
        if k==l:
            return True
        if l=='c':
            return x not in y
        return x==y
    rows=graph(27,skew)
    require(all(b.bit_count()==16 for b in rows),"Schlaefli degree")
    for x,y in combinations(range(27),2):
        require((rows[x]&rows[y]).bit_count()==(10 if rows[x]&(1<<y) else 8),
                "Schlaefli codegrees")
    return rows


def finite_offers(h):
    """Exact split-model joint probabilities, with a private pad to M comparisons."""
    m=len(h)
    q=complement(h)
    private=[m-r.bit_count() for r in h]
    @lru_cache(None)
    def weight(mask,leading):
        if not mask:
            return F(1)
        vs=[v for v in range(m) if mask&(1<<v)]
        if any(h[v]&mask for v in vs):
            return F(0)
        union=0
        for v in vs:
            union|=h[v]
        u=union.bit_count()+sum(private[v] for v in vs)
        return sum(weight(mask^(1<<v),leading) for v in vs)*F(m if leading else 1,u if leading else u+len(vs))

    moments=[F(0)]*(m+1)
    for mask in range(1<<m):
        j=mask.bit_count()
        p=weight(mask,False)
        moments[j]+=p
        if not p:
            continue
        lead=weight(mask,True)
        require(0<=lead-m**j*p<=F(factorial(j)*j*(j+1),2*m),"finite leading weight error")
        vs=[v for v in range(m) if mask&(1<<v)]
        if j==2:
            x,y=vs
            b=F((h[x]&h[y]).bit_count(),m)
            require(lead==2/(2-b),"pair weight")
        if j==3:
            overlaps=[F((h[x]&h[y]).bit_count(),m) for x,y in combinations(vs,2)]
            d=F((h[vs[0]]&h[vs[1]]&h[vs[2]]).bit_count(),m)
            zz=sum(overlaps)/3
            yy=zz-d/3
            xs=[v/2 for v in overlaps]
            direct=sum(1/((1-x)*(1-yy)) for x in xs)/3
            charge=sum(1/((1-b/2)*(1-b)) for b in overlaps)/3
            bonus=sum(d/3*sum(x**i*zz**j2*yy**k for i in range(3)
                              for j2 in range(3-i) for k in range(3-i-j2)) for x in xs)/3
            upper=sum(1+x+yy+x*x+x*yy+yy*yy+6*x**3+3*x*x*yy+3*x*yy**2+3*yy**3 for x in xs)/3
            require(lead==direct and lead<=charge-bonus and lead<=upper,"two triple bounds")
        if j==4:
            b=sum(F((h[x]&h[y]).bit_count(),m) for x,y in combinations(vs,2))/6
            require(lead>=1+F(23,12)*b+F(355,144)*b*b,"quartet bound")
    p0=sum((-1)**j*v for j,v in enumerate(moments))
    require(0<=p0<=1 and moments[1]==F(m,m+1),"exact no-offer probability")
    if m>=5:
        require(5*moments[5]<=moments[4],"fifth moment bound")
        require(p0>=1-moments[1]+moments[2]-moments[3]+F(4,5)*moments[4],"truncation")
    # The unlabelled complement degree-moment inequality used for the closed form.
    s=F(sum(row.bit_count() for row in q),m*m)
    w=F(sum(row.bit_count()**2 for row in q),m**3)
    require(2*w<=s+s*s,"degree moment")
    return p0


def matching_counter(rows):
    @lru_cache(None)
    def matching(mask):
        if not mask:
            return 0
        bit=mask&-mask
        i=bit.bit_length()-1
        rest=mask^bit
        return max([matching(rest)]+[1+matching(rest^(1<<j))
                   for j in range(len(rows)) if rows[i]&rest&(1<<j)])
    return matching


def full_neighbourhood_checks(h):
    """Check all pair/triple charges and moment bounds on an entire concrete graph."""
    n=len(h)
    q=complement(h)
    ordered=triangles=k4_ordered=common_h=0
    degrees=[r.bit_count() for r in q]
    for i,j in combinations(range(n),2):
        if not q[i]&(1<<j):
            continue
        ordered+=2
        ext=q[i]&q[j]
        triangles+=2*ext.bit_count()
        k4_ordered+=2*sum((ext&q[k]).bit_count() for k in range(n) if ext&(1<<k))
        nh=(h[i]&h[j]).bit_count()
        common_h+=2*nh
        b,c=F(nh,n),F(ext.bit_count(),n)
        d=1-b-c
        exact=b/(2-b)-c*b*(3-b)/(3*(2-b)*(1-b))
        poly=sum(b**k/F(3*2**k) for k in range(2,5))
        poly+=d/2*sum((F(2,3)-F(1,3*2**k))*b**k for k in range(1,4))
        require(exact/2>=poly>=0,'whole-graph pair charge')
    edge=F(ordered,n*n)
    tri=F(triangles,n**3)
    require(tri**2<=edge**3,'finite triangle trace inequality')
    require(F(k4_ordered,n**4)>=max(0,6*edge-5),'four-clique union bound')
    require(F(common_h,n**3)+F(2,n)>=tri-edge*edge,'finite overlap lower bound')
    require(2*sum(d*d for d in degrees)*n<=ordered*n*n+ordered**2,'degree moments')


def clique_number(rows):
    def omega(mask):
        if not mask:return 0
        bit=mask&-mask
        rest=mask^bit
        return max(omega(rest),1+omega(rest&rows[bit.bit_length()-1]))
    return omega((1<<len(rows))-1)


def k_colorable(rows,k):
    if not rows:return True
    available=[(1<<k)-1]*len(rows)
    def search(vertices,colors):
        if not vertices:return True
        v=min(vertices,key=lambda u:colors[u].bit_count())
        palette=colors[v]
        rest=vertices-{v}
        while palette:
            bit=palette&-palette
            palette^=bit
            updated=colors.copy()
            for u in rest:
                if rows[v]&(1<<u):updated[u]&=~bit
            if search(rest,updated):return True
        return False
    return search(set(range(len(rows))),available)


def check_critical(rows,k):
    """Determine criticality first, then test the universal induced-subset estimates."""
    n=len(rows)
    require(not k_colorable(rows,k),"claimed critical example is colorable")
    for i in range(n):
        require(k_colorable(induced(rows,[v for v in range(n) if v!=i]),k),"not vertex-critical")
    D=max(r.bit_count() for r in rows)
    E=D+1-k
    w=clique_number(rows)
    q=complement(rows)
    matching=matching_counter(q)
    triple_improvements=0
    for mask in range(1,1<<n):
        vs=[v for v in range(n) if mask&(1<<v)]
        h=len(vs)
        deg=[(q[v]&mask).bit_count() for v in vs]
        m=matching(mask)
        require(sum(deg)>=2*max(0,m-E)*max(0,h-m-E),"clipped matching bound")
        u=h-2*E
        slope=max(F(0),F(u-w,2),min(F(2*u,3)-w,F(5*u,9)-F(w,3)))
        require(max(deg)>=slope,"peeling bound")
        triple_improvements+=int(slope>max(0,F(u-w,2)))
        if all(not (q[x]&q[y]&mask) for x,y in combinations(vs,2) if q[x]&(1<<y)):
            require(h<=2*E+3*w,"triangle-free remainder")
    return triple_improvements


def stress():
    count=0
    for n in range(1,6):
        es=list(combinations(range(n),2))
        for mask in range(1<<len(es)):
            h=[0]*n
            for b,(i,j) in enumerate(es):
                if mask&(1<<b):
                    h[i]|=1<<j
                    h[j]|=1<<i
            finite_offers(h)
            count+=1
    rng=random.Random(153)
    c5=graph(5,lambda i,j:(j-i)%5 in (1,4))
    c5_blow=graph(15,lambda i,j:(j//3-i//3)%5 in (1,4))
    c5_clique=graph(10,lambda i,j:(j//2-i//2)%5 in (0,1,4))
    sch=schlafli()
    sch_blow=graph(54,lambda i,j:sch[i//2]&(1<<(j//2)))
    families=[graph(30,lambda i,j:i%5!=j%5),c5_blow,c5_clique,sch,sch_blow,complement(sch)]
    for p in (1,3,7,9):
        families.append(graph(24,lambda i,j:rng.randrange(10)<p))
    for h in families:
        full_neighbourhood_checks(h)
        for v in range(len(h)):
            neighbours=[u for u in range(len(h)) if h[v]&(1<<u)]
            if neighbours:
                full_neighbourhood_checks(induced(h,neighbours))
        root=rng.randrange(len(h))
        nbr=[u for u in range(len(h)) if h[root]&(1<<u)]
        for pool in (list(range(len(h))),nbr):
            if pool:
                finite_offers(induced(h,sorted(rng.sample(pool,min(8,len(pool))))))
                count+=1
    # The rim is C5 and the sixth vertex is its universal hub.
    wheel=graph(6,lambda i,j:j==5 or (j-i)%5 in (1,4))
    join=graph(10,lambda i,j:i//5!=j//5 or (j-i)%5 in (1,4))
    cycle15=graph(15,lambda i,j:(j-i)%15 in (1,14))
    critical=[(graph(6,lambda i,j:True),5),(c5,2),(wheel,3),(join,5),(cycle15,2)]
    improved=sum(check_critical(h,k) for h,k in critical)
    require(improved>0,'nonvacuous triple-packing improvement')
    print('exact offer stress cases',count,'vertex-critical examples',len(critical),
          'induced subsets with strict triple-packing improvement',improved)


if __name__=='__main__':
    baseline()
    stress()
    run_certificates()
    print('PASS')
