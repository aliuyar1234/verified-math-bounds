#!/usr/bin/env python3
"""Independent comparisons, arithmetic boundary tests, and deliberate corruptions."""
import json
import sys
from collections import defaultdict
from contextlib import redirect_stdout
from copy import deepcopy
from fractions import Fraction as Q
from io import StringIO
from math import comb
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))

import harmonic_check as primary
import independent as second
import sphere_check
import sphere_bound
import bispectrum_check
import bispectrum_replay
import map_check


def demand(condition,why):
    if not condition:
        raise ArithmeticError(why)


def rejection(label,trial):
    try:
        trial()
    except (ValueError,ArithmeticError) as err:
        print("Rejected",label,"-",str(err),flush=True)
        return
    raise ArithmeticError("accepted corruption: "+label)


def comparison(path,bound):
    D,K,C,V,S,slopes,gamma,ext=primary.dual(path,bound,True)
    k,c,s,v,d,rows,delta,other=second.read(path,bound,True)
    demand((D,K,S,V,slopes,gamma)==(d,k,s,v,rows,delta) and {i:x for i,x in C.items() if x}==c,
           "checker disagreement in scalar or matrix assembly")
    demand(ext.origin==other.extra and bool(ext)==other.active,'extended atom disagreement')
    excess=(K+gamma+sum(C.values())-sum(map(sum,V[0]))-D-ext.origin)//1
    if ext:
        mass,width,_=ext.mass(K,C,V,slopes,gamma)
        print(path.name,"exact coefficient arrays agree, origin excess",excess,
              "base constant",K,"mass",mass,"width in thousandths",width,"scale",D,flush=True)
        return
    order,h=(8,8) if len(S)<=8 and not slopes else (20,max(4,(max(max(C),2*max(S))+499)//500))
    H=sum(abs(w)*r**order for r,w in C.items())+sum(
        max(abs(m[i][j]) for m in V)*(r+s)**order for i,r in enumerate(S) for j,s in enumerate(S))
    H+=abs(gamma)*1000**order
    for l,row in enumerate(slopes):
        b=2+l*(l+1)//2
        H+=(2*l+1)*b*(b*abs(row[-1])*2000**order+2*sum(
            abs(w)*(1000+r)**order for r,w in zip(S,row)))
    print(path.name,"exact coefficient arrays agree, origin excess",
          excess,"base constant",K,
          "uniform interpolation debit below",H//((1000*h)**order*order)+1,
          "all at scale",D,flush=True)


def changed(path,original,key,transform,trial):
    obj=deepcopy(original)
    transform(obj)
    path.write_text(json.dumps(obj))
    rejection(key,lambda:trial(path))


def mutations(tmp):
    old=json.loads((HERE/'strong.json').read_text())
    for label,edit in [
        ("negative weight",lambda x:x['linear'][0].__setitem__(2,-1)),
        ("wrong origin",lambda x:x.__setitem__('lam',x['lam']-x['den'])),
        ("invalid triangle",lambda x:x['angular'][0].__setitem__(2,100000)),
        ("broken matrix",lambda x:x['V'][-1][-1].__setitem__(-1,-1)),
        ("angular tail",lambda x:x['G'].__setitem__(0,-x['den'])),
    ]:
        changed(tmp,old,label,edit,lambda p:primary.dual(p,Q(279,2000)))
    new=json.loads((HERE/'record.json').read_text())
    for label,edit in [
        ('one unpaid unit of triple mass',lambda x:x['upper'][0].__setitem__(-1,x['upper'][0][-1]-1)),
        ('impossible four-point Gram matrix',lambda x:x['cuts'].append([1,[5]*3,[9]*3,1])),
        ('negative conditional weight',lambda x:x['cuts'].append([1,[90]*3,[90]*3,-1])),
        ('wrong omitted-matrix parity',lambda x:x['tailV'][1][0].__setitem__(0,x['tailV'][1][0][0]+1)),
        ('asymmetric Gram data',lambda x:x['B'][0].__setitem__(1,x['B'][0][1]+1)),
        ('floating term',lambda x:x['G'].__setitem__(0,0.5)),
        ('missing high-mode test',lambda x:x.__setitem__('end',1)),
        ('impossible linked chord',lambda x:x['linked'][0].__setitem__(2,100000)),
        ('nonpositive endpoint weight',lambda x:x.__setitem__('weights',[0]*len(x['radii']))),
        ('missing endpoint weight',lambda x:x.__setitem__('weights',[1])),
        ('unknown data',lambda x:x.__setitem__('bonus',1)),
    ] + ([
        ('derivative pivot',lambda x:x['deriv'][0].__setitem__(-1,-1)),
        ('derivative missing row',lambda x:x['deriv'].pop()),
        ('wrong phase at zero',lambda x:x.__setitem__('cosine',x['cosine']-x['den'])),
    ] if 'deriv' in new else []):
        for alg,reader in [('main',primary.dual),('independent',second.read)]:
            changed(tmp,new,alg+' '+label,edit,lambda p:reader(p,Q(1241,10000)))
    for name,edit,trial in [
        ('sphere_six',lambda x:x['spectrum'][0].__setitem__(0,0),sphere_check.coupled),
        ('sphere_five',lambda x:x.__setitem__('colors',6),sphere_check.coupled),
        ('sphere_upper',lambda x:x['cuts'][0].__setitem__(0,-1),sphere_bound.verify_sphere_bound),
        ('sphere_triples',lambda x:x['V'][0][-1].__setitem__(-1,-1),bispectrum_check.verify),
        ('sphere_triples',lambda x:x['V'][0][-1].__setitem__(-1,-1),bispectrum_replay.run),
        ('sphere_triples',lambda x:x['B'][0][0].__setitem__(1,x['B'][0][0][1]+1),bispectrum_check.verify),
        ('sphere_triples',lambda x:x['B'][0][0].__setitem__(1,x['B'][0][0][1]+1),bispectrum_replay.run),
        ('map_flags',lambda x:x['blocks'][0][0].__setitem__(0,-1),map_check.verify),
        ('map_flags',lambda x:x['opposite'].__setitem__(0,0),map_check.verify),
    ]:
        changed(tmp,json.loads((HERE/(name+'.json')).read_text()),name,edit,trial)


def factors(tmp):
    # A toy certificate is used ONLY to test matrix assembly. Its Fourier
    # positivity has deliberately not been assumed.
    def diag(x):
        return [[v if i==j else 0 for j in range(len(x))] for i,v in enumerate(x)]
    for diagonal in (True,False):
        i=0 if diagonal else 1
        g=[40,0] if diagonal else [20,20]
        base={'den':1000,'radii':[300,400],'z':[0,0],'lam':2000,'linear':[],
              'V':[diag([3,3,3])]*2,'B':diag([2,2,2]),'G':g,
              'angular':[[i,0,600 if diagonal else 700,0,40]]}
        for reader in (primary.dual,second.read):
            def trial(obj):
                tmp.write_text(json.dumps(obj))
                with redirect_stdout(StringIO()):
                    reader(tmp,Q(1,10))
            trial(base)
            # At P_0=1 change the smallest pivot from one to exactly zero.
            v=deepcopy(base)
            v['B']=diag([3,3,2])
            rejection("boundary Gram pivot",lambda:trial(v))
            # Here p=m, so only the angular tail debit remains. G is just
            # sufficient, and lowering it by one must fail for either index.
            v=deepcopy(base)
            v['angular'][0][-2:]=[20,20]
            trial(v)
            for k in set([i,0]):
                v['G'][k]-=1
                rejection("one-unit shortage in omitted modes",lambda:trial(v))
                v['G'][k]+=1


def extensions(tmp):
    # A small deterministic test with all three types of added terms.
    # This file tests assembly and sampling. It makes no claim of positivity.
    n,d=3,10
    L=2*(d-1)
    rng=Random(2255)
    def diag(N,v):
        return [[v if i==j else 0 for j in range(N)] for i in range(N)]
    o={'den':10**10,'radii':[125,625,1010],'lam':2*10**10,'G':[20000]*n,'z':[0]*n,
       'B':diag(n+1,20),'V':[diag(n+1,220) for _ in range(L+1)],
       'tailV':[diag(n+1,240),diag(n+1,258)],'end':L+15,
       'cuts':[],'linear':[],'linked':[],'upper':[],'lower':[],
       'deriv':[[4]*(n+1)+[220] for _ in range(L+1)],'cosine':-3012,'exchange':[],
       'background':[123000,[[1,-7,4,0,3,121],[4,2,1,-1,6,131]]],'wave':[]}
    for l,a,b in [(0,48,0),(2,-48,0),(2,48,0),(5,16,-76)]:
        o['wave'].append([l,a,b,diag(n+2,112)])
    for i in range(n):
        mat=[[rng.randint(-600,600) for _ in range(n+2)]+[rng.randint(-600,600) if l==0 else 0]
             for l in range(d)]
        o['exchange'].append([i,76013,mat])
    tmp.write_text(json.dumps(o))
    D,K,C,V,S,slopes,c,ep=primary.dual(tmp,Q(1,8),True)
    k,cc,r,v,dd,s,gg,ei=second.read(tmp,Q(1,8),True)
    demand((K,{x:t for x,t in C.items() if t},S,V,D,slopes,c,ep.origin)==
           (k,cc,r,v,dd,s,gg,ei.extra),'extended assembly')
    slices=[(i,j,[(2*l+1)*(w[i][j] if i==j else w[i][j]+w[j][i]) for l,w in enumerate(V)])
            for i in range(n+1) for j in range(i+1)]
    for i,col in enumerate(zip(*s)):
        mult=[(2*l+1)*(1 if i==n+1 else 2)*w for l,w in enumerate(col)]
        slices.append((n+1,i,mult))
    _,_,er=ep.mass(K,C,V,slopes,c)
    _,pr=ei.size(K,cc,slices,r,40,c)
    err=Q(er,ep.scale*primary.RND**2)+Q(pr,ei.scale*second.FIX**2)
    for j,u in enumerate(primary.samples(C,V,S,120,7000,primary.HI,140,slopes,c,ep,K)):
        w=second.moment(j,7000,K,C,S,L,slices,c,True,ei)
        a=Q(u,ep.scale*primary.RND**2)
        b=Q(w,ei.scale*second.FIX**2)
        demand(abs(a-b)<err,'extended samples')
    print('Extended samples agree at all 121 frequencies within their error budgets.',flush=True)
    for label,edit in [
        ('zero reversal cost',lambda x:x['exchange'][0].__setitem__(1,0)),
        ('reversal degree',lambda x:x['exchange'][1][2].append([0]*(n+3))),
        ('extra constant',lambda x:x['exchange'][2][2][1].__setitem__(-1,1)),
        ('singular wave operator',lambda x:x['wave'][0].__setitem__(1,-100)),
        ('bad wave pivot',lambda x:x['wave'][1][-1][-1].__setitem__(-1,-1)),
        ('background floor gap',lambda x:x['background'].__setitem__(0,125001)),
        ('background zero',lambda x:x['background'].__setitem__(0,0)),
        ('background row',lambda x:x['background'][1].pop()),
        ('background pivot',lambda x:x['background'][1][0].__setitem__(-1,0))
    ]:
        for alg,reader in [('main',primary.dual),('independent',second.read)]:
            changed(tmp,o,alg+' '+label,edit,lambda p:reader(p,Q(1,8)))


def localization_tests():
    rng=Random(574)
    for L in [2,5,12,16]:
        sc=120
        terms=[[517,1,sc,20,20],[921,2,-sc,20,-20],[311,1,0,0,sc],
               [205,2,0,0,-sc],[57,1,0,sc,0],[1048,2,40,-60,39]]
        terms.extend([rng.randint(1,1000),rng.randint(1,2),rng.randint(-35,35),
                      rng.randint(-35,35),rng.randint(-35,35)] for _ in range(3))
        obj={'den':7200,'localized':[[rng.randint(-45,56) for _ in range(L//2+1)],sc,terms],
             'triangular':[187,[[rng.randint(-80,88) for _ in range((L+1)**2)] for _ in range(3)]]}
        def primary_cost(o):
            b,c=bispectrum_check.clique_debits(o,L)
            bispectrum_check.mixed_debits(o,L,b,c)
            return c,b
        def replay_cost(o):
            c=defaultdict(Q)
            b=bispectrum_replay.orbit(o,L,c)
            bispectrum_replay.diffuse(o,L,c,b)
            return [c[j] for j in range(L+1)],b
        for key in ('triangular','localized',None):
            test={k:v for k,v in obj.items() if k!=key}
            r,u=primary_cost(test)
            z,v=replay_cost(test)
            demand(r==z and all(u[j]==v[j] for j in set(u)|set(v)),'localized and rotated terms')
    for why,change in [
        ('triangle width',lambda o:o['triangular'][1][0].pop()),
        ('zero triangle scale',lambda o:o['triangular'].__setitem__(0,0)),
        ('empty kernel',lambda o:o['localized'].__setitem__(0,[0,0])),
        ('kernel degree',lambda o:o['localized'][0].append(17)),
        ('impossible directions',lambda o:o['localized'][2][0].__setitem__(4,19)),
        ('negative test',lambda o:o['localized'][2][1].__setitem__(0,-3)),
        ('unrecognized test',lambda o:o['localized'][2][2].__setitem__(1,3)),
        ('zero scale',lambda o:o['localized'].__setitem__(1,0))
    ]:
        v=deepcopy(obj)
        change(v)
        if 'triangle' not in why:
            v.pop('triangular')
        for alg,trial in [('main',primary_cost),('independent',replay_cost)]:
            rejection(alg+' spherical '+why,lambda:trial(v))
    print('Localized and triangle costs agree exactly, including degenerate directions.',flush=True)


def cycle_tests():
    L=len(json.loads((HERE/'sphere_triples.json').read_text())['B'])-1
    for l in range(L+1):
        H,h=bispectrum_check.cycle_frame(l)
        W=2*l+1
        for reverse in [False,True]:
            T,t=bispectrum_replay.change(l,reverse)
            G=list(zip(*T))
            if reverse:
                demand(all(sum(x*y for x,y in zip(row,col))==(h*t if i==j else 0)
                           for i,row in enumerate(H) for j,col in enumerate(T)),
                       'inverse rotation of degree '+str(l))
            else:
                demand(len(G)==W and all(H[i][j]*t==G[i][j]*h
                                         for i in range(W) for j in range(W)),
                       'rotation of degree '+str(l))
    print('Independent equilateral triangle actions agree on every basis vector through degree',L,flush=True)


def arithmetic():
    # Test the alternative Schur enclosure against rational LDL, including
    # singular and narrowly indefinite examples of both parity signs.
    rng=Random(7465)
    for n in (1,2,4,8,12,18):
        z=[[rng.randint(-7,7) for _ in range(n-1)]+[int(i==n-1)] for i in range(n)]
        for i in range(n-1):
            z[i][i]+=10*n
        for sign in (-1,0,1):
            A=[[sum(a*b for a,b in zip(u[:-1],v[:-1]))+sign*u[-1]*v[-1]
                for v in z] for u in z]
            for fn in (primary.positive,second.ldl,second.bounded_ldl):
                if sign==1:fn(A,n)
                else:rejection('nonpositive final Schur pivot',lambda:fn(A,n))
    # The Legendre paths round in different directions. Test against the
    # exact rational recurrence, near both endpoints and in the interior.
    for x in (Q(-1),Q(-999999,1000000),Q(-2,3),Q(0),Q(1,3),Q(999999,1000000),Q(1)):
        J=64
        p=[Q(1),x]
        for k in range(1,220):
            p.append(((2*k+1)*x*p[k]-k*p[k-1])/(k+1))
        for reader,scale in [(primary.legendre,primary.RND),(primary.long_legendre,primary.RND),
                             (second.polys,second.P_SCALE),(second.dyadic_legendre,second.P_SCALE)]:
            a,b=reader(x,J)
            demand(len(a)==J+1 and all(abs(v*scale-z)<=1 for v,z in zip(p,a)), 'Legendre node')
            demand(all(abs(v)*scale<=b for v in p[J+1:]),'Legendre tail sample')
    for n in (8,20):
        inv=primary.bernstein_inverse(n)
        d=n-1
        G=[[comb(d,k)*j**k*(d-j)**(d-k) for k in range(n)] for j in range(n)]
        mult=[sum(x*y for x,y in zip(row,col)) for row in inv for col in zip(*G)]
        demand(mult[0]>0 and all(v==(mult[0] if k%(n+1)==0 else 0) for k,v in enumerate(mult)),
               'Bernstein inverse')
    demand(primary.inside([2,-1,2])==1,'Bernstein subdivision')
    rejection('negative midpoint',lambda:primary.inside([1,-3,1]))
    for n in (6,12,32,36,40):
        mat=primary.centered_bernstein(n)
        nodes=range(1-n//2,1+n//2)
        scale=sum(mat[0])
        for r in range(n):
            for i,row in enumerate(mat):
                demand(sum(a*j**r for a,j in zip(row,nodes))*comb(n-1,r)==scale*comb(i,r),
                       'centered Bernstein conversion')
    for d in (1,2,7,11,14,17):
        a,b=primary.exchange_coefficients(d)
        g,h=second.triple_table(d)
        first={(l,m,k):Q(w,a) for l,m,k,w in b}
        other={(l,m,k):Q(w*(2*l+1)*(2*m+1)*(1 if l==m else 2),g)
               for l,m,entries in h for k,w in entries}
        demand(first==other,'signed Legendre products')
    for step in (2000,3000,4000,5000,8000,16000):
        for d in (1,step//2):
            c,s=primary.initial(d,primary.LO,step)
            a,b,e=second.cis(d,step,200)
            demand(max(abs(Q(c,primary.LO)-Q(a,2**200)),abs(Q(s,primary.LO)-Q(b,2**200)))
                   <Q(1000,primary.LO)+Q(e,2**200),'initial rotation')
        for d in (step//2+1, 3*step//4, step):
            c,s=primary.step_rotation(d,primary.LO,step,300)
            a,b,e=second.cis(d,step,200)
            demand(max(abs(Q(c,primary.LO)-Q(a,2**200)),abs(Q(s,primary.LO)-Q(b,2**200)))
                   <Q(4004,primary.LO)+Q(e,2**200),'doubled rotation')
        for L in (1,66,80,96):
            for x in (0,1,step-1,step,step+1,36*step,950*step+1):
                q=primary.HI if L<=80 else 10**(42+L*len(str(2*L+4)))
                a,b,e=second.cis(x,step,1200)
                c,s=a*q//2**1200,b*q//2**1200
                demand(e*q<2**1200,'input accuracy')
                u=primary.bessel(x,c,s,L,step,q)
                # Recompute at 112 fractional bits via independent outward dyadic evaluation.
                oldfix,oldprec=second.FIX,second.PREC
                try:
                    second.FIX,second.PREC=1<<112,112
                    vals=second.wave(x,step,L)
                    demand(len(u)==len(vals)==L+1 and all(
                        abs(Q(a,primary.RND)-Q(b,second.FIX))<Q(2,primary.RND)+Q(2,second.FIX)
                        for a,b in zip(u,vals)),'Bessel threshold')
                    du=primary.differences(u,c//(q//primary.RND),s//(q//primary.RND))
                    dw=second.slope_wave(x,step,L)
                    demand(len(du)==len(dw)==L+1 and all(
                        abs(Q(a,primary.RND)-Q(b,second.FIX))
                        <Q(4+l*(l+1),primary.RND)+Q(2,second.FIX)
                        for l,(a,b) in enumerate(zip(du,dw))),'derivative Bessel intervals')
                finally:
                    second.FIX,second.PREC=oldfix,oldprec
    print('Legendre, Taylor, Bessel boundary and interpolation comparisons passed.',flush=True)


if __name__=='__main__':
    arithmetic()
    cycle_tests()
    localization_tests()
    with TemporaryDirectory(dir=HERE) as name:
        tmp=Path(name)/'mutant.json'
        factors(tmp)
        extensions(tmp)
        mutations(tmp)
    comparison(HERE/'strong.json',Q(279,2000))
    comparison(HERE/'record.json',Q(1241,10000))
    print('All audit checks passed.',flush=True)

