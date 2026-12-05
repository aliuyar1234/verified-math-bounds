#!/usr/bin/env python3
"""Exact arithmetic and finite certificates for Track 151, round two."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb


def alternate(first, second):
    a, b = sorted(first)
    c, d = sorted(second)
    return a < c < b < d or c < a < d < b


def arc_families():
    core = [(i, i+6) for i in (0, 2, 4)]
    families = []
    for pivot in core:
        types = [e for e in combinations(range(12), 2)
                 if alternate(e, pivot) and sum(alternate(e, c) for c in core) == 1]
        groups = []
        for group in combinations_with_replacement(types, 3):
            if any(group.count(e) > 1 for e in group if all(t % 2 == 0 for t in e)):
                continue
            groups.append(group)
        families.append(groups)
    return families


def signatures():
    """Enumerate up to hexagon symmetry, ignoring crossings at equal port slots."""
    families = arc_families()
    assert all(len(group_list)==104 for group_list in families)
    types = sorted({e for family in families for group in family for e in group})
    crossing = {(x,y): int(alternate(x,y)) for x in types for y in types}
    def images(group):
        return [tuple(sorted(tuple(sorted(((sign*x+offset)%12, (sign*y+offset)%12)))
                             for x,y in group))
                for offset in range(0,12,2) for sign in (-1,1)]
    # Only the stabilizer of the first core can constrain the first triple.
    firsts = [g for g in families[0]
              if g == min(im for im in images(g) if im in families[0])]
    signatures = set()
    for groups in product(firsts, *families[1:]):
        arcs = sum(groups, ())
        # Each pivot has exactly three further crossings. A secondary arc
        # has one pivot crossing and these additional forced crossings.
        inside = [1+sum(crossing[e,f] for f in arcs) for e in arcs]
        if max(inside) > 5:
            continue
        outs = [(tuple(t//2 for t in e if t%2), x) for e,x in zip(arcs,inside)
                if any(t%2 for t in e)]
        # j=0,1. A shared edge is conservatively exempted from every Q receipt.
        for omit in range(-1, len(outs)):
            j = int(omit >= 0)
            ports = {}
            for i,(sides,x) in enumerate(outs):
                if i == omit:
                    continue
                for side in sides:
                    ports.setdefault(side, []).append((x,len(sides)))
            # Only side statistics affect the charge. For a real side facing
            # a 2-triangle each incident arc crosses its base and another
            # edge of that triangle. It also may traverse a second H side.
            stats = tuple(sorted((min(len(vals),2), min(max(x for x,_ in vals),4))
                                 for vals in ports.values()))
            signatures.add((j,stats))
    return signatures


def cubic(a,b):
    return 4*a**3/(27*b*b)


def scale(a,b):
    return 3*b/(2*a)


def priority_weight(a,k):
    t = min(k,int(a))
    return (t+1)*(a-F(t,2))/(k+1)


def sampled_weight(a,p,k):
    q = p*p
    t = int(a)
    if k <= t:
        return a-k*q/2
    tail = (t+1)*(a-F(t,2))
    ans = tail*(1-(1-q)**(k+1))/((k+1)*q)
    prob = (1-q)**k
    for i in range(t):
        ans += (a-F(i,2)-tail/(i+1))*prob
        prob *= F(k-i,i+1)*q/(1-q)
    return ans


def local_line(a,b,p,k):
    val = sampled_weight(a,p,k)
    step = val - sampled_weight(a,p,k+1)
    assert step > 0
    return (val+k*step)/(2*step), b/(2*p*step)


def bounded_power(base,k,scale=10**36):
    """Outward-rounded rational interval for base**k, with 0<=base<=1."""
    def rounded_product(x,y):
        lo=(x[0]*y[0]*scale).__floor__()
        hi=(x[1]*y[1]*scale).__ceil__()
        return F(lo,scale),F(hi,scale)
    result=(F(1),F(1))
    factor=(base,base)
    while k:
        if k%2:
            result=rounded_product(result,factor)
        k//=2
        if k:
            factor=rounded_product(factor,factor)
    return result


def weight_interval(a,p,k):
    q=p*p
    t=int(a)
    assert k>t and 0<p<1
    T=(t+1)*(a-F(t,2))
    lo,hi=bounded_power(1-q,k)
    def value(power):
        total=T*(1-power*(1-q))/((k+1)*q)
        prob=power
        for i in range(t):
            total+=(a-F(i,2)-T/(i+1))*prob
            prob*=F(k-i,i+1)*q/(1-q)
        return total
    # The closed form is affine in the single power (1-q)**k.
    return tuple(sorted((value(lo),value(hi))))


def enclosed_local_line(a,b,p,k):
    v,V=weight_interval(a,p,k)
    u,U=weight_interval(a,p,k+1)
    lower_step,upper_step=v-U,V-u
    assert 0<lower_step<=upper_step
    return F(k,2)+v/(2*upper_step), b/(2*p*lower_step)


def face_rows(a,w,eta=F(0),arc_refinement=True):
    # Source geometry is BFKP, section 4. eta is extra charge per
    # crossing corner; each designated H also receives its three lost crossings.
    s = a-w-2*eta
    def h(d,j):
        return 8+(48 if d == 12 else 12)*eta-(6+2*d-j)*a
    generic = 1+eta-2*a-4*s
    weak = generic+s
    multi = weak+s
    strong = multi+s
    full = (2-3*a)/3
    rows = {
        'alpha':a, 'eta':eta, 'wedge':w, 'side':s, 'two side payments':w-2*s,
        'original coefficient in generic Q estimate':1-eta-a,
        'large Q base, 0-pentagon':1+5*eta-5*w,
        'large Q length increment':1+eta-w,
        '1-triangle':2*eta+w+s-a, '2-triangle':generic,
        '3-triangle':2-3*a, '0-quadrilateral':4*eta,
        '1-quadrilateral':1+3*eta-2*w-2*s-a,
        'quadrilateral with at least two vertices':2*(1-eta-a)+4*eta-4*w,
        'face with holes, per charging side':1-a-full,
        'full triangular share exceeds strong':full-strong,
        'strong above multiple':strong-multi, 'multiple above weak':multi-weak,
        'weak above generic':weak-generic,
        'full above generic':full-generic,
        'generic Q share nonnegative':generic,
        'H up to ten':h(10,0), 'H eleven at least one shared':h(11,1),
        'H twelve at least three shared':h(12,3),
        'H eleven no shared plus Q':h(11,0)+generic,
        'H twelve two shared plus Q':h(12,2)+generic,
        'artificial Q side refund AND Q share':h(12,0)+2*a+generic,
        'large face with holes':h(12,0)+1-a,
    }
    # For every charging side in a large Q face, even when the same
    # H borders more than one such side. We use both the full-H-deficit
    # and generic-share comparisons, since the four special H rows need it.
    per_side={
        'long face':1-eta-a+w,
        'quad one side':2*(1-eta-a)+4*eta-3*w,
        'quad two sides':(3*(1-eta-a)+4*eta-2*w)/2,
        'quad three sides':(4*(1-eta-a)+4*eta-w)/3,
        'quad four sides':1-a,
    }
    for name,val in per_side.items():
        rows[name+' pays whole H deficit']=h(12,0)+val
        rows[name+' pays generic share']=val-generic
    rows['two real sides, no shared']=h(12,0)+2*strong
    rows['one Q, one shared']=h(12,1)+strong
    rows['four ordinary Q sides']=h(12,0)+4*weak
    rows['three Q sides and one shared']=h(12,1)+3*weak
    if arc_refinement:
        rows['two model ports plus an extra side']=h(12,0)+3*weak+2*s
        rows['three model ports']=h(12,0)+3*weak+2*s
        rows['two model ports one shared']=h(12,1)+2*weak+2*s
    else:
        rows['two Q sides and one shared']=h(12,1)+2*weak
        rows['mixed three sides']=h(12,0)+2*weak+multi
        rows['three sides one full triangle']=h(12,0)+2*weak+full
        rows['three singletons']=h(12,0)+3*strong
    return rows


def certify_faces():
    sigs=signatures()
    # A weak side supplies u, a multiple side u+s, a strong side u+2s.
    # This enumeration is used only for the four listed implications.
    minima={}
    for j,stats in sigs:
        score=sum(2 if x>=3 else int(k>=2) for k,x in stats)
        key=(j,len(stats))
        minima[key]=min(minima.get(key,100),score)
    assert min(k for j,k in minima if j==0)==2
    assert min(k for j,k in minima if j==1)==1
    assert minima[0,2]>=2 and minima[0,3]>=2
    assert minima[1,2]>=2 and minima[1,1]==2
    assert len(sigs)==4170
    print('Hexagon port signatures:',len(sigs),'certified short-side minima:',
          [(k,minima[k]) for k in [(0,2),(0,3),(1,1),(1,2)]])
    for refine,a in [(False,F(63,220)),(True,F(23,80))]:
        rows=face_rows(a,F(1,5),arc_refinement=refine)
        assert all(v>=0 for v in rows.values()), [(k,v) for k,v in rows.items() if v<0]
        # LP optimality. Add the 0-pentagon row to cancel the positive w
        # coefficient in the specified tight H row, then normalize.
        def dual(x,y):
            r=face_rows(x,y,arc_refinement=refine)
            if refine:
                return (r['one Q, one shared']+r['large Q base, 0-pentagon']/5)/32
            return (r['mixed three sides']+8*r['large Q base, 0-pentagon']/5)/44
        for x,y in [(F(0),F(0)),(F(1),F(0)),(F(0),F(1))]:
            assert dual(x,y)==a-x
        print('Face LP:',len(rows),'rows, optimal alpha',a,'cap',2/a)
    # A positive crossing weight on the modified drawing and deleted pivot crossings.
    eta=F(1,2000);a=F(23,80)+F(13,8)*eta
    rows=face_rows(a,F(1,5)+eta,eta,True)
    assert min(rows.values())>=0
    assert a/(2*eta)==F(4613,16) and 1/eta==2000
    for x,y in [(F(0),F(0)),(F(1),F(0)),(F(0),F(1))]:
        rr=face_rows(x,y,eta,True)
        assert (rr['one Q, one shared']+rr['large Q base, 0-pentagon']/5)/32==a-x
    print('Weighted 5-plane line:',a/(2*eta),1/eta)
    for n,m,x,k in [(0,0,0,0),(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]:
        for A,B,C in [(F(3),F(1),F(11)),(1+eta,1-eta,F(4))]:
            ls=A*(2*m+4*x)+B*2*m-C*(m+x-n+1+k)+C*(k-1)
            assert ls==C*(n-2)+(2*A+2*B-C)*m+(4*A-C)*x


def marked(p,cap,b=F(45,2)):
    assert 0<p<=1
    for v in range(4,15):
        assert p**v>=p**14
    return 5/p**2+p**10,b/p**3+cap*p**10


def anchored(line,d):
    a,b=line
    assert a*d>b and d>0
    return (a*d-b)/d**3


def lattice_line(a,b,den,t):
    # a=p/den. The positive part is supported by its secant on the
    # translated lattice. Use the exact worst loss over four endpoints.
    assert (a*den).denominator==1 and den>=1
    h=F(1,den);theta=(b*den)%1
    assert t>0 and t<1
    for g in [h*(theta-1),h*theta]:
        assert max(0,g)==theta*g+h*theta*(1-theta)
    loss=4*t-1+(1-t)**4
    for k in range(5):
        assert k*t-1+(1-t)**k<=loss
    D=1-4*theta*t+loss
    assert D>0
    return a*(1-2*theta*t)/D,(b-theta*t*(b+h*(1-theta)))/D


def check_priority():
    # Compare the closed form with the definition and independently test
    # convexity, including the integer and nonintegral transition.
    for a,p in product([F(1),F(25,6),F(5),F(13,2)],[F(1,3),F(2,3)]):
        q=p*p
        values=[]
        for k in range(24):
            v=sum(F(comb(k,i))*q**i*(1-q)**(k-i)*priority_weight(a,i)
                  for i in range(k+1))
            assert v==sampled_weight(a,p,k)
            if k>int(a):
                low,high=weight_interval(a,p,k)
                assert low<=v<=high
            values.append(v)
        assert all(x>y for x,y in zip(values,values[1:]))
        assert all(x-2*y+z>=0 for x,y,z in zip(values,values[1:],values[2:]))
    # Exact shared-endpoint stress test on all simple partner graphs on
    # five foreign vertices. The proof handles any number of vertices.
    p=F(2,3);q=p*p;a=F(7,3)
    pairs=list(combinations(range(5),2))
    surviving=[sum(1<<j for j,(u,v) in enumerate(pairs)
                   if mask>>u&1 and mask>>v&1) for mask in range(32)]
    weights=[p**mask.bit_count()*(1-p)**(5-mask.bit_count()) for mask in range(32)]
    phi=[priority_weight(a,i) for i in range(11)]
    match=[sampled_weight(a,p,i) for i in range(11)]
    for partners in range(1<<10):
        actual=sum(w*phi[(partners&surv).bit_count()] for w,surv in zip(weights,surviving))
        assert actual>=match[partners.bit_count()]
    # The ordered deletion/retention certificate for all 4-vertex
    # crossing graphs, including all orders and nonintegral thresholds.
    pairs=list(combinations(range(4),2));a=F(3,2)
    for mask in range(64):
        pairs_here=[e for i,e in enumerate(pairs) if mask>>i&1]
        for order in permutations(range(4)):
            rank={v:i for i,v in enumerate(order)}
            counts=[sum(rank[y]<rank[v] for e in pairs_here if v in e
                        for y in e if y!=v) for v in range(4)]
            keep={i for i,c in enumerate(counts) if c<a}
            x=sum(u in keep and v in keep for u,v in pairs_here)
            assert a*len(keep)-x>=sum(max(0,a-c) for c in counts)
    print('Priority identities, 1024 endpoint graphs and 1536 ordered conflict graphs passed.')


def crossing_certificates():
    cap=F(160,23);old=F(648,17689);r1=F(10000,271081)
    assert 1/F('26.98')/old==F(23275,23004)
    assert 1/F('26.98')/r1==F(271081,269800)
    hex_chords=[e for e in combinations(range(6),2) if 1<e[1]-e[0]<5 and e!=(0,3)]
    deg={e:sum(alternate(e,f) for f in hex_chords) for e in hex_chords}
    assert sorted(e for e,v in deg.items() if v==2)==[(1,5),(2,4)]
    deleted=[(0,2),(2,5),(3,5)]
    assert all(deg[e]==3 for e in deleted)
    assert not any(alternate(e,f) for e,f in combinations(deleted,2))
    remaining=[e for e in hex_chords if e not in deleted]
    assert sorted(sum(alternate(e,f) for f in remaining) for e in remaining)==[0,1,1,1,1]
    def show(label,line,threshold,recip,anchor=None):
        a,b=line
        if anchor is None:
            assert scale(a,b)<=threshold
            val=cubic(a,b)
        else:
            assert anchor==threshold
            val=anchored(line,anchor)
        assert val >= 1/recip > r1 > old
        print(label,'threshold',threshold,'advertised reciprocal',recip)
    # A source line valid for every graph includes graphs of order 0,1,2.
    for n in range(3):
        assert 5*comb(n,2)<=F(45,2)*n
    show('At the R1 threshold',marked(F(47,50),cap),F('7.369'),F('26.98'),F('7.369'))
    show('Near-threshold',marked(F(47,50),cap),F('7.34'),F('26.99'),F('7.34'))
    show('Short proof',marked(F(11,12),cap),F('7.57'),F('26.96'))
    show('Existing cap seven',marked(F(11,12),F(7)),F('7.57'),F('26.991'))
    seed=marked(F(93,100),cap)
    for p,k,d,r in [(F(2,5),27,20,'26.584'),(F(1,10),450,78,'26.432'),
                    (F(1,40),7200,309,'26.4212')]:
        show('Priority',local_line(*seed,p,k),F(d),F(r))
    a,b=lattice_line(F(5),F(45,2),1,F(1,650))
    p=F(467,500)
    assert 5<a<6
    a,b=a/p**2+(6-a)*p**10,b/p**3+cap*(6-a)*p**10
    for p,k,d,r in [(F(1,60),16222,463,'26.4199'),(F(1,100),45060,772,'26.41971')]:
        show('Lattice plus priority',enclosed_local_line(a,b,p,k),F(d),F(r))
    published=local_line(F(5),F(203,9),F(2,5),22)
    show('Published input alone',published,F(18),F('26.908'))
    show('Published input alone, dense',local_line(F(5),F(203,9),F(1,10),366),
         F(71),F('26.692'))
    # The high-density result can additionally use the published cap seven.
    pub_seed=marked(F(93,100),F(7),F(203,9))
    aa,bb=local_line(*pub_seed,F(1,25),2830)
    show('Published inputs only, second dense example',(aa,bb),F(194),F('26.575'))
    # Parametric lattice checks, including optimisation against the R1 t.
    a,b=lattice_line(F(5),F(45,2),1,F(1,474))
    assert cubic(a,b)>F(80,2187)
    a,b=lattice_line(F(25,6),F(35,2),6,F(1,1000))
    assert cubic(a,b)==cubic(F(25,6),F(35,2))/(1+4*F(1,1000)-1+(1-F(1,1000))**4)
    assert cubic(*lattice_line(F(14,3),F(41,2),3,F(1,2000)))>cubic(F(14,3),F(41,2))
    assert F(4613,16)*F(31,5)-2000<0
    assert F(4613,16)*F(160,23)-2000==F(130,23)
    assert F(130,23)<5*F(160,23)-F(45,2)
    for n in range(3,81):
        for a,b in [marked(F(11,12),cap),published]:
            assert F(comb(n,4))>=a*comb(n,2)-b*n
    for c in [F(160,23),F(440,63),F(7)]:
        assert F(6)<F(31,5)<c
        # Source 5-plane construction (31n-92)/5, n>=3.
        assert (c-F(31,5))*3+F(92,5)-2*c>=0
    assert F(34,5)<9 and 9*3-18>F(34,5)*3-F(114,5)
    assert F(15,2)==5*6-F(45,2)
    # An algebraic zero-slack family in R1 (6), normalized by N=1.
    for x in [F(0),F(1,3),F(1)]:
        A,B,C,H,L,T,P,U=x,F(1),F(0),F(0),F(0),F(1,2),F(1,2),F(1,6)
        W=2-3*P-4*H-4*C-T;Z=C+H+4*L+2*T-B
        assert Z==W==0 and 5+A+B+C==6+x
        assert F(25,6)*(6+x)-F(35,2)+5*A/6==5*(6+x)-F(45,2)


if __name__=='__main__':
    certify_faces()
    check_priority()
    crossing_certificates()
    print('All R2 exact certificates passed.')
