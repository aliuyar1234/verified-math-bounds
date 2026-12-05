#!/usr/bin/env python3
"""Track 161, round 2. All certificate decisions use integers and fractions."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt, factorial
from bisect import bisect_right

G = 2**40
Q = F(49, 12)
SIGMA = F(1, 48)
P = 32768
W = 97

def ceil(x):
    return -(-x.numerator // x.denominator)

def hi(x):
    return F(ceil(x*G),G)

def lo(x):
    v=x*G
    return F(v.numerator//v.denominator,G)

def root(x, degree=2, upper=True):
    assert x>=0
    z=x.numerator*G**degree//x.denominator
    if degree in (2,4):
        k=isqrt(z)
        if degree==4:k=isqrt(k)
    else:
        a,b=0,1 << ((z.bit_length()+degree-1)//degree)
        while b-a>1:
            m=(a+b)//2
            if m**degree<=z:a=m
            else:b=m
        k=b if b**degree<=z else a
    return F(k+int(upper),G)

@lru_cache(None)
def log_bounds(x):
    x=F(x)
    assert x>0
    k=x.numerator.bit_length()-x.denominator.bit_length()
    if x < F(2)**k:k-=1
    v=x/F(2)**k
    def series(v):
        u=(v-1)/(v+1)
        # 0 <= u <= 1/3. Each partial sum is rounded on a dyadic mesh.
        w=u; ans=F(0)
        for j in range(16):
            ans+=lo(2*w/(2*j+1));w=lo(w*u*u)
        # Flooring one term and its input costs <4 grid units per term.
        return lo(ans),hi(ans+F(64,G)+2*F(1,3)**33/(33*(1-F(1,9))))
    a,b=series(v)
    c,d=series(F(2))
    return (a+k*c,b+k*d) if k>=0 else (a+k*d,b+k*c)

def primes(n):
    sieve=bytearray(b'\1')*(n+1);sieve[:2]=b'\0\0'
    for i in range(2,isqrt(n)+1):
        if sieve[i]:sieve[i*i::i]=b'\0'*len(sieve[i*i::i])
    return [i for i in range(2,n+1) if sieve[i]]

def lam(p):
    return root(F(1,p**Q.denominator),Q.numerator)

def gn_norm(l):
    A=(1-l)**2
    b=4*A-3*l
    disc=b*b+16*l*A
    y0=max(0,(b+root(disc,upper=False))/(8*l))
    y1=(b+root(disc))/(8*l)
    return root((1-l*l)**4*y1*(1+2*y1)/(3*(A+l*y0)**4),4)

def norm(l, use_sobolev=True):
    a=((1-l)/(1+l))**2
    h4=2*l**4/(1-l**4)
    h2=root(h4);h=root(h4,4)
    young=root((1+l*l)/(1-l*l))
    e=(h4/(2*(1-2*h2)) if h<=F(1,2) else (1+h)*root(F(1,2))-1)
    old=min(young,1+e/(1-(1-a)*root(1-a)))
    return hi(min(old,gn_norm(l)) if use_sobolev else old)

def atom(l,m):
    """Certify t in [0,T] by excluding consecutive intervals from the top."""
    k2=2*l*l/(1-l*l)
    t=min(F(1),1-max(0,1-root(k2))**2,1-(max(0,1-k2)/(1+k2))**2)
    t=hi(t)
    h=root(2*l**4/(1-l**4),4)
    if h>=1:return t
    while t>F(1,10**9):
        a=lo(t*F(63,64))
        y=root(1-t,upper=False)
        deficit=y+1/(1+y)-m*root(t)
        if root(a,4,False)*deficit<=2*h*root((1-a)**3,4):break
        t=a
    return t

def entropy(p):
    # Gibbs comparison on signed integer displacements.
    lp=log_bounds(p)[0]
    best=None
    for i in range(1,64):
        w=F(i,64)
        d=lp/(2*(1+SIGMA))+log_bounds(w)[0]
        if d>0:
            val=hi(log_bounds((1+w)/(1-w))[1]/d)
            best=val if best is None else min(best,val)
    return best

def distortion(p,style):
    l=lam(p);m=norm(l,style!="old_norm");t=atom(l,m)
    delta=entropy(p)
    for k in (() if style=="no_tilt" else (3,5,8,12,16,24,32,40,48,54,59)):
        tilt=hi(l+(1-l)*F(k,64))
        delta=min(delta,hi(log_bounds(norm(tilt,style!="old_norm"))[1]/log_bounds(tilt/l)[0]))
    v=l**4
    h1=root(2*v*(1+11*v+11*v*v+v**3)/(1-v)**5,4)
    delta=min(delta,2*h1*root(t**3,4)+2*l/(1-l)**2*t*root(t))
    coef=F(1)/(1-root(F(1,2)))
    if root(t)<F(3,4):coef=min(coef,1/(1-F(4,3)*root(t)))
    factor=coef if style=="independent" else (coef+1)/2
    return hi(factor*delta),t

def distortion_total(style="shared"):
    ps=primes(P);i=0;total=F(0);ln2=log_bounds(2)[0]
    for_limit=(64,128,256,1024,4096,P)
    rows=[]
    for bound in for_limit:
        while i<len(ps) and ps[i]<=bound:
            p=ps[i];end=p if p<256 else min(bound,p+p//16)
            j=bisect_right(ps,end)
            v,t=distortion(p,style)
            total+=hi((j-i)*v*log_bounds(ps[j-1])[1]/ln2)
            i=j
        rows.append((bound,ceil(total)))
    print('Cumulative binary-digit cut cost',style,rows,flush=True)
    return total

def tail():
    l=F(1,12);m=norm(l);t=atom(l,m)
    assert 12**Q.numerator < P**Q.denominator and m<F(101,100) and t<F(1,1000)
    ratio=2*root(2/(1-l**4),4)/(F(3,2)-t/2-m*root(t))
    assert ratio**4<8 and m*8*root(F(8))<23
    assert m*ratio**6 < 18
    s=6/Q
    # theta(x) <= 1.152 x for x>=P. factorial estimate proved in report.
    assert F(6,5)*F(922,1000)+20*(1+15*log_bounds(2)[1])**2/P < F(6,5)
    stop=2**20
    assert F(6,5)*F(922,1000)+20*(1+20*log_bounds(2)[1])**2/stop < F(1152,1000)
    ps=primes(stop);i=bisect_right(ps,P);finite=F(0)
    while i<len(ps):
        p=ps[i];j=bisect_right(ps,p+p//64)
        finite+=hi((j-i)*root(F(1,p**s.numerator),s.denominator))
        i=j
    remainder=F(1152,1000)*s/(s-1)*root(F(1,stop**(s-1).numerator),(s-1).denominator)/log_bounds(stop)[0]
    power=F(1,P**(s-1).numerator)
    assert 18*root(power,(s-1).denominator,False)/(s-1)>F(29123,100000)
    assert 18*root(power,(s-1).denominator)/(s-1)<F(29124,100000)
    tail=18*(finite+remainder)
    print('Discarded prime-square mass <',ceil(tail*100000),'/100000',flush=True)
    return tail

def log_fast(x):
    """Cheaper safe upper log at the grid points."""
    x=F(x);k=x.numerator.bit_length()-x.denominator.bit_length()
    if x < F(2)**k:k-=1
    y=x/F(2)**k;u=(y-1)/(y+1)
    assert 0<=u<=F(1,3) and k>=0
    return hi(k*log_bounds(2)[1]+2*(u+u**3/3+u**5/5+u**7/(7*(1-u*u))))

def layer(w,mode='rays',N=4096):
    acc=F(1)
    for i in range(1,N):
        t=F(i,N);R=F(32,7)/t
        K=4*root(R)
        if mode in ('product','axes','rays'):
            K=min(K,2+F(21,5)*log_fast(max(R,F(37,5))))
        if mode=='bins':
            # Real-size bins of base 4, with fixed initial ratio U/V.
            j=0
            while 4**(j+1)<=4*R:j+=1
            K=4*(1+2*j+2*root(4*R)/2**j)
        if mode=='axes':K=min(K,4+F(13,100)*K)
        if mode=='rays':
            diag=2*(1+min(1,root(R/P)))
            inner=K/F(144)
            K=min(4+inner,(diag+inner+root((diag-inner)**2+16*inner))/2)

        B=hi(K*root(F(7,18)/t)/w)
        acc+=min(F(1), root(B**(2/Q).numerator,(2/Q).denominator))
    return acc/N

def sobolev(p):
    """Upper bound on m and an explicit, certified lower witness."""
    l=lam(p);lower=l-F(1,G)
    upper=gn_norm(l)
    # rational fourth-power atoms, obtained by normalized nonlinear iteration
    # without using floating-point arithmetic.
    v=[F(1,2**abs(i)) for i in range(-24,25)]
    for _ in range(52):
        a=[hi(x**3) for x in v]
        b=a[:]
        for j in range(1,len(a)):b[j]=hi(b[j]+lower*b[j-1])
        c=F(0)
        for j in reversed(range(len(a))):
            b[j]+=c;c=hi(lower*(c+a[j]))
        peak=max(b);v=[lo(x/peak) for x in b]
    a=[x**3 for x in v];den=sum(x**4 for x in v)
    bil=sum(x*x for x in a)
    run=F(0)
    for x in a:
        bil+=2*x*run;run=lo(lower*(run+x))
    return lo(bil/(den*root(den))),upper

def geometry():
    x=F(115029,100000)
    assert F(1,5)-(F(1,4)+F(1,32))*x*x/2-F(31,32)*F(4,5)*x/64>0
    assert 1-F(2,3)-F(1,4)==F(1,12)
    # Oscillation of G(t)=(2/3)D2(3t/2)-D2(t) on [0,2].
    def D(t):
        f=t%1
        return f*(1-f)
    seq=[F(2,3)*D(3*v/2)-D(v) for v in (F(0),F(2,3),F(1),F(4,3),F(2))]
    assert max(seq)-min(seq)==F(7,18)
    A=F(922,1000)*30
    assert sum(A**k/factorial(k) for k in range(85))>F(2**15*3**10*5**6,30)
    b=lambda t:t-t//2-t//3-t//5+t//30
    assert set(map(b,range(30)))=={0,1} and all(b(t)==1 for t in range(1,6))
    # exp(2)<7.4 and (exp(2)+1)/2<4.2.
    assert sum(F(2**j,factorial(j)) for j in range(12))+F(2**12,factorial(12))/(1-F(2,13))<F(37,5)

def finish(V,T):
    B,D,e=575,202,325
    E=B+e;Jbits=E+12
    assert Q==4*(1+SIGMA) and V<410 and T<F(2736,100000)
    assert log_bounds(2)[0]>F(69314,100000)
    L=log_bounds(2)[0];U=log_bounds(2)[1]
    prime_constant=F(1108,1000)
    assert F(6,5)*F(922,1000)+20*(1+32*U)**2/2**32<F(1107,1000)
    assert e*U/2**e<F(1,1000)
    assert F(e,e-10)+e*U/2**20<prime_constant
    assert F(6,5)/(15*L)<F(13,100)
    assert 1/(11*L+F(1,2))+F(1,256)<F(13,100)
    tau=prime_constant/(e*L)
    assert F(1,P)+tau < F(1,D)
    assert D*(F(26,100*P)+tau**2)<F(1,144)
    assert 2**e>D**2 and P>D
    delta=F(410,B)
    h0=1-delta-F(2736,100000);h=h0-F(1,4096)
    assert h>0 and F(2,3)<delta<1
    assert 2*W<3*root(F(3),upper=False)*delta*h*D
    assert F(7,18)*4/W**2>F(1,2**13)
    assert F(2)**(E-14)*(h0**2/W**2)**48>8192
    assert 2**43-4>43_600_000_011>Jbits
    assert F(1,6)-F(2,4096)-F(2,2**Jbits)>F(16617,100000)
    print('Exact ablations: mode, layer scale, upper integral (millionths), packing D, packing bits',flush=True)
    for w,mode in ((1540,'bins'),(760,'height'),(584,'product'),(252,'axes'),(W,'rays')):
        val=layer(w,mode)
        assert val<F(16617,100000)
        din=ceil(2*w/(3*root(F(3),upper=False)*delta*h))
        assert din<P
        ei=ceil(prime_constant/(L*(F(1,din)-F(1,P))))
        print(mode,w,ceil(val*10**6),din,ei,flush=True)
    print('PASS: D =',D,'packing bits =',e,'separation bits =',E,'gap denominator bits =',Jbits)

if __name__=='__main__':
    geometry()
    print('Sobolev lower/upper endpoints in millionths',
          [(p,int(a*10**6),ceil(b*10**6)) for p in (2,3,5,7,11)
           for a,b in [sobolev(p)]],flush=True)
    finish(distortion_total(),tail())
    for style,expected in [('old_norm',493),('no_tilt',493),('independent',574)]:
        value=ceil(distortion_total(style))
        assert value==expected
        print('Cut cost ablation',style,value,flush=True)
