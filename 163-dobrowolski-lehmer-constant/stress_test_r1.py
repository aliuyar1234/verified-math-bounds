"""Exact adverse examples; only standard Python, no tabulated Mahler values."""
from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial, isqrt, prod
from verify_r1 import U, ln, log_h, require, sieve, make_bank, PrimeSums, coefficient, up


def bareiss(matrix):
    a=[row.copy() for row in matrix]
    n=len(a)
    if n==0:
        return 1
    sign=last=1
    for j in range(n-1):
        if not a[j][j]:
            pivot=next((i for i in range(j+1,n) if a[i][j]),None)
            if pivot is None:
                return 0
            a[j],a[pivot]=a[pivot],a[j]
            sign=-sign
        top=a[j]
        for i in range(j+1,n):
            row=a[i]
            for k in range(j+1,n):
                num=row[k]*top[j]-row[j]*top[k]
                row[k],rem=divmod(num,last)
                require(rem==0,'Bareiss division')
        last=top[j]
    return sign*a[-1][-1]


def resultant(f,g):
    m,n=len(f)-1,len(g)-1
    rows=[[0]*i+f+[0]*(n-1-i) for i in range(n)]
    rows.extend([0]*i+g+[0]*(m-1-i) for i in range(m))
    return bareiss(rows)


def discriminant(f):
    n=len(f)-1
    return abs(resultant(f,[v*(n-i) for i,v in enumerate(f[:-1])]))


def powers(f,k):
    # Newton sums, forward and backward; polynomials in descending order.
    n=len(f)-1
    ss=[n]
    for j in range(1,n*k+1):
        s=-sum(f[i]*ss[j-i] for i in range(1,min(n,j-1)+1))
        ss.append(s-(j*f[j] if j<=n else 0))
    g=[1]
    for j in range(1,n+1):
        z=-sum(g[i]*ss[(j-i)*k] for i in range(j))
        v,rem=divmod(z,j)
        require(rem==0,'Newton integrality')
        g.append(v)
    return g


def graeffe(f):
    # E(x)^2-x O(x)^2, corrected to monic in descending order.
    a=f[::-1]
    b=[0]*len(a)
    for parity,sgn in [(0,1),(1,-1)]:
        part=a[parity::2]
        for i,x in enumerate(part):
            for j,y in enumerate(part):
                b[i+j+parity]+=sgn*x*y
    return [(-1)**(len(f)-1)*v for v in reversed(b)]


def measure(f):
    g=f
    for _ in range(11):
        g=graeffe(g)
    n=len(f)-1
    lo=max(ln(abs(v),comb(n,j))[0] for j,v in enumerate(g) if v)//2048
    hi=up(ln(sum(v*v for v in g))[1],4096)
    return lo,hi


def actual_polynomial(f,bank):
    d=len(f)-1
    ns=(1,2,3)
    ms=(3,1,2)
    fs=[powers(f,n) for n in ns]
    require(fs[1]==graeffe(f),'Graeffe versus Newton')
    lo,hi=measure(f)
    require(lo>ln(117,100)[1] and hi<ln(13,10)[0],'independent fixture interval')
    det_lo=det_hi=0
    for i,(g,m) in enumerate(zip(fs,ms)):
        D=discriminant(g)
        require(D>0,'nonzero discriminant')
        # Actual strongest ball bound at this degree.
        ball=F(314*d,200)**(d//2)/factorial(d//2)/(1+d//2)
        require(D>=ball**2,'lattice normalization')
        a,b=ln(D)
        det_lo+=a*m*m
        det_hi+=b*m*m
        for j in range(i):
            R=abs(resultant(g,fs[j]))
            require(R>0,'finite nodes intersect')
            if j==0:
                require(R%ns[i]**d==0,'resultant divisibility')
            a,b=ln(R)
            det_lo+=2*a*m*ms[j]
            det_hi+=2*b*m*ms[j]
    S=sum(ms)
    N=d*S
    Q=sum(m*m for m in ms)
    H=sum(n*m for n,m in zip(ns,ms))
    arch=d*(Q*ln(N)[1]-sum(log_h(m) for m in ms))+2*N*H*hi
    require(det_hi<=arch,'full determinant upper')
    require(det_lo>=2*d*ms[0]*(ms[1]*ln(2)[0]+ms[2]*ln(3)[0]),'determinant lower')
    a,b=ln(d)
    require(all((ic+q*(0-b))//den<lo for ic,q,den in bank),'weak height envelope')
    from verify_r1 import disc_floor
    require(all((ic+q*(disc_floor(a)-b))//den<lo for ic,q,den in bank),'height certificate')
    for p in (2,3,5):
        seq=[powers(f,p**e) for e in range(4)]
        for e in range(1,4):
            require(all((a-b)%p**e==0 for a,b in zip(seq[e],seq[e-1])),'higher Frobenius')


def gram(n,r):
    cols=[[comb(i,j) for i in range(n)] for j in range(r)]
    a=[[sum(x*y for x,y in zip(c,e)) for e in cols] for c in cols]
    expected=prod((F(comb(n+j,2*j+1),comb(2*j,j)) for j in range(r)),start=F(1))
    value=bareiss(a)
    require(value==expected,'Gram identity')
    H=prod((2*j+1)*(factorial(j)*comb(2*j,j))**2 for j in range(r))
    require(value*H<=n**(r*r),'Gram upper')
    if n<=9:
        for rho in [F(19,20),F(1),F(21,20)]:
            v=F(0)
            for ii in combinations(range(n),r):
                minor=bareiss([[cols[j][i] for j in range(r)] for i in ii])
                power=sum(ii)-r*(r-1)//2
                require(0<=power<=r*(n-r),'radial exponent')
                v+=minor**2*rho**(2*power)
            require(v<=value*max(F(1),rho)**(2*r*(n-r)),'radial majorant')


def confluent():
    for nodes,ms in [([-2,0,1,3],[2,1,3,2]),([0,2],[5,4]),([-3,1,4],[1,1,1])]:
        N=sum(ms)
        mat=[[comb(t,j)*z**(t-j) if t>=j else 0
              for z,r in zip(nodes,ms) for j in range(r)] for t in range(N)]
        val=prod((nodes[j]-nodes[i])**(ms[i]*ms[j]) for j in range(len(ms)) for i in range(j))
        require(bareiss(mat)==val,'confluent determinant')
    # Equally spaced roots at radius rho saturate Hadamard at rho=1.
    for n in [8,31,128,512]:
        for rho in [F(1001,1000),F(1),F(1000,1001)]:
            det2=n**n*rho**(n*(n-1))
            require(det2<=(sum(rho**(2*j) for j in range(n)))**n,'Fourier Gram')
            if rho==1:
                require(det2==n**n,'unit-circle equality')


def reciprocal_fourier():
    # Real reciprocal polynomial formed by two rotated m-gons.
    # A rational point on the circle keeps all squared chord lengths exact.
    ns=(1,2,3,5)
    rs=(4,2,1,1)
    def reals(v):
        a=(1-v*v)/(1+v*v)
        c=[F(1),a]
        for j in range(2,2*max(ns)+1):
            c.append(2*a*c[-1]-c[-2])
        return c
    def chord(c,k):
        return 2-2*c[abs(k)]
    def angular(c):
        value=F(1)
        for i,(n,r) in enumerate(zip(ns,rs)):
            value*=chord(c,2*n)**(r*r)
            for k,v in zip(ns[:i],rs[:i]):
                value*=(chord(c,k-n)*chord(c,k+n))**(2*r*v)
        return value
    for v in (F(i,71) for i in range(1,72)):
        c=reals(v)
        if angular(c)>1:
            break
    require(angular(c)>1,'simultaneous reciprocal Fourier lower bound')
    m=7
    from math import lcm
    def sparse(n):
        vals=[F(0)]*(2*m+1)
        vals[0]=vals[-1]=1
        vals[m]=-2*c[n]
        den=lcm(*(F(z).denominator for z in vals))
        return den,[int(z*den) for z in vals]
    for i,n in enumerate(ns):
        a,f=sparse(n)
        d=2*m
        disc=F(discriminant(f),a**(2*d-1))
        require(disc==m**d*chord(c,2*n)**m,'two-coset discriminant')
        for k in ns[:i]:
            b,g=sparse(k)
            rr=F(abs(resultant(f,g)),(a*b)**d)
            require(rr==(chord(c,n-k)*chord(c,n+k))**m,'two-coset resultant')
    return v


def profile_tests():
    from random import Random
    rng=Random(163)
    def moments(w):
        n=len(w)
        return (F(sum(w),n),F(sum(x*x for x in w),n),
                F(sum((2*i+1)*v for i,v in enumerate(w)),2*n*n))
    A,K,W=moments([1]*32)
    require(A**3==2*K*W,'rectangle')
    require(F(1,2)**3==F(9,4)*F(1,3)*F(1,6),'triangle')
    for count in (8,32,128):
        A,K,W=moments(list(range(count,0,-1)))
        require(2 < A**3/(K*W) < F(9,4),'triangular steps')
    for _ in range(60):
        ms=[moments([rng.randrange(8) for _ in range(rng.randrange(3,30))])
            for _ in range(5)]
        lhs=4*sum(a*a for a,k,w in ms)**2
        rhs=9*sum(a for a,k,w in ms)*sum(k for a,k,w in ms)*sum(
            i*w for i,(a,k,w) in enumerate(ms,1))
        require(lhs<=rhs,'multiple composite families')
    for n in range(2,2000):
        fac=[]
        k=n
        for p in range(2,isqrt(n)+1):
            v=0
            while k%p==0:
                v+=1
                k//=p
            if v:
                fac.append((p,v))
        if k>1:
            fac.append((k,1))
        for cut in (1,3,7):
            incoming=sum(v*(v+1)//2*ln(p)[1] for p,v in fac if p>cut)
            base=cut if cut>1 else 2
            # One integer unit for the exact equality at n=2 and the log enclosures.
            require(incoming*ln(base)[0]<=ln(n)[1]**2+10*U,'valuation tail')


def main():
    bank=make_bank(PrimeSums(sieve(1000)))
    rows=HALF_POLYNOMIALS.splitlines()
    require(len(rows)==18, 'all degree fixtures')
    for d,line in zip(range(10,45,2),rows):
        half=[int(x) for x in line.split()]
        require(len(half)==d//2+1,'fixture degree')
        actual_polynomial(half+half[-2::-1],bank)
    for n in range(1,24):
        for r in range(1,min(n,8)+1):
            gram(n,r)
    confluent()
    profile_tests()
    v=reciprocal_fourier()
    print("Reciprocal simultaneous Fourier witness, rational parameter",v)
    for k in (1,3,7):
        plastic=[0]*(3*k+1)
        plastic[0],plastic[2*k],plastic[3*k]=1,-1,-1
        lo,hi=measure(plastic)
        # A sharper outward interval follows from one real root in (1.324,1.325)
        # and a conjugate complex pair of modulus equal to its inverse square root.
        require(ln(331,250)[1]<ln(13247,10000)[0]
                and 13247**3-13247*10000**2-10000**3<0
                and 1325**3-1325*1000**2-1000**3>0, 'plastic comparison')
        require(hi>=ln(13247,10000)[0] and lo<=ln(1325,1000)[1],
                'plastic Graeffe enclosure')
    golden=[1,-1,-1]
    require(abs(resultant(golden,powers(golden,4)))==44,'no extra base p-adic exponent')
    require(abs(resultant(powers(golden,2),powers(golden,3)))==11,'different primes')
    require(abs(resultant(golden,powers(golden,6)))==319,'direct composite node')
    for n in (10,30,96,128):
        cyclo=[1]+[0]*(n-1)+[-1]
        perturbed=cyclo.copy()
        perturbed[-1]=-2
        require(powers(cyclo,2)==graeffe(cyclo),'torsion collision')
        square=graeffe(perturbed)
        require(square[0]==1 and square[n//2]==-4 and square[-1]==4
                and all(v==0 for j,v in enumerate(square) if j not in (0,n//2,n)),
                'power-degree drop')
        require(graeffe(perturbed)==powers(perturbed,2),'synthetic powered polynomial')
    print('PASS 18 published examples, degrees 10 through 44; Gram, Frobenius, Fourier, descent')


# First half of each reciprocal polynomial, from Mossinghoff, BestByDegree_200.
HALF_POLYNOMIALS = """1 1 0 -1 -1 -1
1 1 1 0 -1 -1 -1
1 0 0 1 -1 0 0 -1
1 1 0 -1 -1 0 1 1 1
1 1 1 1 0 0 -1 -1 -1 -1
1 1 0 0 1 1 0 -1 -1 -1 -1
1 0 1 0 0 1 -1 1 0 0 1 -1
1 0 0 0 0 1 0 -1 0 0 0 0 -1
1 1 1 0 0 -1 -1 -1 -1 0 0 1 0 1
1 1 1 1 0 0 0 -1 -1 -1 -1 0 0 0 1
1 0 1 0 0 0 0 0 0 0 0 0 0 1 0 1
1 1 1 1 0 -1 -1 -2 -1 0 0 1 1 0 0 0 -1
1 0 1 0 0 1 -1 1 -1 0 0 -1 1 -1 0 0 -1 1
1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 -1 -1
1 1 0 -1 -1 0 0 -1 -1 0 1 1 0 0 1 1 0 -1 -1 -1
1 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0 0 1
1 0 1 0 0 0 -1 1 -1 1 0 0 1 -1 1 -1 1 0 0 1 -1 1
1 0 0 0 0 0 0 1 0 0 0 0 0 0 0 -1 0 0 0 0 0 0 -1"""


if __name__=='__main__':
    main()
