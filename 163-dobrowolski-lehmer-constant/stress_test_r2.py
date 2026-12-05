"""Independent integer and rational checks of the reciprocal and signature arguments."""
from fractions import Fraction as F
from math import comb, prod
import verify_r2 as v
import stress_test_r1 as s

check=v.check
U=v.U


def trace_polynomial(f):
    m=(len(f)-1)//2
    check(len(f)==2*m+1 and f==f[::-1],'reciprocal input')
    sums=[[2],[0,1]]
    for j in range(2,m+1):
        p=[0]+sums[-1]
        for i,z in enumerate(sums[-2]):
            p[i]-=z
        sums.append(p)
    out=[f[m]]+[0]*m
    for j in range(1,m+1):
        for i,z in enumerate(sums[j]):
            out[i]+=f[m-j]*z
    return out[::-1]


def val(p,x):
    r=0
    for a in p:r=r*x+a
    return r


def remainder(a,b):
    a=list(map(F,a))
    while len(a)>=len(b):
        k=a[0]/b[0]
        for j,c in enumerate(b):a[j]-=k*c
        while a and not a[0]:a.pop(0)
    return a


def count_interval(f,left,right):
    m=len(f)-1
    seq=[f,[c*(m-i) for i,c in enumerate(f[:-1])]]
    while True:
        t=remainder(seq[-2],seq[-1])
        if not t:break
        seq.append([-v for v in t])
    def changes(x):
        signs=[val(p,x) for p in seq]
        signs=[a>0 for a in signs if a]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    return changes(left)-changes(right)


def gram(N,r):
    return prod((F(comb(N+j,2*j+1),comb(2*j,j)) for j in range(r)),start=F(1))


def fraction_det(mat):
    from math import lcm
    factors=[lcm(*(F(x).denominator for x in row)) for row in mat]
    return F(s.bareiss([[int(v*h) for v in row] for row,h in zip(mat,factors)]),prod(factors))


def gram_cols(cols):
    return fraction_det([[sum(x*y for x,y in zip(a,b)) for a in cols] for b in cols])


def coupled_blocks():
    for N in (4,7,10,16):
        for r in range(1,min(4,N//2)+1):
            for rho in (F(101,100),F(6,5),F(2)):
                cols=[[comb(i,j)*z**(i-j) if i>=j else 0 for i in range(N)]
                      for z in (rho,1/rho) for j in range(r)]
                actual=gram_cols(cols)
                bound=(rho-1/rho)**(2*r*r)*gram(N,2*r)*rho**(2*r*(N-2*r))
                ordinary=gram(N,r)**2*rho**(2*r*(N-r))
                check(0<actual<=min(bound,ordinary),'merged divided differences')
                if N==2*r:check(actual==bound,'square confluent equality')
                if rho==F(101,100):check(bound<ordinary,'near-pair savings')
            j=lambda k:prod((2*i+1)*(comb(2*i,i)*s.factorial(i))**2 for i in range(k))
            check(gram(N,2*r)/gram(N,r)**2<=F(N**(2*r*r)*j(r)**2,j(2*r)),
                  'finite product in merge ratio')
    for d in (2,6,42,5568):
        w=v.witness({1:7,2:4,4:2},v.prime_power_edges(4))
        N=d*w.mass
        ratio=prod(F(N**(r*r),prod((2*j+1)*(s.factorial(j)*comb(2*j,j))**2
                                    for j in range(r)))/gram(N,r) for r in [7,4,2])
        lo,hi=v.L(ratio.numerator,ratio.denominator)
        lower=v.gram_correction(w,d)
        check(lower<=hi and lower+256>=lo,'complete Gram logarithm enclosure')


def oversampling():
    # The column-remainder map has the identity on the first N columns.
    roots=[(-2,2),(1,3),(3,1)]
    f=[1]
    for root,r in roots:
        for _ in range(r):
            new=[0]*(len(f)+1)
            for i,c in enumerate(f):new[i]-=root*c;new[i+1]+=c
            f=new
    N=len(f)-1
    det=lambda rows:s.bareiss([[sum(x*y for x,y in zip(a,b)) for b in rows] for a in rows])
    square=s.bareiss([[comb(i,j)*a**(i-j) if i>=j else 0 for i in range(N)]
                      for a,r in roots for j in range(r)])
    for extra in (1,2,6,10):
        D=N+extra
        jets=[[comb(i,j)*a**(i-j) if i>=j else 0 for i in range(D)]
              for a,r in roots for j in range(r)]
        R=[[int(i==j) for j in range(N)] for i in range(N)]
        for col in range(N,D):
            prev=[row[-1] for row in R]
            for i in range(N):R[i].append((prev[i-1] if i else 0)-f[i]*prev[-1])
        shifts=[[0]*i+f+[0]*(extra-i-1) for i in range(extra)]
        check(det(jets)==square**2*det(R),'rectangular resultant cancellation')
        check(det(R)==det(shifts)>1,'kernel covolume')
        check(all(sum(x*y for x,y in zip(a,b))==0 for a in R for b in shifts),'kernel basis')


def polynomials():
    examples=s.HALF_POLYNOMIALS.splitlines()
    for line in examples:
        half=list(map(int,line.split()))
        f=half+half[-2::-1]
        m=len(half)-1;d=2*m
        lo,hi=s.measure(f)
        a,b=v.L(d)
        check(lo*U>v.TARGETS[1][0]*v.r1.profile_upper(a),'published height')
        traces={}
        for n in (1,2,3,4,6):
            h=s.powers(f,n)
            T=trace_polynomial(h)
            G=s.discriminant(T)
            check(s.discriminant(h)==G**2*abs(val(T,2)*val(T,-2)),'reciprocal discriminant')
            traces[n]=(h,T)
        for i,j,p,e in [(1,4,2,1),(2,4,2,2),(2,6,3,1),(3,6,2,1)]:
            hi1,ti=traces[i];hj,tj=traces[j]
            A=abs(s.resultant(ti,tj))
            check(A and A%p**(e*m)==0 and A*A==abs(s.resultant(hi1,hj)),
                  'trace resultant and lifted edge')
        T=traces[1][1]
        # All roots of T lie in this rational Cauchy interval.
        X=2+max(map(abs,T))
        reals=count_interval(T,-X,X)
        unit_pairs=count_interval(T,-2,2)
        check(0<=unit_pairs<=reals<=m,'trace-field signature')
        disc=s.discriminant(T)
        errscale=max(1,v.cube_floor(5*m))
        err=min(v.up(9*U,j*j)+v.up(355*j*U,100*m) for j in (errscale,errscale+1))
        check(v.L(disc)[1]>=m*(3108*U//1000-err)+reals*U,'analytic Gaussian discriminant')
        # Direct Chebyshev basis determinant on this orbit, via discriminants.
        check(s.discriminant(f)>=disc**2,'trace basis arithmetic')
    return len(examples)


def spherical_tests():
    # Evaluate the Jacobi polynomial recurrence at a rational spectral bound;
    # if all leading principal minors are positive it lies above every root.
    for D in (65,257,1025,4097):
        k=(D+15)//16
        width=min(k,10)
        unit=F(1,16)-F(width,D)
        if unit<=0:continue
        sq=unit*(1+unit-F(3,D))/(1+F(2,16)+F(2,D))**2
        eta=F(2*U-v.up(22**2*U,(7*(width+1))**2),U)*F(v.isqrt(sq.numerator*U**2//sq.denominator),U)
        last,now=F(1),eta
        negative=False
        for j in range(1,k+1):
            a2=F(j*(j+D-3),(2*j+D-2)*(2*j+D-4))
            last,now=now,eta*now-a2*last
            negative|=now<0
        check(negative,'spherical spectral lower bound')
    check(v.modulus_ablation()<F(922,1000),'factorial obstruction')


def main():
    s.main()
    coupled_blocks()
    oversampling()
    spherical_tests()
    count=polynomials()
    print('PASS R2: reciprocal pairs, Gram enclosures, signature, trace resultants,')
    print('rectangular kernel, spherical recurrence and all',count,'polynomials including Lehmer.')


if __name__=='__main__':
    main()
