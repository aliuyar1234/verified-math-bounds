"""Exact verification for track 163, second round. Run with python3 -B."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
import verify_r1 as r1

U = r1.U


def prime_power_edges(limit):
    """Undirected graph represented once per prime-power quotient."""
    edges = []
    for p in r1.sieve(limit):
        power = p
        while power <= limit:
            for m in range(1, limit // power + 1):
                k, v = m, 1
                while k % p == 0:
                    k //= p
                    v += 1
                edges.append((m, m * power, p, v))
            power *= p
    return edges

from bisect import bisect_right
from typing import NamedTuple

L = r1.ln
up = r1.up
check = r1.require
K = 1024
# Exponents in the auxiliary functions are integers divided by 1000.
AUX = [(678,(0,1)),(600,(-1,1)),(115,(-2,1)),(214,(1,-3,1)),
       (24,(2,-4,1)),(69,(-1,6,-5,1)),(8,(-1,8,-6,1)),
       (5,(-2,9,-6,1)),(23,(1,-7,13,-7,1))]


def aux_bounds():
    # On a real interval evaluate the polynomial by interval Horner.
    def lower(a,b,real):
        loss=0
        for weight, poly in AUX:
            lo=hi=F(0)
            for v in reversed(poly):
                if not real:
                    v=abs(v)
                lo,hi=min(lo*a,lo*b)+v,max(hi*a,hi*b)+v
            z=max(abs(lo),abs(hi))
            loss+=weight*L(z.numerator,z.denominator)[1]
        return a*U-loss//1000-1
    for real,target in [(True,1725),(False,-340)]:
        cells=[(F(0),F(32))]
        while cells:
            a,b=cells.pop()
            if lower(a,b,real)>target*U//1000:
                continue
            check(b-a>F(1,2**28),'auxiliary polynomial grid')
            mid=(a+b)/2
            cells.extend([(a,mid),(mid,b)])
        deg=sum(w*(len(p)-1) for w,p in AUX)
        loss=sum(w*L(sum(map(abs,p)))[1] for w,p in AUX)
        check(32000>deg and 32000*U-deg*L(32)[1]-loss>target*U,
              'auxiliary function beyond 32')


def exp_lower(a):
    term=total=U
    for j in range(1,80):
        term=term*a//(j*U)
        total+=term
    return total


def exp_upper(a):
    if a<0:
        return up(U*U,exp_lower(-a))
    check(a<24*U,'positive exponential input')
    term=total=U
    for j in range(1,100):
        term=up(term*a,j*U)
        total+=term
    return total+term


@lru_cache(None)
def logj(r):
    while len(_j)<=r:
        i=len(_j)-1
        lo,hi=L(2*i+1)
        _j.append((_j[-1][0]+lo+2*_v[-1][0],_j[-1][1]+hi+2*_v[-1][1]))
        lo,hi=L(2*(2*i+1))
        _v.append((_v[-1][0]+lo,_v[-1][1]+hi))
    return _j[r]
_j=[(0,0)]
_v=[(0,0)]


class Witness(NamedTuple):
    base: int
    mass: int
    q: int
    height: int
    radial: int
    intercept: int
    moments: tuple
    inv_merge: int  # upper bound on 1 / C_r, scaled by U


@lru_cache(None)
def moment(r,j):
    # sum_{i=1}^{r-1} (r-i)i^(2j), by second differences.
    vals,sums=_moment_cache.setdefault(j,([0],[0]))
    while len(vals)<=r:
        i=len(vals)-1
        sums.append(sums[-1]+i**(2*j))
        vals.append(vals[-1]+sums[-1])
    return vals[r]

_moment_cache={}


@lru_cache(maxsize=24000)
def gram_correction(w,d):
    N2=(w.mass*d)**2
    power=N2
    gain=0
    for j,M in enumerate(w.moments,1):
        gain+=M*U//(j*power)
        # rho <= 1/d^2, so the remaining unrounded series is bounded
        # by this term times 1/(d^2-1).
        if M*U<j*power*(d*d-1):
            break
        power*=N2
    else:
        check(M*U<j*(power//N2)*(d*d-1),'Gram tail precision')
    return gain


def witness(weights,edges):
    r=weights[1]
    S=sum(weights.values())
    Q=sum(v*v for v in weights.values())
    H=sum(n*v for n,v in weights.items())
    T=sum(n*v*v for n,v in weights.items())
    a=sum(2*weights.get(m,0)*weights.get(n,0)*k*L(p)[0]
          for m,n,p,k in edges)
    I=a+sum(logj(v)[0] for v in weights.values())-Q*L(S)[1]
    # The complete logarithmic Gram product is evaluated by an enclosed series.
    from collections import Counter
    counts=Counter(weights.values())
    moments=tuple(sum(amount*moment(v,j) for v,amount in counts.items())
                  for j in range(1,33))
    lnC=(logj(2*r)[0]-2*logj(r)[1])//(2*r*r)
    return Witness(r,S,Q,H,T,I,moments,exp_upper(-lnC))


def profile(params):
    A,B,D,cap=params
    edges=prime_power_edges(cap)
    weights={1:K}
    thresholds=[(2*i+1)*(D*U//1000-L(2*i+1,2*K)[0])//(2*K) for i in range(K)]
    check(all(a<=b for a,b in zip(thresholds,thresholds[1:])),'ordered profile thresholds')
    for _ in range(5):
        gains=[0]*(cap+1)
        for m,n,p,k in edges:
            z=k*L(p)[0]
            gains[n]+=weights.get(m,0)*z
            gains[m]+=weights.get(n,0)*z
        weights={1:K}
        for n in range(2,cap+1):
            t=bisect_right(thresholds,gains[n]//K-A*U//1000-B*n*U//1000000)
            if t:
                weights[n]=t
    return weights,edges


@lru_cache(None)
def packing(m):
    # m is a lower bound for the trace degree. Bounds are uniform above m.
    err=up(2*U+L(m+1)[1],m)
    bl=-up(2*L(m+1)[1],m)
    best=bl
    if m>=256:
        # All dimensions m' >= m satisfy the same entropy and spectral estimates.
        D=m+1
        for inverse in (12,16,20,24):
            v=F(1,inverse)+F(1,D)
            av=1+v
            ent=av*L(av.numerator,av.denominator)[1]-v*L(v.numerator,v.denominator)[0]
            size=up(D*ent.numerator,m*ent.denominator)
            for width in (6,10,16,24,40,64):
                j=F(1,inverse)-F(width,D)
                if j<=0:continue
                a2=j*(1+j-F(3,D))/(1+F(2,inverse)+F(2,D))**2
                factor=2*U-up(22**2*U,(7*(width+1))**2)
                eta=factor*isqrt(a2.numerator*U**2//a2.denominator)//U
                gap=min(U//100, up(3*U,m))
                s=eta-gap
                if s<=0:continue
                cost=up(2*L(U,gap)[1],m)
                best=max(best,-L(U-s,U)[1]-2*size-cost)
    return U+L(314159,100000)[0]-err+best


def cube_floor(n):
    lo,hi=0,1 << ((n.bit_length()+2)//3)
    while hi-lo>1:
        mid=(hi+lo)//2
        if mid**3<=n:lo=mid
        else:hi=mid
    return hi if hi**3<=n else lo


@lru_cache(maxsize=4096)
def fields(a,analytic):
    d=max(2,exp_lower(min(a,25*U))//U)
    m=max(1,d//2)
    if analytic:
        # gamma + log(4*pi) > 3.108; optimize the Gaussian scale as an integer.
        b=max(1,cube_floor(5*m))
        err=min(up(9*U,j*j)+up(355*j*U,100*m) for j in (b,b+1))
        return 4108*U//1000-err,U
    # Finite excluded values are the roots of the polynomials P(X^2).
    colors=1+sum(2*(len(p)-1) for _,p in AUX)
    base_m=m if m<256 else (m//(1 << max(0,m.bit_length()-7)))*(1 << max(0,m.bit_length()-7))
    floor=packing(base_m)-up(2*L(colors)[1],m)
    # chord from h=1 to h=1.725, then fall back to the ordinary packing.
    slope=up(2065*L(1725,1000)[1],725)
    return floor+L(1725,1000)[0],slope


@lru_cache(maxsize=None)
def merge_cost(w,slope):
    # The tangent to f log f gives a uniform result for every signature.
    r,S,q=w.base,w.mass,w.q
    h=up(slope*q,r*r)-U
    if h>=23*U:
        return None
    return up(4*S*r*r*w.inv_merge*exp_upper(h),U)


def bound(w,a,b,analytic,degree_hi):
    base,S,q,H,T,I,_,_=w
    normal=r1.profile_upper(a)
    delta,slope=fields(a,analytic)
    # Exact radial degree correction and a lower enclosure of the full Gram correction.
    den=2*S*H*U-2*T*U//degree_hi
    correction=gram_correction(w,degree_hi)
    basic=I+q*(r1.disc_floor(a)-b)+correction
    best=basic*U//den
    cost=merge_cost(w,slope)
    if cost is not None:
        num=I+q*(delta-b)+correction
        best=max(best,num*U//(den+cost))
    return best*U//normal

# Each row sets the two linear penalties, the logarithmic penalty, and the exponent cap.
PARAMS = [
    (911, 78172, 1735, 35),
    (930, 71704, 2119, 41),
    (953, 65337, 2550, 45),
    (974, 61679, 2826, 47),
    (999, 57310, 3204, 51),
    (1020, 52968, 3640, 57),
    (1042, 48829, 4115, 65),
    (1063, 45063, 4612, 71),
    (1091, 41665, 5122, 77),
    (1116, 38678, 5641, 87),
    (1135, 36076, 6160, 93),
    (1147, 33994, 6625, 105),
    (1171, 31825, 7152, 113),
    (1194, 30011, 7649, 117),
    (1206, 28358, 8162, 131),
    (1218, 26821, 8682, 141),
    (1231, 25391, 9208, 143),
    (1245, 24079, 9734, 161),
    (1259, 22889, 10253, 171),
    (1272, 21783, 10776, 183),
    (1287, 20765, 11299, 185),
    (1317, 18959, 12342, 215),
    (1338, 17417, 13383, 237),
    (1363, 16071, 14421, 261),
    (1389, 14893, 15457, 287),
    (1410, 13865, 16491, 315),
    (1429, 12953, 17523, 341),
    (1445, 12136, 18554, 363),
    (1463, 11399, 19584, 393),
    (1480, 10735, 20612, 425),
    (1498, 10132, 21639, 453),
    (1517, 9584, 22665, 483),
    (1535, 9087, 23690, 513),
    (1548, 8634, 24715, 551),
    (1574, 7830, 26761, 621),
    (1605, 7143, 28804, 687),
    (1631, 6554, 30845, 765),
    (1677, 5595, 34921, 915),
    (1719, 4847, 38989, 1073),
    (1759, 4253, 43051, 1263),
    (1808, 3561, 49136, 1553),
    (1884, 2755, 59259, 2085),
    (1947, 2209, 69365, 2681),
    (2004, 1820, 79458, 3335),
    (883, 88911, 1198, 27),
    (881, 89766, 1159, 27),
    (884, 88010, 1241, 27),
    (894, 82925, 1489, 33),
    (918, 76333, 1838, 35),
    (937, 69701, 2248, 41),
    (965, 63345, 2695, 47),
    (998, 57664, 3171, 51),
    (1021, 52735, 3666, 57),
    (1045, 48354, 4173, 65),
    (1067, 44515, 4689, 75),
    (1095, 41135, 5209, 83),
    (1119, 38196, 5732, 87),
    (1137, 35622, 6258, 93),
    (1154, 33308, 6785, 107),
    (1179, 31218, 7311, 117),
    (1200, 29380, 7838, 117),
    (1211, 27741, 8365, 135),
    (1225, 26233, 8891, 143),
    (1237, 24858, 9416, 155),
    (1250, 23593, 9941, 161),
    (1279, 21359, 10988, 185),
    (1310, 19464, 12031, 203),
    (1330, 17858, 13072, 233),
    (1356, 16453, 14111, 255),
    (1380, 15230, 15147, 281),
    (1405, 14158, 16182, 297),
    (1424, 13214, 17215, 321),
    (1440, 12371, 18246, 357),
    (1458, 11612, 19276, 387),
    (1475, 10927, 20305, 413),
    (1492, 10306, 21332, 447),
    (1512, 9742, 22359, 471),
    (1530, 9231, 23384, 507),
    (1556, 8338, 25432, 575),
    (1584, 7577, 27478, 645),
    (1615, 6927, 29520, 713),
    (1662, 5880, 33598, 867),
    (1704, 5072, 37669, 1025),
    (1747, 4432, 41733, 1205),
    (1797, 3695, 47820, 1487),
    (1876, 2842, 57945, 2007),
    (1940, 2270, 68053, 2597),
    (1998, 1864, 78148, 3255),
    (1175, 31564, 7220, 113),
    (1181, 31081, 7348, 117),
    (1188, 30612, 7477, 117),
    (1197, 29718, 7735, 117),
    (1201, 29291, 7865, 117),
    (1203, 28876, 7995, 117),
    (1208, 28073, 8255, 131),
    (1211, 27681, 8385, 135),
    (1214, 27298, 8515, 135),
    (1221, 26553, 8776, 143),
    (1225, 26191, 8907, 143),
    (1228, 25838, 9037, 143),
    (1233, 25159, 9298, 153),
    (1237, 24827, 9429, 155),
    (1240, 24503, 9559, 155),
    (1247, 23874, 9820, 161),
    (1250, 23571, 9951, 161),
    (1254, 23272, 10081, 167),
    (1261, 22693, 10342, 171),
    (1264, 22413, 10473, 177),
    (1268, 22138, 10603, 177),
    (1275, 21606, 10864, 185),
    (1279, 21346, 10994, 185),
    (1283, 21094, 11125, 185),
    (1289, 20605, 11385, 195),
    (1293, 20366, 11516, 197),
    (1297, 20131, 11646, 201),
    (1306, 19675, 11906, 203),
    (1310, 19455, 12036, 203),
    (1313, 19241, 12166, 203),
    (1358, 16373, 14175, 255),
    (1361, 16212, 14305, 261),
    (1364, 16055, 14434, 261),
    (1366, 15900, 14564, 267),
    (1369, 15747, 14694, 267),
    (1372, 15597, 14823, 273),
    (1375, 15449, 14953, 275),
    (1382, 15160, 15211, 281),
    (1385, 15018, 15341, 287),
    (1389, 14879, 15470, 287),
    (1393, 14743, 15599, 287),
    (1396, 14609, 15729, 287),
    (1399, 14477, 15858, 297),
    (1402, 14348, 15987, 297),
    (1406, 14097, 16246, 297),
    (1408, 13974, 16375, 311),
    (1410, 13852, 16504, 315),
    (1413, 13732, 16633, 317),
    (1416, 13613, 16762, 321),
    (1419, 13497, 16891, 321),
    (1421, 13382, 17020, 321),
    (1425, 13159, 17279, 335),
    (1427, 13050, 17408, 335),
    (1429, 12941, 17537, 341),
    (1431, 12835, 17666, 341),
    (1432, 12730, 17795, 341),
    (1434, 12626, 17923, 353),
    (1437, 12523, 18052, 357),
    (1441, 12322, 18310, 363),
    (1443, 12223, 18439, 363),
    (1445, 12126, 18568, 371),
    (1448, 12030, 18696, 371),
    (1450, 11935, 18825, 377),
    (1452, 11841, 18954, 377),
    (1454, 11749, 19083, 383),
    (1459, 11567, 19340, 387),
    (1461, 11478, 19469, 393),
    (1463, 11390, 19597, 393),
    (1465, 11304, 19726, 401),
]


def bank():
    return [witness(*profile(p)) for p in PARAMS]


def degree_upper(b):
    return 1 << up(b,r1.LOG2[0])


def constants():
    atan=lambda p,n:sum((F((-1)**j,(2*j+1)*p**(2*j+1)) for j in range(n)),F(0))
    check(16*atan(5,8)-4*atan(239,1)>F(314159,100000)
          and 16*atan(5,9)-4*atan(239,2)<F(22,7),'Machin enclosure')
    check(1965*U//1000<2*U-up(22**2*U,(7*17)**2),'Jacobi cosine')
    gamma_lo=sum((F(1,j) for j in range(1,10001)),F(0))-F(L(10001)[1],U)
    check(gamma_lo+F(L(4*314159,100000)[0],U)>F(3108,1000),'Euler constant')
    check(F(355,100)**2>4*F(22,7),'Gaussian pole')
    check(2*U*9<49*8*3**49,'log remainder')
    check(exp_lower(3*U)>20*U,'majorant for small degree')


def prime_constants(tab):
    # theta(X) in [.918 X,1.109 X] for X>=100000. Check the transition
    # at groups of 64 primes, using a downward logarithm on each group.
    ps=tab.primes
    low=high=0
    for j in range(0,len(ps)-64,64):
        if ps[j]>11_000_000:break
        end=j+64
        if ps[j]>=90000:
            check(low*1000>=918*ps[end]*U and
                  (high+64*L(ps[end-1])[1])*1000<=1109*ps[j]*U,
                  ('theta block',ps[j]))
        low+=64*L(ps[j])[0]
        high+=64*L(ps[end-1])[1]
        # At small indices the first block is too wide for tight logs.
        if end==1024:
            low=sum(L(p)[0] for p in ps[:end])
            high=sum(L(p)[1] for p in ps[:end])
    x=10_000_000
    A=(F(L(2)[0],2*U)+F(L(3)[0],3*U)+F(L(5)[0],5*U)-F(L(30)[1],30*U))
    Ah=(F(L(2)[1],2*U)+F(L(3)[1],3*U)+F(L(5)[1],5*U)-F(L(30)[0],30*U))
    check(all((n-n//2-n//3-n//5+n//30) in (0,1) for n in range(30)),'factorial weights')
    check(all(n-n//2-n//3-n//5+n//30==1 for n in range(1,6)),'upper weights')
    logx=F(L(x)[1],U)
    err=5*(1+logx)
    check(A-err/x-F(2,isqrt(x))-2*logx/F(L(2)[0],U)/40000>F(918,1000),
          'theta analytic lower') # x^(2/3)>40000
    check(40000**3<x*x,'power threshold')
    # Stop at X/6^k<30; the leftover psi is at most 30 log 30.
    check(F(6,5)*Ah+(err*(1+logx/F(L(6)[0],U))+30*F(L(30)[1],U))/x<F(1109,1000),
          'theta analytic upper')
    # Partial-summation starting value I=pi(x)-theta(x)/log x.
    j=bisect_right(ps,100000)
    tl=sum(L(p)[0] for p in ps[:j])
    th=sum(L(p)[1] for p in ps[:j])
    z=F(L(100000)[0],U)
    zh=F(L(100000)[1],U)
    check(j-F(th,U)/z>=F(918,1000)*100000/z**2,'lower integral anchor')
    check(j-F(tl,U)/zh<=F(138,1000)*100000/zh,'upper integral anchor')
    # I <= .138 x/log x since .138(log x-1) >= 1.109.
    check(F(138,1000)*(z-1)>F(1109,1000),'upper integral derivative')
    # For p>=100000, pi(p)<=1.247p/log p; smaller primes checked directly.
    for i,p in enumerate(ps[:j],1):
        check(1247*p*U>=1000*i*L(i)[1], 'small index lower')
    # Bound p_i above by 1.10 i(log i + log log i -.65) above index 100000.
    # Initial indices >= 100 are checked individually.
    check(sum(ps[:99])<55000, "first 99 primes")
    for i,p in enumerate(ps[:100000],1):
        if i>=100:
            z=L(i)[0]
            check(110*i*(z+L(z,U)[0]-65*U//100)>=100*p*U,('small index upper',i))
    z=F(L(100000)[0],U)
    check(z>11 and F(L(11)[1],U)/11<F(22,100),'threshold logarithm')
    # log X <= z+log z+.32; log X/(1+1/log X) <= log X-1+1/12.
    check(F(L(110,100)[1],U)+F(22,100)<F(32,100),'upper inverse proof')
    check(F(918,1000)*F(110,100)>1 and F(65,100)<1-F(32,100)-F(1,12)
          +(F(918,1000)*F(110,100)-1)*(11-F(65,100)), 'inverse margin')


def tail():
    # For y>=10 use multiplicities 2 and 1 on nested prime prefixes.
    # y-dependent parameters are bounded on rational intervals through y=50.
    low=lambda x:F(L(x.numerator,x.denominator)[0],U)
    high=lambda x:F(L(x.numerator,x.denominator)[1],U)
    check(L(23000)[0]>10*U and exp_lower(10*U)>22000*U,'tail start')
    check(L(1247,1000)[1]<222*U//1000,'lower index constant')
    check(L(2_000_000)[0]>14*U and L(15)[1]<3*U,'prefix constants')
    # For theta prefixes the sqrt(s) treatment costs log(V)/sqrt(s).
    check(F(1)+F(222,1000)+F(2,14)+F(3,1400)<F(137,100),'theta prefix')
    # Sum i log(s/i) using integral of i log i (see report).
    check(F(5,1_000_000)*20<F(1,1000),'prime sum rounding')
    best_min=10*U
    for j in range(200,1001):
        l=F(j,20)
        h=F(j+1,20) if j<1000 else None
        best=F(0)
        for b1,b2 in [(F(53,100),F(91,100)),(F(44,100),F(82,100)),(F(33,100),F(68,100))]:
            if l<11 and b1<F(1,2):continue
            if l>=11:
                check(exp_lower(11*U)>59000*U,'prefix size at eleven')
            # ceil effects <=1/t^2, t>=2200; min s >= 2 million at y=10.
            check(b1*(2200 if l<11 else 5000)**2>=2_000_000,'prefix threshold')
            D=[];E=[]
            for b in (b1,b2):
                v0=2-(2*high(l)-low(b))/l
                # (log y + c)/y decreases for these lower-side constants.
                D.append(2-(high(l)+F(137,100)-low(b)-low(v0))/l)
                # the function (log y - log(2b) +1.10)/y decreases above ten.
                E.append(2 if h is None else 2-(low(h)-high(2*(b+F(1,2200**2)))+F(110,100))/h)
            gt=b1*D[0]+b2*D[1]
            # ceil(gt*t) needs no exponentiation or evaluation on actual degree.
            a=gt+F(1,2200)
            s=b1+b2+F(2,2200**2)
            q=a*a+3*b1+b2+F(4,2200**2)
            prime=sum(F(551,1000)*(b+F(1,2200**2))**2*e for b,e in zip((b1,b2),E))
            c=(gt*gt-q*(1+F(3,2200))/2)/((s+a/2200)*(prime+F(1,10**7)))
            best=max(best,c)
        best_min=min(best_min,int(best*U))
    return best_min


def medium(tab):
    # Use one height of prime columns or two nested prefixes.
    low=high=bridge=10*U
    a=80*U
    while a<23000*U:
        b=min(23000*U,a+a//400)
        t=a*U//L(a,U)[1]
        best=0
        for b1,b2 in [(0,80),(0,100),(0,120),(35,70),(45,80),(55,95),(65,110)]:
            s1=b1*t*t//(100*U**2)
            s2=b2*t*t//(100*U**2)
            if s2>=len(tab.primes):continue
            for ka in (130,150,180,210,240,270):
                k=ka*t//(100*U)
                S=k+s1+s2
                H=k+tab.sums[s1]+tab.sums[s2]
                Q=k*k+3*s1+s2
                I=2*k*(tab.gain(s1)+tab.gain(s2))-Q*L(S)[1]
                if k<=512:I+=logj(k)[0]
                best=max(best,r1.coefficient((I,Q,2*S*H),a,b))
        low=min(low,best)
        if b>=4096*U:bridge=min(bridge,best)
        if b>=8192*U:high=min(high,best)
        a=b
    return low,high,bridge

# Rounded dual for the restricted divisors-of-2310 factorial program.
MOD_DUAL = {1: 397797931480, 2: 196907310733, 3: 74548943206, 5: 65656957308, 9: 59376912981, 13: 12713736316, 14: 2713867485, 15: -21462023879, 19: 41919626008, 21: -850477334, 23: 18629594040, 31: 2118597286, 34: 3276152709, 36: -15282855525, 41: 17612275757, 43: 7954500739, 61: 2445995197, 69: 3104716085, 72: -724580129, 77: 4096774148, 108: -1163770587, 143: 3625876294, 160: -423886056, 188: 1918747860, 216: -362290065, 323: 1830348291, 461: 570161425, 543: 630093433, 945: -416134945, 1055: 1242776722, 1232: 600127429}
MOD_EQ = (-7745002803516, 0)


def modulus_ablation():
    Q=2310
    e,f=MOD_EQ
    scale=10**12
    bound=F(f+sum(max(0,v) for v in MOD_DUAL.values()),scale)
    for k in range(1,Q+1):
        if Q%k:continue
        model=F(sum(v*(n//k) for n,v in MOD_DUAL.items()),scale)+F(e,scale*k)
        if k==1:model+=F(f,scale)
        lo,hi=L(k)
        error=max(abs(-F(lo,U*k)-model),abs(-F(hi,U*k)-model))
        bound+=32*error
    check(bound<F(922,1000),'factorial dual')
    return bound


def certify_finite(profiles, targets):
    # A single feasible witness for a cell suffices. Bisect difficult cells.
    checked=[]
    for mode,(target,mtarget) in enumerate(targets):
        previous=0
        count=0
        low=mlow=10*U
        cells=[(a*U//2,(a+1)*U//2) for a in range(159,0,-1)]
        while cells:
            a,b=cells.pop()
            hi=degree_upper(b)
            best=bound(profiles[previous],a,b,mode,hi)
            if best<=target or r1.companion(best,a)<=mtarget:
                scores=[bound(w,a,b,mode,hi) for w in profiles]
                best=max(scores)
                previous=scores.index(best)
            mc=r1.companion(best,a) if best>0 else 0
            if best>target and mc>mtarget:
                low=min(best,low)
                mlow=min(mc,mlow)
                count+=1
                continue
            check(b-a>U//1000000,('uncovered cell',mode,a,b,best,mc))
            mid=(a+b)//2
            cells.extend([(mid,b),(a,mid)])
        checked.append((count,low,mlow))
    return checked


def ablation(profiles):
    d=5568
    a,b=L(d)
    R=r1.PROFILE_DATA.splitlines()
    ps=list(r1.sieve(2000))
    bank1=[r1.witness((v:=list(map(int,l.split())))[0],v[1:],ps) for l in R]
    baseline=max(r1.coefficient(w,a,b) for w in bank1)
    print('Degree 5568, R1:',r1.decimal_string(baseline))
    for label,mode,delta,slope in [
        ('ordinary packing',False,r1.disc_floor(a),0),
        ('spherical code only (full degree)',False,packing(d),0),
        ('analytic formula, signature omitted',True,fields(a,True)[0]-U,0),
        ('trace signature and merged pairs, elementary',False,*fields(a,False)),
        ('trace signature and merged pairs, analytic',True,*fields(a,True))]:
        scores=[]
        for w in profiles:
            den=2*w.mass*w.height*U-2*w.radial*U//d
            num=w.intercept+w.q*(delta-b)+gram_correction(w,d)
            if slope:den+=merge_cost(w,slope)
            scores.append(num*U//den*U//r1.profile_upper(a))
        print(label,r1.decimal_string(max(scores)),'profile',scores.index(max(scores)))
    # Isolate all arithmetic switches on a common composite witness.
    idx=max(range(len(profiles)),key=lambda i:bound(profiles[i],a,b,True,d))
    weights,edges=profile(PARAMS[idx]);w=profiles[idx]
    prime_set=set(ps)
    prime=witness({n:r for n,r in weights.items() if n==1 or n in prime_set},edges)
    for label,ww in [('drop all composite columns',prime),('retain composite columns',w)]:
        print(label,r1.decimal_string(bound(ww,a,b,True,d)))
    den=2*w.mass*w.height*U+merge_cost(w,U)
    num=w.intercept+w.q*(fields(a,True)[0]-b)
    for label,nn,dd in [('coarse Gram and radial',num,den),('exact radial',num,den-2*w.radial*U//d),
                         ('exact radial and Gram',num+gram_correction(w,d),den-2*w.radial*U//d)]:
        print(label,r1.decimal_string(nn*U//dd*U//r1.profile_upper(a)))
    print('winning exponents (n,r) at 5568',sorted(weights.items()))
    # Force each small composite into the winning profile, retaining every edge.
    edges=prime_power_edges(max(160,max(weights)))
    for amount in (1,32):
        vals=[]
        for n in (4,6,8,9,10,12,14,15,16,25,27,35,49,121):
            trial=dict(weights)
            trial[n]=trial.get(n,0)+amount
            vals.append((bound(witness(trial,edges),a,b,True,d),n))
        print('best forced composite increment',amount,max(vals)[1],r1.decimal_string(max(vals)[0]))
    signfree=fields(a,True)[0]-U
    # In trace coordinates use the actual cutoff N/2, angular derivative norms,
    # and the integral bound for the sum of t^(2j), including j=0.
    factorial_logs=[0]
    ratios=[0]
    for j in range(1,2*K+1):
        factorial_logs.append(factorial_logs[-1]+L(j)[0])
    for j in range(K):
        ratios.append(ratios[-1]+2*factorial_logs[j]+L(2*j+1)[0])
    tw=weights
    edge_gain=sum(2*tw.get(m,0)*tw.get(n,0)*k*L(p)[0] for m,n,p,k in edges)
    M=d*w.mass//2
    trace_num=edge_gain+w.q*(signfree-L(M)[1])-w.mass*L(4)[1]+sum(ratios[r] for r in tw.values())
    trace=trace_num*(d//2)//(2*(M-1)*w.height)*U//r1.profile_upper(a)
    full=(w.intercept+w.q*(signfree-b))*d//(2*d*w.mass*w.height-2*w.radial)*U//r1.profile_upper(a)
    print('matched signature-free full / symmetric Laurent column bound',
          r1.decimal_string(full),r1.decimal_string(trace))
    # Oversampling ablation with only det(R R*) >= 1 in the rectangular identity.
    for scale in (F(101,100),F(11,10),F(2)):
        radial=scale*2*w.mass*w.height*U-2*w.radial*U//d+merge_cost(w,U)*scale
        gain=num-w.q*L(scale.numerator,scale.denominator)[1]
        print('oversampling',scale,'coarse Gram coefficient',r1.decimal_string(int(gain*U//radial)*U//r1.profile_upper(a)))

TARGETS=[(66012*U//100000,6619*U//10000),(77622*U//100000,77702*U//100000)]


def main():
    constants()
    aux_bounds()
    r1.schur_certificate()
    modulus_ablation()
    profiles=bank()
    for mode,(count,low,mlow) in enumerate(certify_finite(profiles,TARGETS)):
        print(('elementary','analytic')[mode],'finite log-degree cells',count,
              'log and measure coefficients',r1.decimal_string(low),r1.decimal_string(mlow))
    tab=r1.PrimeSums(r1.sieve(90_000_000))
    prime_constants(tab)
    med,transition,bridge=medium(tab)
    infinity=tail()
    check(med>max(max(row) for row in TARGETS),'medium coverage')
    check(bridge>=infinity, "tail bridge for degree descent")
    p4096=U*L(4096)[0]**3//(4096*U)**3
    check(TARGETS[0][0]*p4096>infinity*r1.profile_upper(8192*U), "smaller-degree descent")
    check(transition>U and infinity>U,'tail coefficient above one')
    print('medium / transition / infinite',*(r1.decimal_string(x) for x in (med,transition,infinity)))
    print('descent bridge from log degree 4096',r1.decimal_string(bridge))
    x0,x1=L(2784)
    Bhalf=U*L(x0,U)[0]**3//x1**3
    check(TARGETS[1][0]*Bhalf>88365*U//100000*r1.profile_upper(L(5568)[0]),
          'all degree-5568 descents')
    ablation(profiles)
    print('PASS all degrees. Elementary and unconditional analytic targets:',TARGETS,U)


if __name__=='__main__':
    main()
