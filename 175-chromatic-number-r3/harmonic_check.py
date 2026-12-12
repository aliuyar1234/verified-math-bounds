"""Integer and rational dual checker for measurable unit-distance avoidance in R^3.

All certificate numbers are integers. No numerical library or SDP solver required.
Read DENSITY_PROOF.md for the analytic argument and error estimates.
"""

from collections import defaultdict, Counter
from fractions import Fraction as F
from functools import lru_cache
import json
from math import comb, factorial, isqrt
from pathlib import Path

BOUND = F(14, 100)
RND = 10**20


def require(test, what):
    if not test:
        raise ValueError(what)


def only_integers(obj):
    return type(obj) is int or (
        type(obj) is list and all(only_integers(y) for y in obj)
    )


def positive(A, n):
    """Exact Sylvester test via fraction-free elimination."""
    require(len(A) == n and all(len(row) == n for row in A), "matrix shape")
    require(A == list(map(list, zip(*A))), "symmetry")
    old = 1
    # Bareiss elimination, retaining just the upper triangle after symmetry.
    A=[row[i:] for i,row in enumerate(A)]
    while A:
        pivot,*first=A[0]
        require(pivot > 0, "nonpositive pivot")
        next_rows=[]
        for i,row in enumerate(A[1:]):
            x=first[i]
            nums=[v*pivot-x*z for v,z in zip(row,first[i:])]
            require(all(v%old==0 for v in nums),"inexact elimination")
            next_rows.append([v//old for v in nums])
        A,old=next_rows,pivot


@lru_cache(maxsize=None)
def legendre(x, L):
    """Floor P_0,...,P_L and round up a certified bound on all higher degrees."""
    require(abs(x) <= 1, "impossible triangle")
    p = [F(1), x]
    for k in range(1, L + 101):
        p.append(((2 * k + 1) * x * p[k] - k * p[k - 1]) / (k + 1))
    # E_k = P_k^2 + (P_{k+1} - x P_k)^2 / (1-x^2) is decreasing.
    b = RND
    if abs(x) != 1:
        E = p[-2] ** 2 + (p[-1] - x * p[-2]) ** 2 / (1 - x * x)
        b = min(RND, isqrt(int(E * RND**2)) + 1)
    b = max(b, max(-((-abs(v) * RND) // 1) for v in p[L + 1 :]))
    return [(v * RND) // 1 for v in p[: L + 1]], b



@lru_cache(maxsize=1600)
def long_legendre(x, J):
    """Fixed-point Legendre evaluation with a nonexpanding energy norm."""
    require(-1<=x<=1, "impossible triangle")
    if abs(x)==1:
        return [RND*(int(x)**(l%2)) for l in range(J+1)], RND
    scale=10**36
    a,b=x.as_integer_ratio()
    u,v=scale,scale*a//b
    vals=[u,v]
    for k in range(1,J+101):
        u,v=v,((2*k+1)*a*v-k*b*u)//((k+1)*b)
        vals.append(v)
    # A vector error in (P_k,P_{k+1}) of (0,1) costs b/sqrt(b^2-a^2).
    # All local floor errors are strictly below 1 at scale. 
    error=(J+102)*b
    require(2*error*RND<scale, "Legendre precision")
    factor=scale//RND
    rounded=[(z+factor//2)//factor for z in vals[:J+1]]
    late=max(abs(z) for z in vals[J+1:])
    E=((u*u+v*v)*b-2*u*v*a)*b
    env=isqrt(E//(b*b-a*a))+1
    bound=min(RND,(max(late,env)+error+factor-1)//factor)
    return rounded,bound


def linked_terms(o, R, C):
    """Eliminate exact triple variables only after combining all viewpoints."""
    triple = defaultdict(int)
    const = 0
    arcs = []
    for i, j, d, w in o.get("linked", []):
        require(0 <= j <= i < len(R) and d > 0, "linked index")
        triple[tuple(sorted([R[i], R[j], d]))] += w
        arcs.append((i, j, d, max(w, 0), max(-w, 0)))
    for code, sides, chords, weight in o.get("cuts", []):
        require(code in (1, 2, 3) and weight >= 0 and len(sides) == len(chords) == 3,
                "conditional Boolean cut")
        require(min(chords + sides) > 0, "conditional lengths")
        # Correlation matrix of the three rays. All principal minors are nonnegative.
        keys, cosines = [], []
        pairs = [(0, 1), (0, 2), (1, 2)]
        for (i, j), d in zip(pairs, chords):
            r, t = sides[i], sides[j]
            x = F(r*r + t*t - d*d, 2*r*t)
            require(-1 <= x <= 1, "conditional angle")
            cosines.append(x)
            keys.append(tuple(sorted((r,t,d))))
        x, y, z = cosines
        require(1 + 2*x*y*z >= x*x + y*y + z*z, "conditional configuration")
        if code == 1:
            linear, quad, base = [1,0,0], [-1,-1,1], 0
        elif code==2:
            linear, quad, base = [-1,-1,-1], [1,1,1], 1
        else:
            # Multiply the first Boolean inequality by 1-X(pole)
            # before averaging. Its unconditional pair terms use the chords.
            linear, quad, base = [1,0,0], [-1,-1,1], 0
        for mask in range(8):
            b = [(mask >> j) & 1 for j in range(3)]
            require(base + sum(v*q for v,q in zip(linear,b))
                    + sum(c*b[i]*b[j] for c,(i,j) in zip(quad,pairs)) >= 0, "Boolean sign")
        if code==3:
            const += weight
            for d,sign in zip(chords,quad):
                C[d] -= weight*sign
            weight = -weight
        const += weight * base
        for r,v in zip(sides,linear):
            C[r] -= weight*v
        for key,v in zip(keys,quad):
            triple[key] += weight*v
    for a,b,c,d,e,w in o.get("lower", []):
        require(0<a<=b<=c<=a+b and w>=0 and Counter([d,e])<=Counter([a,b,c]), "lower triple")
        const += w
        C[d] += w
        C[e] += w
        triple[a,b,c] += w
    for a,b,c,d,w in o.get("upper", []):
        require(0<a<=b<=c<=a+b and w>=0 and d in (a,b,c), "upper triple")
        C[d] -= w
        triple[a,b,c] -= w
    require(all(v<=0 for v in triple.values()), "unpaid triple")
    return const, arcs


def roundup(x):
    return -((-x)//1)


@lru_cache(maxsize=None)
def exchange_coefficients(d):
    """Expand P_l P_m via x P_k. Integer table includes multiplicities and phases."""
    from math import lcm

    rows=[]
    for l in range(d):
        prev={}
        curr={l:F(1)}
        for m in range(l+1):
            require(sum(curr.values())==1 and min(curr.values())>=0,'linearization')
            for k,v in curr.items():
                require((l+m-k)%2==0 and abs(l-m)<=k<=l+m,'selection')
                z=v*(2*l+1)*(2*m+1)*(-1)**((l+m-k)//2)
                rows.append((l,m,k,z*(2 if l!=m else 1)))
            nxt=defaultdict(F)
            for k,v in curr.items():
                u=v*F(2*m+1,(m+1)*(2*k+1))
                if k:nxt[k-1]+=u*k
                nxt[k+1]+=u*(k+1)
            for k,v in prev.items():
                nxt[k]-=v*F(m,m+1)
            prev,curr=curr,{k:v for k,v in nxt.items() if v}
    q=lcm(*(v.denominator for _,_,_,v in rows))
    return q,[(l,m,k,int(q*v)) for l,m,k,v in rows]


class ExtraTerms:
    """Optional occupied-pair and compressed-wave contributions, in stored units."""

    def __init__(self,o,R,L):
        self.S=R+[1000]
        self.ops=defaultdict(list)
        self.pairs=[]
        self.origin=F(0)
        n=len(R)
        for l,a,b,W in o.get('wave',[]):
            require(0<=l<=L and abs(a)+abs(b)<100,'wave positivity')
            positive(W,n+2)
            self.ops[a,b].append((l,W))
            if l==0:
                self.origin+=F(100*sum(sum(row[:-1]) for row in W[:-1]),100+a+b)
        for i,c,A in o.get('exchange',[]):
            require(0<=i<n and c>0 and 1<=len(A) and 2*(len(A)-1)<=L,'exchange range')
            require(all(len(row)==n+3 for row in A) and
                    not any(row[-1] for row in A[1:]),'exchange columns')
            self.pairs.append((i,c,A,*exchange_coefficients(len(A))))
            self.origin+=F((sum(A[0][:-2])+A[0][-1])**2,c)
        self.count=len(self.ops)
        require(self.count<=5 and (not self or 'deriv' in o),'additional fields')
        self.scale=(100*RND)**self.count
        self.wave_rows=[
            (a,b,[(l,i,j,(2*l+1)*w*(1 if i==j else 2))
                   for l,W in rows for i,row in enumerate(W)
                   for j,w in enumerate(row[:i+1]) if w])
            for (a,b),rows in self.ops.items()]

    def __bool__(self):
        return bool(self.ops or self.pairs)

    def gram(self,U,C,n):
        for rows in self.ops.values():
            for l,W in rows:
                for i in range(n):
                    for j in range(n):
                        U[l][i][j]+=2*RND*W[i][j]
        for s,c,A,_,_ in self.pairs:
            C[self.S[s]]+=2*A[0][-1]-c
            for l,row in enumerate(A):
                for i,w in enumerate(row[:n]):
                    U[l][s][i]+=2*RND*w
                    U[l][i][s]+=2*RND*w

    def node(self,base,A,cosine):
        # A is indexed by radius/derivative then degree. Use homogeneous
        # products before clearing the strictly positive wave denominators.
        for i,c,T,g,table in self.pairs:
            y=[sum(z[l]*w for z,w in zip(A,row))+row[-1]*RND
               for l,row in enumerate(T)]
            u=sum((2*l+1)*x*x for l,x in enumerate(y))*g*RND
            v=sum(w*y[l]*y[m]*A[i][k] for l,m,k,w in table)
            base+=(-(u+v))//(2*c*g*RND)
        product=1
        sinc=A[-2][0]
        for a,b,table in self.wave_rows:
            denom=100*RND+a*cosine+b*sinc
            cost=sum(w*A[i][l]*A[j][l] for l,i,j,w in table)
            base=denom*base-100*RND*product*cost
            product*=denom
        return base

    def mass(self,K,C,V,slopes,cosine):
        # Upper coefficient l1 norm after replacing each Bessel or cosine
        # by a plane wave of mass one and expanding all the products.
        def size(l):
            return 2+l*(l+1)//2
        w=abs(K)+sum(map(abs,C.values()))+abs(cosine)
        for l,(M,d) in enumerate(zip(V,slopes)):
            w+=(2*l+1)*(sum(sum(map(abs,row)) for row in M)
                        +2*size(l)*sum(map(abs,d[:-1]))+size(l)**2*abs(d[-1]))
        for z,c,A,g,tab in self.pairs:
            h=[sum(map(abs,row[:-2]))+size(l)*abs(row[-2])+abs(row[-1])
               for l,row in enumerate(A)]
            w+=F(sum((2*l+1)*v*v for l,v in enumerate(h)),2*c)
            w+=F(sum(abs(x)*h[l]*h[m] for l,m,k,x in tab),2*g*c)
        for rows in self.ops.values():
            for l,M in rows:
                p=[1]*len(self.S)+[size(l)]
                w+=(2*l+1)*sum(abs(v)*p[i]*p[j] for i,row in enumerate(M)
                                for j,v in enumerate(row))
        # One extra 1000 per wave denominator. Lengths in thousandths.
        width=max(max(C),max(self.S)*(3 if self.pairs else 2))+1000*self.count
        mass=roundup(w*2**self.count)
        terms=self.count+3
        error=RND*3*terms*mass+len(self.pairs)*2**self.count
        return mass,width,error*self.scale

    def tail(self,A,B,K,cosine,even,odd):
        # A/t + 2B/t^2 error. First collect the nondiminishing terms.
        R=self.S
        for i,c,mat,g,coef in self.pairs:
            K-=F(mat[0][-1]**2,2*c)
            cosine-=F(mat[0][-1]*mat[0][-2],c)
            h=[abs(q[-2])+abs(q[-1]) for q in mat]
            e=[sum(F(abs(u)*1000,r) for u,r in zip(q,R))+
               (1+l*(l+1)//2)*abs(q[-2]) for l,q in enumerate(mat)]
            for l,q in enumerate(mat):
                if l%2:odd+=F((2*l+1)*q[-2]**2,2*c)
                else:even+=F((2*l+1)*q[-2]**2,2*c)
            H=sum((2*l+1)*v*v for l,v in enumerate(h))
            E=sum((2*l+1)*v*v for l,v in enumerate(e))
            # The endpoint interchange is an isometry, its symmetrization
            # an orthogonal projection. Charge the non-phase error in norm.
            trace=F(sum(abs(w)*h[l]*h[m] for l,m,k,w in coef)*1000,g*R[i])
            A+=F(283,200*c)*(trace/2+2*(isqrt(int(H*E))+1))
            B+=E/c
        losses=[]
        for (a,b),rows in self.ops.items():
            # In the tail t>=1000, both wave denominators are >=1/factor.
            factor=F(100000,100000-1000*abs(a)-abs(b))
            e=o=0
            for l,M in rows:
                d=1+l*(l+1)//2
                t=(2*l+1)*M[-1][-1]
                if l%2:o+=t
                else:e+=t
                h=sum(F((2*l+1)*abs(z)*1000,r) for z,r in zip(M[-1],R))
                A+=factor*(F(283,100)*(d*t+h)+factor*F(abs(b)*t,100))
                B+=factor*(d*d*t+2*d*h+sum(
                    F((2*l+1)*abs(w)*10**6,R[i]*R[j])
                    for i,row in enumerate(M[:-1]) for j,w in enumerate(row[:-1])))
            losses.append((F(a,100),e,o))
        if not losses:
            y=F(1) if even>=odd else min(1,F(abs(cosine),2*(odd-even)))
            phase=K-odd-(even-odd)*y*y-abs(cosine)*y
        else:
            def at(x):
                return K+cosine*x-even*x*x-odd*(1-x*x)-sum(
                    (e*x*x+o*(1-x*x))/(1+a*x) for a,e,o in losses)
            # Bound the error of linear interpolation at spacing 2/m.
            B2=2*abs(even-odd)
            for a,e,o in losses:
                u=abs(a)
                B2+=2*abs(e-o)/(1-u)+4*u*abs(e-o)/(1-u)**2+2*u*u*max(e,o)/(1-u)**3
            mesh=512
            phase=min(at(F(2*j-mesh,mesh)) for j in range(mesh+1))-B2/(2*mesh*mesh)
        return A,B,phase


def centered_bernstein(order):
    """Basis conversion for the central unit interval with surrounding nodes."""
    nodes=range(1-order//2,1+order//2)
    d=order-1
    # In homogeneous coordinates (1-x,x), a linear factor x-a has entries -a,1-a.
    mat=[]
    for j in nodes:
        poly=[1]
        q=1
        for k in nodes:
            if k!=j:
                q*=j-k
                poly=[-k*a+(1-k)*b for a,b in zip(poly+[0],[0]+poly)]
        mat.append([F(v,q*comb(d,i)) for i,v in enumerate(poly)])
    from math import lcm
    mult=lcm(*(v.denominator for row in mat for v in row))
    return [[int(mult*x) for x in row] for row in zip(*mat)]


def centered_replay(source,order,intervals,err,interp,K,ext):
    # The spectrum is even. Each of the intervals is covered exactly once.
    from itertools import islice
    from collections import deque
    mat=centered_bernstein(order)
    m=order//2
    it=iter(source)
    early=list(islice(it,m))
    window=deque(early[:0:-1]+early,maxlen=order)
    depth=0
    for j in range(intervals):
        v=next(it)
        window.append(v)
        Q=[sum(a*b for a,b in zip(row,window))-err*sum(map(abs,row))-
           interp*sum(row) for row in mat]
        try:
            depth=max(depth,inside(Q))
        except ValueError as ex:
            raise ValueError(f'central interval {j}') from ex
    return depth



def dual(path, bound=BOUND, full=False):
    o = json.loads(Path(path).read_text())
    require(all(map(only_integers, o.values())), "integer data only")
    base = {"den", "radii", "lam", "B", "V", "z", "linear", "G"}
    require(set(o) - {"weights","exchange","wave","background"} in (base | {"angular"},
                      base | {"linked", "upper", "lower", "cuts"},
                      base | {"linked", "upper", "lower", "cuts", "tailV", "end"},
                      base | {"linked", "upper", "lower", "cuts", "tailV", "end", "deriv", "cosine"}), "schema")
    D = o["den"]
    R = o["radii"]
    B = o["B"]
    V = o["V"]
    G = o["G"]
    z = o["z"]
    n = len(R)
    weights = o.get("weights", [1] * n)
    require(len(weights)==n and min(weights)>0 and ("weights" not in o or "tailV" in o), "tail weights")
    L = len(V) - 1
    require(1 <= n <= 24 and 1 <= L <= 256 and D > 0, "size")
    require(
        all(0 < r <= 2000 for r in R) and len(z) == len(G) == n and min(z) >= 0,
        "shells",
    )
    positive(B, n + 1)
    slopes = o.get("deriv", [])
    cosine = o.get("cosine", 0)
    require("deriv" not in o or len(slopes)==L+1, "derivative rows")
    for l,M in enumerate(V):
        require(len(M)==n+1 and all(len(row)==n+1 for row in M), "matrix dimensions")
        if slopes:
            q = slopes[l]
            require(len(q)==n+2, "derivative column")
            positive([row+[q[i]] for i,row in enumerate(M)]+[q], n+2)
        else:
            positive(M, n + 1)
    tail = o.get("tailV", [])
    J = o.get("end", L)
    require((not tail and J==L) or (len(tail)==2 and not any(z) and L<=J<=16384), "parity format")
    for mat in tail:
        positive(mat,n+1)
        require(all(v%2==0 for row in mat for v in row), "even parity scale")
    extended = V + [tail[l%2] for l in range(L+1,J+1)] + tail
    C = defaultdict(int)
    C[1000] = o["lam"]
    K = bound * D - B[n][n] - sum(z)
    require(K.denominator == 1, "bound")
    K = K.numerator
    mg = [2 * RND * (G[i] + z[i]) for i in range(n)]
    # U = V_restricted + diag(G) + angular terms - 1_{l=0} B_restricted.
    # Work in units of 1/(2*D*RND). Reserve a diagonal error budget for
    # every rounded Legendre coefficient (symmetric diagonal dominance).
    U = [
        [
            [
                2
                * RND
                * (M[i][j] + (G[i] if i == j else 0) - (B[i][j] if l == 0 else 0))
                for j in range(n)
            ]
            for i in range(n)
        ]
        for l, M in enumerate(extended)
    ]
    backgrounds=[]
    if "background" in o:
        cutoff,backgrounds=o["background"]
        require(slopes and 0<F(cutoff,10**6)<=bound,"background lower threshold")
        A=[row+[slopes[0][i]] for i,row in enumerate(V[0])]+[slopes[0]]
        sources=[(100,A)]+[(100+a+b,M) for l,a,b,M in o.get('wave',[]) if l==0]
        require(len(backgrounds)==len(sources),"background length")
        for (height,M),row in zip(sources,backgrounds):
            require(height>0 and len(row)==n+3,"background columns")
            positive([v+[row[j]] for j,v in enumerate(M)]+[row],n+3)
            offset=F(100,height)*(2*sum(row[:n+1])+F(10**6*row[-1],cutoff))-row[-1]
            K-=roundup(offset)
            for i,r in enumerate(R):
                C[r]+=2*row[i]
    ext=ExtraTerms(o,R,L)
    ext.gram(U,C,n)
    debit, arcs = linked_terms(o, R, C)
    K -= debit
    old = o.get("angular", [])
    for a, (i, j, d, p, m) in enumerate(old + arcs):
        require(0 <= j <= i < n and p >= 0 and m >= 0 and d > 0, "angular multiplier")
        x = F(R[i] ** 2 + R[j] ** 2 - d * d, 2 * R[i] * R[j])
        P, b = long_legendre(x, J) if tail else legendre(x, L)
        if a < len(old):
            C[d] -= p
        for h, k in [(i, j), (j, i)]:
            if tail:
                for parity in (0,1):
                    Q=U[J+1+parity]
                    if abs(x)==1:
                        Q[h][k]+=(p-m)*RND*(int(x)**parity)
                    else:
                        Q[h][h]-=((p+m)*b*weights[k]+weights[h]-1)//weights[h]
            else:
                mg[h] -= (p + m) * b
            for M, v in zip(U, P):
                M[h][k] += (p - m) * v
                M[h][h] -= abs(p - m)
    require(tail or min(mg) >= 0, "negative coefficient of angular tail")
    for M in U:
        positive(M, n)
    for i, r in enumerate(R):
        C[r] -= 2 * B[i][n] + G[i]
        for M in V:
            M[i][i] -= z[i]
    if tail:
        even,odd=tail
        for i,r in enumerate(R+[1000]):
            for j,s in enumerate(R+[1000]):
                v=(even[i][j]+odd[i][j])//2
                if r==s: K-=v
                else: C[abs(r-s)]-=v
                C[r+s]-=(even[i][j]-odd[i][j])//2
                for l,M in enumerate(V):
                    M[i][j]-=tail[l%2][i][j]
    for kind, d, v in o["linear"]:
        require(kind in (1, 2) and v >= 0 and d > 0, "linear multiplier")
        if kind == 1:
            C[d] -= v
        else:
            K -= v
            C[d] += 2 * v
            C[2 * d] -= v
    require(K > 0 and max(C) <= 4000, "positive limit and bounded arguments")
    require(K + cosine + sum(C.values()) - sum(map(sum, V[0])) - ext.origin >= D, "origin")
    print(
        f"Dual: {n} shells, degrees 0..{L}, {len(arcs) + len(old)} angles, {len(o['linear'])} linear cuts, {len(U) + len(V) + 1 + len(tail) + len(o.get('wave',[])) + len(backgrounds)} positive matrices. Origin OK.",
        flush=True,
    )
    out = D, K, dict(C), V, R + [1000], slopes, cosine
    return out+(ext,) if full else out


# The legacy grid is t=k/8. Lengths in every file are in thousandths.
STEP = 8000
HI = 10**230
LO = 10**40


def initial(d, q, step=STEP, terms=140):
    # Taylor series for cos(d/step) and sin(d/step), |argument| <= 1/2.
    u = c = q
    v = s = q * d // step
    for k in range(2, 2*terms+2, 2):
        u = (-u * d * d) // (step**2 * k * (k - 1))
        v = (-v * d * d) // (step**2 * k * (k + 1))
        c += u
        s += v
    return c, s


def step_rotation(d,q,step,terms):
    if 2*d<=step:
        return initial(d,q,step,terms)
    # A single doubling is enough for the extended scalar grid.
    require(d<=step, "angle for doubling")
    a,b=initial(d,q,2*step,terms)
    return (a*a-b*b)//q, (2*a*b)//q


def bessel(x, c, s, L, step=STEP, q=HI):
    # x represents the argument x/step. Return RND times j_0,...,j_L.
    if x == 0:
        return [RND] + [0] * L
    if x < step:
        start = LO
        out = []
        for l in range(L + 1):
            v = val = start
            for k in range(1, 21):
                v = (-v * x * x) // (step**2 * 2 * k * (2 * l + 2 * k + 1))
                val += v
            out.append(val // (LO // RND))
            start = start * x // (step * (2 * l + 3))
        return out
    if q > HI:
        # Keep a smaller precision for stable recurrences. The factor
        # (2*l+1)/arg + 2 is below the chosen power of ten.
        growth = (2*L+1)*step//x+3
        used = min(q, 10**(38 + L*len(str(growth))))
        c, s, q = c//(q//used), s//(q//used), used
    a = s * step // x
    b = (a - c) * step // x
    out = [a // (q // RND), b // (q // RND)]
    for l in range(1, L):
        a, b = b, (2 * l + 1) * step * b // x - a
        out.append(b // (q // RND))
    return out


def differences(vals, c, s):
    # z_l=t j_{l-1}, z_0=cos t, z_1=sin t. Return t j_l'(t).
    out=[]
    for l,j in enumerate(vals):
        out.append(c-(l+1)*j)
        c,s=s,(2*l+1)*j-c
    return out


def samples(C, V, S, N, step=STEP, q=HI, terms=140, slopes=(), cosine=0, ext=None, constant=0):
    # Compute values by fixed-point rotations and spherical Bessel recurrences.
    # Error in each returned j_l or sinc is < 2/RND, including all rounding.
    L = len(V) - 1
    freqs = [(r, w, *step_rotation(r, LO, step, terms)) for r, w in C.items() if w]
    radii = [(r, *initial(r, q, step, terms)) for r in S]
    Frot = [(LO, 0)] * len(freqs)
    Rrot = [(q, 0)] * len(radii)
    mats = [
        [
            (i, j, v * (2 * l + 1) * (1 if i == j else 2))
            for i, row in enumerate(M)
            for j, v in enumerate(row[: i + 1])
            if v
        ]
        for l, M in enumerate(V)
    ]
    if slopes:
        mats=[M + [(len(S), i, w * (2*l+1) * (1 if i==len(S) else 2))
                   for i,w in enumerate(slopes[l]) if w]
              for l,M in enumerate(mats)]
    for k in range(N + 1):
        v = 0
        for a, (r, w, c, s) in enumerate(freqs):
            u, h = Frot[a]
            v += w * ((h * step) // (r * k * (LO // RND)) if k else RND)
            Frot[a] = ((u * c - h * s) // LO, (u * s + h * c) // LO)
        A = []
        for a, (r, c, s) in enumerate(radii):
            u, h = Rrot[a]
            A.append(bessel(r * k, u, h, L, step, q))
            Rrot[a] = ((u * c - h * s) // q, (u * s + h * c) // q)
        if slopes:
            # S[-1] is the unit radius and u,h precede the rotation step.
            uc, us = u // (q//RND), h // (q//RND)
            A.append(differences(A[-1],uc,us))
            v+=cosine*uc
        value = v * RND
        for row, M in zip(zip(*A), mats):
            value -= sum(w * row[i] * row[j] for i, j, w in M)
        yield ext.node(value+constant*RND**2,A,uc) if ext else value


def bernstein_inverse(order=8):
    # Convert polynomial samples at j/(order-1) into Bernstein coefficients on [0,1].
    deg = order-1
    M = [
        [F(comb(deg, k) * j**k * (deg - j) ** (deg - k), deg**deg) for k in range(order)]
        + [F(j == k) for k in range(order)]
        for j in range(order)
    ]
    for j in range(order):
        v = M[j][j]
        M[j] = [x / v for x in M[j]]
        for k in range(order):
            if k != j:
                M[k] = [x - M[k][j] * y for x, y in zip(M[k], M[j])]
    from math import lcm

    d = lcm(*(x.denominator for row in M for x in row[order:]))
    return [[int(d * x) for x in row[order:]] for row in M]


def inside(P, depth=0):
    # Integer de Casteljau subdivision, keeping a common positive scale.
    order = len(P)
    if min(P) > 0:
        return depth
    require(P[0] > 0 and P[-1] > 0 and depth < 16, "failed polynomial test")
    left = []
    right = []
    for j in range(order):
        left.append(P[0] << (order - 1 - j))
        right.append(P[-1] << (order - 1 - j))
        P = [x + y for x, y in zip(P, P[1:])]
    return max(inside(left, depth + 1), inside(right[::-1], depth + 1))


def condensed_tail(C,V,S,slopes):
    """Bounds A/t+B/t^2 using a signed row bound and the energy of x*j_l(x)."""
    A=sum(F(abs(v)*1000,r) for r,v in C.items())
    B=0
    for l,(M,d) in enumerate(zip(V,slopes)):
        w=2*l+1
        b=1+l*(l+1)//2
        cross=sum(F(abs(z)*1000,r) for z,r in zip(d,S))
        A+=F(221,100)*w*(b*d[-1]+cross)
        for i,(r,row) in enumerate(zip(S,M)):
            cost=sum(F((z if i==j else abs(z))*10**6,r*s) for j,(s,z) in enumerate(zip(S,row)))
            B+=F(121,100)*w*max(0,cost)
    return A,B


def verify_harmonic(path, bound=BOUND):
    D, K, C, V, S, slopes, cosine, ext = dual(path, bound, True)
    L = len(V) - 1
    A = sum(F(abs(v) * 1000, r) for r, v in C.items())
    B = sum(
        F((2 * l + 1) * abs(v) * 10**6, S[i] * S[j])
        for l, M in enumerate(V)
        for i, row in enumerate(M)
        for j, v in enumerate(row)
    )
    # For rt >= sqrt(2*l*(l+1)), |j_l(rt)| <= sqrt(2)/(rt).
    # For derivative rows the nondecaying part is a quadratic in cos(t).
    masses = [0,0]
    for l,row in enumerate(slopes):
        b = 1 + l*(l+1)//2
        w = (2*l+1)*row[-1]
        masses[l%2] += w
        cross = sum(F((2*l+1)*abs(z)*1000,r) for z,r in zip(row,S))
        A += F(283,100)*(b*w+cross)  # 2 sqrt(2) < 2.83
        B += b*b*w + 2*b*cross
    even,odd=masses
    x = F(1) if even>=odd else min(1,F(abs(cosine),2*(odd-even)))
    limit = K - even*x*x - odd*(1-x*x) - abs(cosine)*x
    if ext:
        A,B,limit=ext.tail(A,B,K,cosine,even,odd)
    require(limit>0, "tail phase")
    dense=bool(slopes) and (len(S)>20 or bool(ext.pairs)) and not ext.ops
    if dense:
        A,B=condensed_tail(C,V,S,slopes)
        if ext:
            u,v,limit=ext.tail(0,0,K,cosine,even,odd)
            A+=u
            B+=2*v
    def large(t):
        if dense:
            return (t>=1000 and 21*(t*min(S))**2 >= 121*L*(L+1)*10**6
                    and limit*t*t > A*t+B)
        return ((t * min(S)) ** 2 >= 2 * L * (L + 1) * 10**6
                and limit * t * t > A * t + 2 * B and (not ext or t>=1000))
    lo,T=0,1
    while not large(T):T*=2
    while T-lo>1:
        mid=(T+lo)//2
        if large(mid):T=mid
        else:lo=mid
    legacy = not slopes and L<=80 and T<=12499 and len(S)<=8
    order = 8 if legacy else 20
    h = 8 if legacy else max(4,(max(max(C),2*max(S))+499)//500)
    deg = order-1
    N = deg * ((h * T + deg-1) // deg)
    if ext:
        order=40 if dense else 32
        mass,width,err=ext.mass(K,C,V,slopes,cosine)
        # Interpolation over the middle unit interval of the grid nodes.
        # The distances in each symmetric pair have constant sum.
        h=max(4,(max(max(C),max(S))+499)//500)
        if dense:
            h=max(2,(max(C)+999)//1000,(max(S)+499)//500)
        factor=1
        for j in range(1,order,2):factor*=j*j
        while mass*width**order*factor*10**8>D*factorial(order)*(2000*h)**order:
            h+=1
        interp=mass*width**order*factor*RND**2*ext.scale//(factorial(order)*(2000*h)**order)+1
        N=h*T+order//2-1

    if dense and not ext:
        order=36
        h=max(2,(max(C)+999)//1000,(max(S)+499)//500)
    if not ext:
        # Derivative via the plane wave identity and Cauchy-Schwarz.
        H = sum(abs(v) * r**order for r, v in C.items())
        H += sum(
            max(abs(M[i][j]) for M in V) * (r + s) ** order
            for i, r in enumerate(S)
            for j, s in enumerate(S)
        )
        H += abs(cosine)*1000**order
        debit=abs(cosine)
        for l,row in enumerate(slopes):
            scale=2+l*(l+1)//2
            for i,w in enumerate(row):
                z=(2*l+1)*abs(w)*scale
                z*=scale if i==len(S) else 2
                H+=z*(1000+(S[i] if i<len(S) else 1000))**order
                debit+=z
        interp = H * RND**2 // (1000**order * h**order * order) + 1
        err = RND * (
            2 * sum(map(abs, C.values())) + 5*debit
            + 5
            * sum(
                (2 * l + 1) * sum(abs(v) for row in M for v in row) for l, M in enumerate(V)
            )
        )
        if dense:
            factor=1
            for j in range(1,order,2):
                factor*=j*j
            while H*factor*10**8>D*factorial(order)*(2000*h)**order:
                h+=1
            interp=H*RND**2*factor//(factorial(order)*(2000*h)**order)+1
            N=h*T+order//2-1
    end=h*T if ext or dense else N
    print(
        f"Spectral domain: t <= {end}/{h} by interpolation and t >= {T} by analytic tail.",
        flush=True,
    )
    require(N <= 800000 and (2 if dense else 4)<=h<=(16 if ext else 8), "tail cutoff")
    high = HI if L <= 80 else 10**(42+L*len(str(2*L+4)))
    terms = 140
    while 2**(2*terms)*factorial(2*terms)<=high:
        terms += 1
    require(terms <= 300 and (2*L+2)**L * 10**12 * RND < high, "precision")
    require(max(S)*2<=h*1000 and max(C)*(1 if dense else 2)<=h*1000, "angle")

    require(factorial(43) > LO, "small argument series")
    if dense and not ext:
        blocks=h*T
        vals=samples(C,V,S,N,h*1000,high,terms,slopes,cosine)
        depth=centered_replay((s+K*RND**2 for s in vals),order,blocks,err,interp,K,ext)
    elif ext:
        blocks=h*T
        depth=centered_replay(samples(C,V,S,N,h*1000,high,terms,slopes,cosine,ext,K),
                              order,blocks,err,interp,K,ext)
    else:
        blocks=N//deg
        inv = bernstein_inverse(order)
        depth = 0
        block = []
        for k, s in enumerate(samples(C, V, S, N, h*1000, high, terms, slopes, cosine)):
            block.append(s + K * RND**2 - interp)
            if len(block) == order:
                P = [sum(v * x - abs(v) * err for v, x in zip(row, block)) for row in inv]
                try:
                    depth = max(depth, inside(P))
                except ValueError as ex:
                    raise ValueError(f"block ending at {k}/{h}") from ex
                block = block[-1:]
        require(len(block) == 1 and k == N, "full coverage")
    print(
        f"Fourier check: {N + 1} samples, {blocks} polynomial intervals, subdivision depth {depth}, tail t >= {T}."
    )
    require(bound < F(1, 7), "target")
    cutoff = 8 if bound < F(1, 8) else 7
    print(f"Certified m1(R^3) <= {bound} < 1/{cutoff}.")


if __name__ == "__main__":
    import sys
    if len(sys.argv)==3:
        verify_harmonic(Path(sys.argv[1]), F(sys.argv[2]))
    elif len(sys.argv)==1:
        verify_harmonic(Path(__file__).with_name("harmonics.json"))
    else:
        raise SystemExit("usage: harmonic_check.py [file fraction]")
