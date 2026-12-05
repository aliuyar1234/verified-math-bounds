"""Exact certificate for the cross-corner cut. Run python3 -IBS r2_cert.py."""
import sys
import argparse
from collections import Counter
from functools import lru_cache, cmp_to_key
from time import monotonic

# The exact Gibbs coordinate formulas and normalized-derivative recurrence
# below are included from the audited R1 certificate. This file runs alone.
from fractions import Fraction as F
from math import isqrt

Q = 10**38

class I:
    """Closed rational intervals with endpoints on a fixed grid of mesh 1/Q."""
    __slots__ = ('a', 'b')
    def __init__(self, a, b):
        self.a, self.b = a, b
        if a > b:
            raise ValueError('reversed interval')
    @staticmethod
    def of(x):
        if isinstance(x, I):
            return x
        x = F(x) * Q
        return I(x.numerator//x.denominator, -(-x.numerator//x.denominator))
    def __add__(self, v):
        if not isinstance(v, (int,F,I)):
            return NotImplemented
        v = I.of(v)
        return I(self.a + v.a, self.b + v.b)
    __radd__ = __add__
    def __neg__(self):
        return I(-self.b, -self.a)
    def __sub__(self, v):
        return self + (-v)
    def __rsub__(self, v):
        return v + (-self)
    def __mul__(self, v):
        if not isinstance(v, (int,F,I)):
            return NotImplemented
        v = I.of(v)
        w = (self.a*v.a, self.a*v.b, self.b*v.a, self.b*v.b)
        return I(min(w)//Q, -(-max(w)//Q))
    __rmul__ = __mul__
    def inv(self):
        if self.a*self.b <= 0:
            raise ValueError('interval division through zero')
        return I(Q*Q//self.b, -(-Q*Q//self.a))
    def __truediv__(self, v):
        if not isinstance(v, (int,F,I)):
            return NotImplemented
        return self * I.of(v).inv()
    def __rtruediv__(self, v):
        return self.inv() * v
    def sqrt(self):
        if self.a < 0:
            raise ValueError('negative radicand')
        return I(isqrt(Q*self.a), isqrt(Q*self.b)+1)
    def norm(self):
        return max(abs(self.a), abs(self.b))
    def __repr__(self):
        return f'[{F(self.a,Q)}, {F(self.b,Q)}]'

def root(x):
    return x.sqrt()

def add(a,b):
    return a[0]+b[0], a[1]+b[1]
def sub(a,b):
    return a[0]-b[0], a[1]-b[1]
def scale(v,a):
    return v*a[0], v*a[1]
def dot(a,b):
    return a[0]*b[0]+a[1]*b[1]
def det(a,b):
    return a[0]*b[1]-a[1]*b[0]
def perp(a):
    return -a[1],a[0]
def rot(a,c,s):
    return a[0]*c-a[1]*s, a[0]*s+a[1]*c
def unit_intersection(a,b):
    d=sub(b,a)
    return add(scale(F(1,2),add(a,b)),scale(root(1/dot(d,d)-F(1,4)),perp(d)))

def line(a,b):
    d=sub(b,a)
    e=scale(1/root(dot(d,d)),d)
    return a,e
def circle_hit(frame,c):
    a,e=frame
    off=sub(c,a)
    h=det(e,off)
    return add(a,scale(dot(e,off)+root(1-h*h),e))
def foot(frame,c):
    a,e=frame
    return add(a,scale(dot(e,sub(c,a)),e))
def line_hit(a,b,c,d):
    v,w=sub(b,a),sub(d,c)
    return add(a,scale(det(sub(c,a),w)/det(v,w),v))

# A rational tangent of half the slant determines the entire construction.
class Geometry:
    def __init__(self, k):
        half = I.of(F(1,2))
        s3=root(half*6)
        c,s=half,s3*half
        def orbit(p):
            ans=[p]
            for j in range(5):
                ans.append(rot(ans[-1],c,s))
            return ans
        v=orbit((-half, half/s3))
        t=2-s3
        def dod(k):
            fst=orbit((-half,half*(t-k)/(1+t*k)))
            snd=orbit((-half,-half*(t+k)/(1-t*k)))
            return [x for pair in zip(fst,snd) for x in pair]
        z,reg,m=dod(k),dod(0),dod(-k)
        r=line_hit(z[0],z[11],m[0],m[11])
        S=circle_hit(line(z[7],z[6]),r)
        U=circle_hit(line(reg[2],reg[1]),z[6])
        T=unit_intersection(S,z[8])
        G=circle_hit(line(v[2],v[3]),z[0])
        X=unit_intersection(z[2],m[5])
        M=scale(half,add(v[1],v[2]))
        O=unit_intersection(M,reg[5])
        a=m[5]
        branch=dot(sub(a,X),sub(O,X))
        if branch.a>0:
            d=sub(a,O)
            d2=dot(d,d)
            A=add(O,add(scale((d2-1)/d2,d),scale(root(d2-1)/d2,perp(d))))
        else:
            assert branch.b<0
            A=X
        self.v,self.z,self.reg,self.m,self.r,self.S=v,z,reg,m,r,S
        self.G,self.Q,self.M=G,a,M
        self.branch=branch
        self.pts=[v[0],m[1],U,T,foot(line(z[1],z[2]),z[8]),z[2],
                  v[2],G,foot(line(z[5],z[6]),z[0]),z[6],v[4],m[9],X,A,O]
        self.P=foot(line(v[5],v[0]),G)
        self.frames=[line(z[2],z[3]),line(z[5],z[4]),line(z[1],z[0])]
        self.axis=line(M,scale(half,add(v[4],v[5])))
    def image(self,g):
        b=circle_hit(self.frames[0],g)
        c=circle_hit(self.frames[1],g)
        d=circle_hit(self.frames[2],c)
        e=unit_intersection(d,b)
        return sub(scale(2,foot(self.axis,e)),e)
    def curve(self,t):
        A,O=self.pts[13:15]
        return self.image(add(O,scale(t,sub(A,O))))

# Coefficients are normalized derivatives f^(j)/j!. Evaluating this recurrence
# on an interval encloses the derivatives at every possible expansion point.
ORDER=5
class Jet:
    __slots__=('c',)
    def __init__(self,c):
        self.c=c
    def __add__(self,v):
        if isinstance(v,Jet):
            return Jet([a+b for a,b in zip(self.c,v.c)])
        return Jet([self.c[0]+v,*self.c[1:]])
    __radd__=__add__
    def __neg__(self):
        return Jet([-v for v in self.c])
    def __sub__(self,v):
        return self+(-v)
    def __rsub__(self,v):
        return (-self)+v
    def __mul__(self,v):
        if isinstance(v,Jet):
            return Jet([sum(self.c[j]*v.c[i-j] for j in range(i+1)) for i in range(ORDER+1)])
        return Jet([a*v for a in self.c])
    __rmul__=__mul__
    def inv(self):
        r=[self.c[0].inv()]
        for i in range(1,ORDER+1):
            r.append(-r[0]*sum(self.c[j]*r[i-j] for j in range(1,i+1)))
        return Jet(r)
    def __rtruediv__(self,v):
        return self.inv()*v
    def __truediv__(self,v):
        return self*(v.inv() if isinstance(v,(I,Jet)) else F(1,v))
    def sqrt(self):
        r=[self.c[0].sqrt()]
        divisor=(2*r[0]).inv()
        for i in range(1,ORDER+1):
            r.append((self.c[i]-sum(r[j]*r[i-j] for j in range(1,i)))*divisor)
        return Jet(r)

def area_coeffs(g,t):
    x,y=g.curve(Jet([t,I.of(1),0,0,0,0]))
    def coeff(i):
        return sum((i-j+1)*(x.c[j]*y.c[i+1-j]-y.c[j]*x.c[i+1-j]) for j in range(i+1))/2
    return coeff,x,y

def curve_area(g, cells, start=F(0), stop=F(1)):
    total=I.of(0)
    for i in range(cells):
        a,b=(I.of(start+(stop-start)*F(j,cells)) for j in (i,i+1))
        local,x,y=area_coeffs(g,I(a.a,b.b))
        # Orientation and strict convexity at every parameter on this piece.
        mid,x0,y0=area_coeffs(g,(a+b)/2)
        h=(stop-start)/(2*cells)
        radius=I.of(h).b
        delta=I(-radius,radius)
        dx,dy=(p.c[1]+2*delta*q.c[2] for p,q in ((x0,x),(y0,y)))
        ddx,ddy=(p.c[2]+3*delta*q.c[3] for p,q in ((x0,x),(y0,y)))
        assert dx.b<0 and dy.b<0 and (dx*ddy-dy*ddx).a>0
        total += 2*h*(mid(0)+mid(2)*h**2/3+local(4)*h**4/5)
    return total

def atan_small(x):
    z=x*x
    v=I.of(0)
    assert x.norm()<=Q//4
    for j in reversed(range(34)):
        v=I.of(F((-1)**j,2*j+1))+z*v
    # Alternating remainder is <= (1/4)^69 /69, below one grid unit.
    return x*v+I(-1,1)

def slant_parameter(degrees):
    pi=16*atan_small(I.of(F(1,5)))-4*atan_small(I.of(F(1,239)))
    x=degrees*pi/360
    assert x.norm()<Q//32
    z=x*x
    cs=I.of(1)
    sn=I.of(1)
    for j in reversed(range(1,13)):
        cs=1-z*cs/(2*j*(2*j-1))
        sn=1-z*sn/(2*j*(2*j+1))
    # With |x|<1/32 both first omitted Taylor terms are < 10^-38.
    return (x*sn+I(-1,1))/(cs+I(-1,1))

def arc_segment(a,b):
    v=sub(b,a)
    half=root(dot(v,v))/2
    c=root(1-half*half)
    return atan_small(half/c)-half*c

def baseline_checks(g):
    from itertools import product
    p,z,m,v=g.pts,g.z,g.m,g.v
    U,T=p[2],p[3]
    normal=scale(-1,perp(sub(T,U)))
    # E2 is the only vertex of the slanted Pal octagon beyond this chord.
    for a in (v[0],z[2],v[2],z[5],z[6],v[4],v[5]):
        assert dot(sub(a,U),normal).b<0
    assert dot(sub(z[1],U),normal).a>0
    tri=(z[1],line_hit(U,T,v[0],v[1]),line_hit(U,T,z[1],z[2]))
    be=scale(-1,perp(sub(g.reg[2],g.reg[1])))
    def cone(n,u,w):
        k=det(u,w)
        return min((det(n,w)/k).a,(det(u,n)/k).a)>0
    assert cone(normal,sub(U,z[6]),be)
    assert cone(normal,sub(T,g.S),sub(T,z[8]))
    for q in tri:
        assert det(sub(m[2],m[1]),sub(q,m[1])).b<0
        assert q[1].b<min(z[6][1].a,g.S[1].a)
        assert dot(sub(q,z[8]),sub(z[7],z[8])).b<0
    assert min(g.r[1].a,z[0][1].a)>g.S[1].b
    assert dot(sub(g.S,g.r),sub(z[0],g.r)).b<0
    assert det(sub(m[0],m[11]),sub(z[11],m[11])).b<0
    # For A_H, x >= P.x and y >= P.y. On its left the closest D'
    # point is m[3]. On its right the entire D' triangle is over a unit away.
    split=I.of(F(-115,1000))
    left=(split,g.P[1])
    for edge in (sub(m[4],m[3]),sub(v[2],m[3])):
        assert edge[0].a>0 and edge[1].b<0 and dot(sub(left,m[3]),edge).b<0
    side=sub(m[4],m[3])
    up=scale(1/root(dot(side,side)),perp(side))
    assert min(up[0].a,up[1].a)>0 and dot(left,up).a>Q//2
    toward_c=backwards(g.frames[1])[1]
    assert min(q.a for q in toward_c)>0 and dot(sub(g.P,m[5]),toward_c).a>0
    # Slopes for the threshold separating the two A placements.
    for j in range(64):
        t=hull(I.of(F(j,64)),I.of(F(j+1,64)))
        x=add(p[14],scale(Jet([t,I.of(1),0,0,0,0]),sub(p[13],p[14])))
        n=circle_hit(g.frames[0],x)[0]
        l=circle_hit(g.frames[1],x)[0]
        assert n.c[1].b<0 and l.c[2].a>0
    # With strict entry into a corner, the opposite support is strictly
    # negative. Equality is included as a separate sign in this exhaustive table.
    for vals in product((-1,0,1),repeat=6):
        a,b=vals[:3],vals[3:]
        pos=a+tuple(-i for i in a)
        neg=b+tuple(-i for i in b)
        if pos[2]>0 or pos[4]>0:
            continue
        def reflection(axis):
            return tuple(neg[(axis-i)%6] for i in range(6)),tuple(pos[(axis-i)%6] for i in range(6))
        if neg[3]<0 and neg[5]<0:  # necessary A-entry signs
            pp,nn=reflection(1)
            assert max(pp[2],pp[4],nn[5])<=0
        if neg[5]<=0 or neg[1]>=0:  # necessary E-entry signs
            continue
        if neg[0]<=0:
            pp,nn=reflection(4)
            assert max(pp[2],pp[4])<=0 and nn[5]>=0
        elif pos[3]<=0:
            pp,nn=reflection(5)
            assert max(pp[2],pp[4])<=0 and nn[5]>=0
        else:
            assert pos[0]<0 and neg[3]<0
            pp,nn=tuple(pos[(i+2)%6] for i in range(6)),tuple(neg[(i+2)%6] for i in range(6))
            assert max(pp[2],pp[4])<=0 and nn[3]>0 and nn[5]<0

def certify_area(g,cells=512):
    p=g.pts
    end=g.curve(I.of(1))
    arc_pairs=[(p[1],p[2]),(p[3],p[4]),(p[7],p[8]),(p[11],p[12]),
               (p[12],p[13]),(end,g.P)]
    # Contact centres and circle incidence checks are individual sign/identity
    # checks, additional to the branch identities proved in the accompanying text.
    for (a,b),c in zip(arc_pairs,[g.z[6],g.z[8],g.z[0],g.z[2],g.Q,g.G]):
        for point in (a,b):
            d=sub(point,c)
            err=dot(d,d)-1
            assert err.a<=0<=err.b and err.norm()<10**12
        assert det(sub(a,c),sub(b,c)).a>0
    assert dot(sub(g.r,g.z[6]),sub(g.r,g.z[6])).a>Q
    start=g.curve(I.of(0))
    assert all(v.a<=0<=v.b for v in sub(p[-1],start))
    poly=sum(det(a,b) for a,b in zip(p,p[1:]))+det(end,g.P)+det(g.P,p[0])
    return poly/2+sum(arc_segment(a,b) for a,b in arc_pairs)+curve_area(g,cells)

def floor_decimal(a,digits):
    a=a*10**digits//Q
    return f'{a//10**digits}.{a%10**digits:0{digits}d}'

def check_upper(area,target):
    if F(area.b,Q)>=target:
        raise ValueError('claimed upper bound is too small')

def hull(a,b):
    return I(min(a.a,b.a),max(a.b,b.b))

def backwards(frame):
    a,e=frame
    return a,scale(-1,e)

def turn_parameter(k):
    return (1-k*k)/(1+k*k),2*k/(1+k*k)

S = 10**10
SLANT = F('1.57')
LEFT, RIGHT = F('.42'), F('.42')
DIP = F('.000295')
KNOT = F('-.08')
TARGET = F('.844090146848736')
STATS = Counter()
MAX_DEPTH=35
BASE_PLANES=()

def ceildiv(a,b):
    return -(-a//b)

def lower(a):
    return a.a*S//Q

def upper(a):
    return ceildiv(a.b*S,Q)

def rounded(a):
    b = lower(a)
    assert upper(a)-b <= 2
    return b

def rho(g,p):
    return sub(scale(2,foot(g.axis,p)),p)

def cut(g):
    O=g.pts[14]
    return (add(O,scale(RIGHT,sub(g.pts[13],O))),g.curve(I.of(LEFT)))

def cut_path(g):
    a,b=cut(g)
    return [a,scale(1-DIP,add(g.pts[14],scale(KNOT,sub(g.pts[13],g.pts[14])))),b]

def arc_mid(a,b,c):
    v=sub(add(a,b),scale(2,c))
    return add(c,scale(1/root(dot(v,v)),v))

def polygon(g):
    p=g.pts
    R,L=cut(g)
    tail=[g.curve(I.of(LEFT+(1-LEFT)*F(j,4))) for j in range(1,5)]
    # Coarse inscribed third-placement polygon; finer chords in the
    # second-failure chain reduce the sizes of individual contact boxes.
    head=p[:13]+[p[13]]+cut_path(g)+tail+[g.P]
    sides=[]
    hex_edges={0,5,6,9,10,len(head)-1}
    vertices=[]
    for i,a in enumerate(head):
        if i in hex_edges:
            vertices.append(a)
        else:
            b=head[(i+1)%len(head)]
            center=({1:g.z[6],3:g.z[8],7:g.z[0],11:g.z[2],12:g.Q,len(head)-2:g.G}.get(i))
            poly=[a,b]
            for _ in range(2 if i==11 and center is not None else int(center is not None)):
                poly=[v for u,w in zip(poly,poly[1:]) for v in (u,arc_mid(u,w,center))]+[poly[-1]]
            vertices.extend(poly[:-1])
            for u,w in zip(poly,poly[1:]):
                n=scale(-1,perp(line(u,w)[1]))
                sides.append((n,dot(n,u)))
    last=[tail[-1],g.P]
    for _ in range(4):
        last=[v for a,b in zip(last,last[1:]) for v in (a,arc_mid(a,b,g.G))]+[last[-1]]
    chain=[p[11],arc_mid(p[11],p[12],g.z[2]),p[12],p[13]]+cut_path(g)+tail+last[1:]
    for i,a in enumerate(vertices):
        b=vertices[(i+1)%len(vertices)]
        direction=sub(b,a)
        assert det(direction,scale(-1,a)).a>0
        for j,c in enumerate(vertices):
            if j not in (i,(i+1)%len(vertices)):
                assert det(direction,sub(c,a)).a>0, ("reserve convexity",i,j)
    for a,b in zip(chain,chain[1:]):
        assert det(sub(b,a),scale(-1,a)).a>0
    return sides,chain

def known_planes(g):
    # Every witness is in the image of the original Gibbs cover. Tangents
    # to its arcs, chords that are actual straight edges, and image tangents
    # are global supporting lines by convexity.
    verts=g.pts+[g.curve(I.of(1)),g.P]
    arcs={1:g.z[6],3:g.z[8],7:g.z[0],11:g.z[2],12:g.Q,15:g.G}
    data=[]
    for i,a in enumerate(verts):
        b=verts[(i+1)%len(verts)]
        if i in arcs:
            pts=[a,b]
            for _ in range(2):
                pts=[w for p,q in zip(pts,pts[1:]) for w in (p,arc_mid(p,q,arcs[i]))]+[pts[-1]]
            data.extend((i,p,sub(p,arcs[i])) for p in pts)
        elif i==14:
            for j in range(17):
                _,x,y=area_coeffs(g,I.of(F(j,16)))
                dr=(x.c[1],y.c[1])
                n=scale(-1/root(dot(dr,dr)),perp(dr))
                data.append((i,(x.c[0],y.c[0]),n))
        else:
            data.append((i,a,scale(-1,perp(line(a,b)[1]))))
    out=[]
    zero=(I.of(0),I.of(0))
    for i,p,n in data:
        choices=[(rho(g,p),sub(rho(g,n),rho(g,zero)))]
        # The second placement is in the octagon and satisfies the
        # unconditional exclusions and the E exclusion.
        if i in (0,1,2,3,4,5,6,7,8,9,10,11,15,16):
            choices.append((p,n))
        for point,normal in choices:
            v=tuple(rounded(z) for z in normal)
            h=(upper(dot(point,normal))+4)*S
            out.append((v,h))
    return list(dict.fromkeys(out))

def center(p):
    return ((p[0]+p[1])//2,(p[2]+p[3])//2)

def norm_up(u):
    return isqrt(u[0]*u[0]+u[1]*u[1])+1

class GenSupport:
    """Rational cone bounds and unit-disk bounds, on boxes of actual witnesses."""
    def __init__(self,points,segments):
        self.count=len(points)
        def proj(i,x,y):
            a,b,c,d=segments[i]
            return max(a*x+b*y,c*x+d*y)+3*(abs(x)+abs(y))
        self.proj=proj
        self.hi=lru_cache(None)(self._hi)
        self.cones=[]
        mids=list(map(center,points))
        # Tangents to the two unit disks about each neighbouring pair.
        # The vector choice affects sharpness only; every line is verified
        # directly from its unnormalised normal and the corresponding box.
        planes={}
        def add_plane(i,u):
            if u==(0,0): return
            h=norm_up(u)*S+proj(i,*u)
            planes[u]=min(h,planes.get(u,h))
        for i in range(len(points)):
            for k in range(i):
                A,B=mids[i],mids[k]
                dx,dy=B[0]-A[0],B[1]-A[1]
                sq=dx*dx+dy*dy
                if not 0<sq<4*S*S: continue
                t=isqrt((4*S*S-sq)*S*S//sq)
                for sg in (-1,1):
                    ux=(dx-sg*dy*t//S)//2
                    uy=(dy+sg*dx*t//S)//2
                    add_plane(i,(ux,uy))
                    add_plane(k,(ux-dx,uy-dy))
        # Rational polar hull of the halfplanes. All offsets are positive.
        # Sort and take the hull in homogeneous coordinates.
        for v,h in BASE_PLANES:
            planes[v]=min(planes.get(v,h),h)
        dual=[(u[0],u[1],h) for u,h in planes.items()]
        assert all(h>0 for _,_,h in dual)
        def cmp(a,b):
            k=a[0]*b[2]-b[0]*a[2]
            if not k: k=a[1]*b[2]-b[1]*a[2]
            return (k>0)-(k<0)
        dual.sort(key=cmp_to_key(cmp))
        def half(seq):
            out=[]
            for w in seq:
                while len(out)>=2:
                    a,b=out[-2:]
                    if ((b[0]*a[2]-a[0]*b[2])*(w[1]*a[2]-a[1]*w[2])
                        -(b[1]*a[2]-a[1]*b[2])*(w[0]*a[2]-a[0]*w[2]))>0: break
                    out.pop()
                out.append(w)
            return out[:-1]
        hull=half(dual)+half(reversed(dual))
        for (ax,ay,ha),(bx,by,hb) in zip(hull,hull[1:]+hull[:1]):
            d=ax*by-ay*bx
            if d<=0: continue
            vx=(ha*by-hb*ay)//d
            vy=(hb*ax-ha*bx)//d
            self.cones.append((ax,ay,bx,by,vx,vy))
    def _hi(self,v):
        x,y=v
        # v is within 2/S in each coordinate of the unit query direction.
        # All true witness vectors and all body points lie in the unit ball.
        best=S+6+ceildiv(min(self.proj(i,x,y) for i in range(self.count)),S)
        for ax,ay,bx,by,vx,vy in self.cones:
            if ax*y-ay*x>=0 and x*by-y*bx>=0:
                return min(best,ceildiv(vx*x+vy*y,S)+6)
        return best
    def support(self,v):
        return S-self.hi((-v[0],-v[1])),self.hi(v)

class Angles:
    """Samples of rotations, followed by any symmetry of the regular hexagon."""
    def __init__(self,sides):
        self.sides=sides
        h=I.of(F(1,2))
        t=root(I.of(3))/2
        self.norms=[(I.of(1),I.of(0)),(-h,t),(-h,-t)]
        self.hx=[(I.of(1),I.of(0)),(h,t),(-h,t),(-I.of(1),I.of(0)),(-h,-t),(h,-t)]
        self.coeffs=[[(lower(F(-2,3)*dot(n,u)),upper(F(-2,3)*dot(n,u))) for u in self.norms] for n,_ in sides]
        self.offset=[lower(b) for _,b in sides]
        assert all(0<b<S for b in self.offset)
        self.ext=[]
        for (n,b),cs in zip(sides,self.coeffs):
            # Extend the ray in angular direction away from its nearest hex
            # normal u. n=A*u+B*m with m the normalized extrapolation of n.
            u=max(self.hx,key=lambda u:dot(n,u).a)
            choices=[]
            for factor in (2,4,8):
                raw=add(u,scale(factor,sub(n,u)))
                length=root(dot(raw,raw))
                m=scale(1/length,raw)
                # n=(1-1/factor)*u+length/factor*m.
                choices.append((m,[(lower(F(-2,3)*dot(m,t)),upper(F(-2,3)*dot(m,t))) for t in self.norms],
                                lower((b-F(factor-1,2*factor))*factor/length)))
            assert all(0<b<S for _,_,b in choices)
            self.ext.append(choices)
    @staticmethod
    def vec(p):
        return tuple(rounded(x) for x in p)
    @lru_cache(None)
    def base(self,i):
        k=F(i,256)
        c,s=turn_parameter(k)
        return [(rot(p,c,s)) for p in self.hx]
    @lru_cache(None)
    def extra(self,i,j,flip):
        c,s=self.base(i)[j]
        return [self.vec(rot((n[0],flip*n[1]),c,s)) for n,_ in self.sides]
    @lru_cache(None)
    def extrap(self,i,j,flip,side,choice):
        c,s=self.base(i)[j]
        m=self.ext[side][choice][0]
        return self.vec(rot((m[0],flip*m[1]),c,s))
    @lru_cache(None)
    def hex(self,i):
        return [self.vec(n) for n in self.base(i)[:3]]

MODES=[(1,1),(3,-1),(0,-1),(3,1),(1,-1),(4,1),(4,-1),(2,1),(2,-1),(0,1),(5,1),(5,-1)]

def fit(model,angles,hint=None):
    rows={}
    def row(i):
        if i not in rows:
            a=[(l-S//2,u-S//2) for l,u in map(model.support,angles.hex(i))]
            rows[i]=a+[(-u,-l) for l,u in a]
        return rows[i]
    def mismatch(i):
        v=row(i)
        return sum(v[j][0] for j in (0,2,4)),sum(v[j][1] for j in (0,2,4))
    def sign(i):
        a,b=mismatch(i)
        return 1 if a>0 else -1 if b<0 else 0
    def excess(v,co,b,f,shift):
        return model.hi(v)-b+sum(ceildiv(max((c+shift)*l,(c+shift)*u,(d+shift)*l,(d+shift)*u),S)
                                  for (c,d),(l,u) in zip(co,f))
    def extra(i,j,flip,side,choice,shift):
        rr=row(i)
        f=[rr[(j+flip*k)%6] for k in (0,2,4)]
        if choice<0:
            co,b=angles.coeffs[side],angles.offset[side]
            v=angles.extra(i,j,flip)[side]
        else:
            _,co,b=angles.ext[side][choice]
            v=angles.extrap(i,j,flip,side,choice)
        return excess(v,co,b,f,shift)
    # For adjacent k=i/256, angular step <=2/256. Interpolation error
    # in any extra-edge excess is < 2*(sec(1/256)-1) < 2/256^2.
    TOL=ceildiv(S,256**2)
    def verify(a,b,j,flip):
        if sign(a)*sign(b)!=-1:
            return False
        def cell(x,y,level):
            ma,mb=mismatch(x),mismatch(y)
            tol=ceildiv(TOL,4**level)
            if min(ma[0],mb[0])>tol or max(ma[1],mb[1])<-tol: return True
            for side,co in enumerate(angles.coeffs):
                ok=False
                for choice in (-1,0,1,2):
                    cc=co if choice<0 else angles.ext[side][choice][1]
                    for shift in (0,-cc[0][0],-cc[1][0],-cc[2][0]):
                        if max(extra(k,j,flip,side,choice,shift) for k in (x,y))<-2*tol:
                            ok=True
                            break
                    if ok: break
                if not ok:
                    if level>=2: return False
                    mid=F(x+y,2)
                    return cell(x,mid,level+1) and cell(mid,y,level+1)
            return True
        return all(cell(i,i+1,0) for i in range(a,b))
    # The unrotated centered body already meets all six hexagon sides.
    for j,flip in MODES:
        if all(model.hi(v)<=b for v,b in zip(angles.extra(0,j,flip),angles.offset)):
            return (0,0,j,flip)
    if hint and hint[0]!=hint[1] and verify(*hint):
        return hint
    # A true mismatch root may occur at the identity for every body. The
    # overlapping parameter range also encloses roots very close to that angle.
    grid=sorted(set(range(-8,154,4))|set(range(-8,16))|set(range(138,155))|{154})
    last=None
    for i in grid:
        s=sign(i)
        if not s:
            continue
        if last is not None and prev!=s:
            a,b=last,i
            while sign(a+1)==prev and a+1<b: a+=1
            while sign(b-1)==s and a+1<b: b-=1
            for j,flip in MODES:
                if verify(a,b,j,flip):
                    return (a,b,j,flip)
        last,prev=i,s
    return None

def unit_fan(n):
    # Rational half-angle parametrization of four quarter-circles.
    out=[]
    for j in range(n):
        d=n*n+j*j
        x,y=(n*n-j*j)*S//d,2*n*j*S//d
        out.extend(((x,y),(-y,x),(-x,-y),(y,-x)))
    return out

class SegmentSystem:
    """Five scalar segment parameters and all pairwise diameter conditions."""
    def __init__(self,g,yseg,qseg):
        de=(g.v[1],g.v[2])
        cd=(g.v[2],g.v[3])
        ef=(g.v[1],g.v[0])
        h=I.of(F(1,2))
        t=root(I.of(3))/2
        opp=[tuple(add(p,shift) for p in side) for side,shift in (
             (ef,(I.of(1),I.of(0))),(de,(h,t)),(cd,(-h,t)))]
        segments=[qseg,cd,ef,yseg,de]+opp
        self.ids=(0,1,2,3,4,2,4,1)
        self.segs=[]
        for a,b in segments:
            x,y=map(rounded,a); z,w=map(rounded,b)
            self.segs.append((x,y,z-x,w-y))
        self.lengths=[max(abs(dx),abs(dy)) for _,_,dx,dy in self.segs[:5]]
        coarse=unit_fan(64)
        self.rules=[]
        for m,(x,y,dx,dy) in enumerate(self.segs):
            for k,(a,b,da,db) in enumerate(self.segs[:m]):
                i,j=self.ids[m],self.ids[k]
                if i==j: continue
                def inequality(u,v):
                    e=u*dx+v*dy
                    f=-u*da-v*db
                    # Rounded endpoint component errors <=2/S. Two points
                    # together can cost <=4*(abs(u)+abs(v)) in grid products.
                    c=(S*norm_up((u,v))-u*(x-a)-v*(y-b)+4*(abs(u)+abs(v)))*S
                    if (max(0,e)+max(0,f))*S>c:
                        self.rules.append((i,j,e,f,c))
                for u,v in coarse:
                    inequality(u,v)
                # Additional tangents for almost-unit distances on the two
                # moving segments. The direction selection needs no precision.
                for si in range(9):
                    for sj in range(9):
                        u=x-a+(dx*si-da*sj)//8; v=y-b+(dy*si-db*sj)//8
                        if u*u+v*v>9*S*S//10:
                            inequality(u,v)
        for m,(x,y,dx,dy) in enumerate(self.segs):
            i=self.ids[m]
            for (u,v),h in BASE_PLANES:
                e=u*dx+v*dy
                c=(h-x*u-y*v+2*(abs(u)+abs(v)))*S
                if max(0,e)*S>c: self.rules.append((i,i,e,0,c))
        self.rules=list(dict.fromkeys(self.rules))
    def sharpen(self,bounds,rules):
        _,segments=self.points(bounds)
        for m,(x,y,dx,dy) in enumerate(self.segs):
            for k,(a,b,da,db) in enumerate(self.segs[:m]):
                i,j=self.ids[m],self.ids[k]
                if i==j: continue
                P,Q=segments[m],segments[k]
                u=(P[0]+P[2]-Q[0]-Q[2])//2
                v=(P[1]+P[3]-Q[1]-Q[3])//2
                if u*u+v*v < 95*S*S//100: continue
                e,f=u*dx+v*dy,-u*da-v*db
                c=(S*norm_up((u,v))-u*(x-a)-v*(y-b)+4*(abs(u)+abs(v)))*S
                rules.append((i,j,e,f,c))
    def contract(self,bounds,rules):
        lo,hi=map(list,zip(*bounds))
        for _ in range(5):
            old=(lo[:],hi[:])
            for i,j,e,f,c in rules:
                A=c-f*(lo[j] if f>=0 else hi[j])
                if e>0: hi[i]=min(hi[i],ceildiv(A,e))
                elif e<0: lo[i]=max(lo[i],A//e)
                elif A<0: return None
                if lo[i]>hi[i]: return None
                B=c-e*(lo[i] if e>=0 else hi[i])
                if f>0: hi[j]=min(hi[j],ceildiv(B,f))
                elif f<0: lo[j]=max(lo[j],B//f)
                elif B<0: return None
                if lo[j]>hi[j]: return None
            if (lo,hi)==old: break
        return tuple(zip(lo,hi))
    def points(self,bounds):
        boxlist=[]; seglist=[]
        for i,(x,y,dx,dy) in zip(self.ids,self.segs):
            a,b=bounds[i]
            p=(x+dx*a//S,y+dy*a//S); q=(x+dx*b//S,y+dy*b//S)
            seglist.append((*p,*q))
            boxlist.append((min(p[0],q[0])-3,max(p[0],q[0])+3,
                            min(p[1],q[1])-3,max(p[1],q[1])+3))
        return boxlist,seglist

def solve(system,angles,bounds,hints,depth=0,rules=None):
    STATS['visited']+=1
    if rules is None: rules=system.rules
    rules=[rr for rr in rules if (rr[2]*bounds[rr[0]][rr[2]>0]+rr[3]*bounds[rr[1]][rr[3]>0])>rr[4]]
    system.sharpen(bounds,rules)
    bounds=system.contract(bounds,rules)
    if bounds is None:
        STATS['excluded']+=1
        return
    lengths=[(b-a)*d//S for (a,b),d in zip(bounds,system.lengths)]
    if max(lengths)<S//250:
        boxes,segments=system.points(bounds)
        model=GenSupport(boxes,segments)
        hint=hints[-1] if hints else None
        ans=fit(model,angles,hint)
        if ans:
            hints[:]=[ans]
            STATS["fixed" if ans[0]==ans[1] else "bracket"]+=1
            STATS['placed']+=1
            STATS['depth']=max(depth,STATS['depth'])
            return
    if depth>=MAX_DEPTH:
        raise ValueError(('unresolved',bounds,lengths,system.points(bounds)[0]))
    j=lengths.index(max(lengths))
    a,b=bounds[j]
    m=(a+b)//2
    for interval in ((a,m),(m,b)):
        new=list(bounds);new[j]=interval
        solve(system,angles,new,hints,depth+1,rules)

def run_cases(g,verbose=True):
    global BASE_PLANES
    BASE_PLANES=known_planes(g)
    sides,chain=polygon(g)
    ang=Angles(sides)
    path=cut_path(g)
    for p in path:
        for z in (g.z,g.m):
            assert det(sub(z[8],z[7]),sub(rho(g,p),z[7])).b<0
    for m,(v,w) in enumerate(zip(path,path[1:])):
        yseg=(rho(g,v),rho(g,w))
        for j in range(256):
            s=I(I.of(F(j,256)).a,I.of(F(j+1,256)).b)
            a,b=yseg
            y=add(a,scale(s,sub(b,a)))
            d=circle_hit(backwards(g.frames[2]),y)
            assert d[1].a>g.z[0][1].b
        for i,(a,b) in enumerate(zip(chain,chain[1:])):
            system=SegmentSystem(g,yseg,(a,b))
            solve(system,ang,((0,S),)*5,[])
            if verbose:
                print('upper segment',m+1,i+1,dict(STATS),flush=True)

def checked_area(g):
    assert g.branch.a>0 and 0<LEFT<1 and 0<RIGHT<1 and 0<DIP<1
    R,B,L=cut_path(g); O=g.pts[14]
    # Exhibit an inscribed triangle containing the new internal vertex.
    fan=[g.pts[13],O]+[g.curve(I.of(F(j,48))) for j in range(1,49)]
    def within(a,b):
        return min(det(a,B).a,det(sub(b,a),sub(B,a)).a,det(B,b).a)>0
    assert any(within(a,b) for a,b in zip(fan,fan[1:])), "bend outside inscribed fan"
    assert det(sub(B,R),sub(L,B)).a>0
    assert det(sub(B,R),sub(O,R)).b<0
    assert det(sub(L,B),sub(g.curve(I.of(LEFT/2)),B)).b<0
    assert det(sub(B,R),scale(-1,R)).a>0 and det(sub(L,B),scale(-1,B)).a>0
    area=certify_area(g)
    gain=(det(R,O)-det(R,B)-det(B,L))/2+curve_area(g,192,F(0),LEFT)
    return area,gain,area-gain

def main():
    if not __debug__:
        raise RuntimeError("run without -O so all proof predicates are checked")
    parser=argparse.ArgumentParser()
    parser.add_argument("--corrupt-area",action="store_true")
    parser.add_argument("--corrupt-cut",action="store_true")
    parser.add_argument("--corrupt-placement",action="store_true")
    args=parser.parse_args()
    global DIP
    if args.corrupt_cut: DIP=-F(1,100)
    start=monotonic()
    g=Geometry(slant_parameter(SLANT))
    baseline_checks(g)
    baseline,gain,result=checked_area(g)
    check_upper(result,F(".84408") if args.corrupt_area else TARGET)
    gibbs=certify_area(Geometry(slant_parameter(F("1.5494"))))
    net=gibbs-result
    for name,val in (("Gibbs at 1.5494 degrees",gibbs),("baseline at selected slant",baseline),
                     ("removed at selected slant",gain),("net saving vs exact Gibbs",net),("new cover",result)):
        print(name,floor_decimal(val.a,20),floor_decimal(val.b+Q//10**20,20),flush=True)
    if args.corrupt_placement:
        # A nonzero extra translation cannot center the width-one disk.
        assert I.of(F(1,2)+F(1,1000)).b<=Q//2, "corrupt placement"
    run_cases(g,False)
    assert net.a*10**20 > 344753775357680*Q
    assert net.a*10**20 > 32078*10747076624*Q
    print("first segments",2,"second segments",len(polygon(g)[1])-1,"proof tree",dict(STATS))
    print("strict rational upper bound",TARGET,"seconds",round(monotonic()-start,3))

if __name__=="__main__":
    main()
