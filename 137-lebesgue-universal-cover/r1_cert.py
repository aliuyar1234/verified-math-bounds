"""Exact interval certificate for the 22-chord universal cover. See R1_PROOF.md."""
from fractions import Fraction as F
from math import isqrt, sqrt as fsqrt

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
    return x.sqrt() if hasattr(x, 'sqrt') else fsqrt(x)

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
    def __init__(self, k, trial=False):
        half = 0.5 if trial else I.of(F(1,2))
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
        if (branch if trial else branch.a)>0:
            d=sub(a,O)
            d2=dot(d,d)
            A=add(O,add(scale((d2-1)/d2,d),scale(root(d2-1)/d2,perp(d))))
        else:
            assert trial or branch.b<0
            A=X
        self.v,self.z,self.reg,self.m,self.r,self.S=v,z,reg,m,r,S
        self.G,self.Q,self.M=G,a,M
        self.branch=branch
        self.pts=[v[0],m[1],U,T,foot(line(z[1],z[2]),z[8]),z[2],
                  v[2],G,foot(line(z[5],z[6]),z[0]),z[6],v[4],m[9],X,A,O]
        self.P=foot(line(v[5],v[0]),G)
        self.frames=[line(z[2],z[3]),line(z[5],z[4]),line(z[1],z[0])]
        self.axis=line(M,scale(half,add(v[4],v[5])))
        self.trial=trial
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

def far_segment(v,w,center,ray):
    """The upward curtain on [v,w] avoids all unit disks with centre on the ray."""
    d=sub(w,v)
    u=sub(v,center)
    if max(dot(sub(p,center),ray).b for p in (v,w))>=0:
        return False
    if max(ray[1].b, center[1].b-min(v[1].a,w[1].a))>=0:
        return False
    # Lower bounds from a supporting line or from a closest endpoint.
    return (det(d,u)*det(d,u)-dot(d,d)).a>0 or any(
        dot(sub(p,center),direction).a>=0 and dot(sub(p,center),sub(p,center)).a>Q
        for p,direction in ((v,d),(w,scale(-1,d))))

class SupportBounds:
    def __init__(self,vertices,error):
        self.vertices=vertices
        self.error=error
        self.cones=[]
        for j,p in enumerate(vertices):
            u=sub(p,vertices[j-1])
            w=sub(p,vertices[(j+1)%5])
            inv=det(u,w).inv()
            self.cones.append((scale(inv,w),scale(inv,u)))
    def upper(self,v):
        row=[dot(p,v) for p in self.vertices]
        best=min(p.b for p in row)+Q+self.error.b
        for p,(w,u) in zip(row,self.cones):
            a,b=det(v,w),det(u,v)
            if min(a.a,b.a)>=0:
                best=min(best,(p+(a+b)*self.error).b)
        return best
    def support(self,v):
        return I(Q-self.upper(scale(-1,v)),self.upper(v))

def turn_parameter(k):
    return (1-k*k)/(1+k*k),2*k/(1+k*k)

def reserve_fit(g,ideal,eta):
    p=g.pts+[g.curve(I.of(1)),g.P]
    # The polygon replacing six unit arcs and the full image curve by
    # their chords is contained in the old and trimmed cover.
    sides=[]
    for i in (1,2,3,4,7,8,11,12,13,14,15):
        a,b=p[i],p[i+1]
        d=sub(b,a)
        n=scale(-1/root(dot(d,d)),perp(d))
        sides.append((n,dot(a,n)))
    s3=root(I.of(3))
    normals=[(I.of(1),I.of(0)),(I.of(F(-1,2)),s3/2),(I.of(F(-1,2)),-s3/2)]
    model=SupportBounds(ideal,eta)
    point=SupportBounds(ideal,I.of(0))
    def at(k,model):
        c,s=turn_parameter(k)
        f=[model.support(rot(u,c,s))-F(1,2) for u in normals]
        tx,ty=[sum((-F(2,3))*a*n[i] for a,n in zip(f,normals)) for i in (0,1)]
        return sum(f),(tx,ty),c,s
    # This first search proposes a bracket. The next assertion certifies it.
    lo,hi=F('.70'),F('.86')
    for _ in range(12):
        k=(lo+hi)/2
        if at(I.of(k),point)[0].a>0:
            hi=k
        else:
            lo=k
    radius=F('.014')
    lo,hi=k-radius,k+radius
    assert at(I.of(lo),model)[0].b<0 and at(I.of(hi),model)[0].a>0, ('sign bracket',eta)
    def verify(a,b,depth=0):
        mismatch,tr,c,s=at(hull(I.of(a),I.of(b)),model)
        if mismatch.a>0 or mismatch.b<0:
            return
        if all(model.upper(rot(n,c,s))+(dot(tr,n)-offset).b<0 for n,offset in sides):
            return
        assert depth<15, ('reserve polygon',eta)
        mid=(a+b)/2
        verify(a,mid,depth+1)
        verify(mid,b,depth+1)
    verify(lo,hi)

def upper(v):
    return F(v.b,Q)

def magnitude(v):
    return F(v.norm(),Q)

def fat(p,r):
    e=I.of(r)
    return tuple(v+I(-e.b,e.b) for v in p)

def graph_clip(g,t,h):
    """Vertical distance between the image curve and its new chord."""
    z=I.of(h)
    delta=I(-z.b,z.b)
    _,x,y=area_coeffs(g,I.of(t)+delta)
    _,a,b=area_coeffs(g,I.of(t))
    dx,dy=(p.c[1]+2*delta*q.c[2] for p,q in ((a,x),(b,y)))
    ddx,ddy=(p.c[2]+3*delta*q.c[3] for p,q in ((a,x),(b,y)))
    assert dx.b<0 and dy.b<0
    curvature=2*(dx*ddy-dy*ddx)/(dx*dx*dx)
    assert curvature.b<0
    length=g.curve(t-h)[0]-g.curve(t+h)[0]
    return upper((-curvature)*length*length/8)

def lip(frame,c,error):
    a,e=frame
    off=det(e,sub(c,a))
    # A displacement of Euclidean norm <= error changes the perpendicular
    # distance by at most error. Gradient norm for the scalar root is 1/sqrt(1-off^2).
    dist=I.of(magnitude(off)+error)
    return upper(1/root(1-dist*dist))

def tight_geometry(g,t,width,err):
    """t is the midpoint of a cell. tau in [t-width,t+width] is unknown."""
    dt=I.of(width)
    T=I.of(t)+I(-dt.b,dt.b)
    V=sub(g.pts[13],g.pts[14])
    def ideal_at(tau):
        x=add(g.pts[14],scale(tau,V))
        l=circle_hit(g.frames[1],x)
        d=circle_hit(g.frames[2],l)
        n=circle_hit(g.frames[0],x)
        return [x,l,d,unit_intersection(d,n),n]
    ideal=ideal_at(I.of(t))
    # Enclose the variations from the centre of the cell with first derivatives.
    v=ideal_at(Jet([T,I.of(1),0,0,0,0]))
    shifts=[width*upper(root(p[0].c[1]*p[0].c[1]+p[1].c[1]*p[1].c[1]))
            if p[0].c[1].a*p[0].c[1].b>0 and p[1].c[1].a*p[1].c[1].b>0
            else width*(magnitude(p[0].c[1])+magnitude(p[1].c[1])) for p in v]
    x,l,d,y,n=[fat(p,a) for p,a in zip(ideal,shifts)]
    de,cd,ef=g.frames
    for z in (g.z,g.m):
        assert det(sub(z[8],z[7]),sub(fat(y,err),z[7])).b<0
    en=err*lip(de,y,err)
    ed=err*lip(ef,y,err)
    el=ed*lip(cd,d,ed)
    assert (d[1]-ed).a>g.z[0][1].b and g.v[3][1].b<0
    # Validate which ray-circle intersection is meant at every reference point.
    for p,c,frame in ((n,y,backwards(de)),(d,y,backwards(ef)),
                      (l,d,backwards(cd)),(n,x,de),(l,x,cd),(d,l,ef)):
        assert dot(sub(p,c),frame[1]).a>0
    # Left and right of the straight chord every possible failing point
    # is excluded using the two extreme contact positions.
    left=[g.P]+[g.curve(F(j,4)) for j in (4,3,2,1)]+[g.pts[14]]
    right=[g.pts[13],g.pts[12],g.pts[11]]
    for chain,ctr,ray in ((left,fat(l,el),cd[1]),(right,fat(n,en),de[1])):
        for a,b in zip(chain,chain[1:]):
            assert far_segment(a,b,ctr,ray)
    for ctr,ray in ((fat(l,el),cd[1]),(fat(n,en),de[1])):
        assert ray[1].b<0 and all(dot(sub(p,ctr),ray).b<0 for p in (g.pts[13],g.pts[14]))
    # On/above the straight chord q=x + s V + (0,w), w>=0.
    # Tangent support from the two almost-known contact endpoints bounds s,w.
    u,vv=sub(x,l),sub(x,n)
    sl,sn=dot(V,u),dot(V,vv)
    assert sl.b<0<sn.a and u[1].a>0 and vv[1].a>0
    minus=upper(I.of(el)/(-sl))
    plus=upper(I.of(en)/sn)
    ds=max(minus,plus)
    rise=min(upper((I.of(el)+I.of(plus)*(-sl))/u[1]),
             upper((I.of(en)+I.of(minus)*sn)/vv[1]))
    eq=ds*upper(root(dot(V,V)))+rise
    # For q displacement relative to x the more accurate circle endpoint
    # derivative can be projected along V, and then along the vertical.
    def contact_error(frame,ctr):
        # c(s) is the corresponding circle-line endpoint along the segment
        # of centres from x to q. Bound it first by the isotropic Lipschitz bound.
        rough=lip(frame,x,eq)*eq
        direction=sub(fat(x,eq),fat(ctr,rough))
        denom=dot(direction,frame[1])
        assert denom.a*denom.b>0
        return ds*magnitude(dot(direction,V)/denom)+rise*magnitude(direction[1]/denom)
    er_l=max(el,contact_error(cd,l))
    er_n=max(en,contact_error(de,n))
    er_d=max(ed,er_l*lip(ef,l,er_l))
    assert (l[0]-er_l).a>0
    errors=(eq,er_l,er_d,err,er_n)
    eta=max(a+b for a,b in zip(shifts,errors))
    return ideal,I.of(eta),errors

# Adjacent chords, with parameter endpoints all strictly between 0 and 1/4.
CUTS=tuple((F(i,1000),F(3,1000)) for i in range(118,245,6))

def savings(g,t,h):
    a,b=t-h,t+h
    return curve_area(g,4,a,b)-det(g.curve(a),g.curve(b))/2

def certify_cut(g,t,h):
    assert 0<t-h<t+h<F(1,4)
    err=graph_clip(g,t,h)
    count=4
    for j in range(count):
        w=h/count
        s=t-h+(2*j+1)*w
        ideal,eta,_=tight_geometry(g,s,w,err)
        reserve_fit(g,ideal,eta)
    gain=savings(g,t,h)
    assert gain.a>0
    return gain

def corruption_controls(g,area):
    try:
        check_upper(area,F('0.8440935943'))
    except ValueError:
        pass
    else:
        raise RuntimeError('accepted false baseline area')
    p=g.pts[2]
    try:
        g.pts[2]=add(p,(F(1,10000),0))
        certify_area(g)
    except AssertionError:
        pass
    else:
        raise RuntimeError('accepted damaged E arc')
    finally:
        g.pts[2]=p

def main():
    import sys
    from time import monotonic
    if not __debug__:
        raise RuntimeError('run without -O so that all predicates are checked')
    start=monotonic()
    g=Geometry(slant_parameter(F('1.5494')))
    baseline_checks(g)
    area=certify_area(g)
    assert F('0.844093594386488') < F(area.a,Q)
    check_upper(area,F('0.844093594386491'))
    if '--corrupt-area' in sys.argv:
        check_upper(area,F('0.8440935943'))
    if '--corrupt-arc' in sys.argv:
        g.pts[2]=add(g.pts[2],(F(1,10000),0))
        certify_area(g)
    if '--corrupt-placement' in sys.argv:
        model,_,_=tight_geometry(g,F('.17'),F('.0001'),F('.00000003'))
        reserve_fit(g,model,I.of(F(1,10)))
    corruption_controls(g,area)
    assert all(t+h<=u-k for (t,h),(u,k) in zip(CUTS,CUTS[1:]))
    gain=sum(certify_cut(g,t,h) for t,h in CUTS)
    result=area-gain
    upper_bound=F('0.844093594279021')
    check_upper(result,upper_bound)
    for label,v in [('Gibbs baseline',area),('removed area',gain),('new cover',result)]:
        print(label,floor_decimal(v.a,20),floor_decimal(v.b+Q//10**20,20),flush=True)
    print('rational upper bound',upper_bound)
    print('margin vs Gibbs',F('0.8440935944')-upper_bound,'vs BBG',F('0.8441153')-upper_bound)
    print('seconds',round(monotonic()-start,3))

if __name__=='__main__':
    main()
