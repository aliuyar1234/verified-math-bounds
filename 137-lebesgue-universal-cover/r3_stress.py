"""Independent floating-point geometry, adversarial placements, and area integration."""
import argparse
import math
from itertools import combinations
from time import monotonic
import numpy as np
from scipy.optimize import brentq

SLANT, LEFT, RIGHT, DIP, KNOT = 1.57, .42, .42, .00054, -.08
TARGET = .844087886357655
TAU = math.tau
TRIPLE = np.arange(3)*TAU/3

def cross(a,b):
    return a[...,0]*b[...,1]-a[...,1]*b[...,0]

def turn(a):
    return np.stack((-a[...,1],a[...,0]),axis=-1)

def unit(v):
    return v/np.linalg.norm(v,axis=-1,keepdims=True)

def intersect(a,b,c,d):
    return a+(b-a)*cross(c-a,d-c)/cross(b-a,d-c)

def circle_line(a,b,centers):
    v=b-a
    w=centers-a
    linear=w@v
    disc=linear**2+(v@v)*(1-np.sum(w*w,axis=-1))
    return a+np.expand_dims((linear+np.sqrt(disc))/(v@v),-1)*v

def two_circles(a,b):
    delta=b-a
    return (a+b)/2+turn(delta)*np.expand_dims(np.sqrt(1/np.sum(delta**2,axis=-1)-.25),-1)

def project(a,b,p):
    d=unit(b-a)
    return a+np.expand_dims((p-a)@d,-1)*d

class Cover:
    def __init__(self,slant=SLANT):
        angles=np.arange(6)*TAU/6
        orbit=lambda x,y: np.column_stack((x*np.cos(angles)-y*np.sin(angles),x*np.sin(angles)+y*np.cos(angles)))
        v=orbit(-.5,.5/math.sqrt(3))
        def slanted(s):
            a=orbit(-.5,.5*math.tan(math.radians(15-s/2)))
            b=orbit(-.5,-.5*math.tan(math.radians(15+s/2)))
            return np.stack((a,b),axis=1).reshape(12,2)
        z,m,b=slanted(slant),slanted(-slant),slanted(0)
        R=intersect(z[0],z[11],m[0],m[11])
        S=circle_line(z[7],z[6],R)
        G=circle_line(v[2],v[3],z[0])
        M=(v[1]+v[2])/2
        O=two_circles(M,b[5])
        Q=m[5]
        T=two_circles(S,z[8])
        X=two_circles(z[2],Q)
        d=Q-O
        A=O+((d@d-1)*d+math.sqrt(d@d-1)*turn(d))/(d@d)
        assert (Q-X)@(O-X)>0
        self.v,self.z,self.M,self.O,self.A=v,z,M,O,A
        self.S,self.R,self.G=S,R,G
        self.p=[v[0],m[1],circle_line(b[2],b[1],z[6]),T,project(z[1],z[2],z[8]),
                z[2],v[2],G,project(z[5],z[6],z[0]),z[6],v[4],m[9],X,A,O,
                self.gamma(np.array(1.)),project(v[5],v[0],G)]
        self.centers={1:z[6],3:z[8],7:z[0],11:z[2],12:Q,15:G}
    def reflect(self,p):
        u=unit(self.v[2]-self.v[1])
        return p-2*np.expand_dims((p-self.M)@u,-1)*u
    def five(self,t):
        x=self.O+np.expand_dims(t,-1)*(self.A-self.O)
        return self.five_at(x)
    def five_at(self,x):
        z=self.z
        n=circle_line(z[2],z[3],x)
        l=circle_line(z[5],z[4],x)
        d=circle_line(z[1],z[0],l)
        return x,l,d,two_circles(d,n),n
    def gamma(self,t):
        return self.reflect(self.five(t)[3])
    def endpoints(self,l=LEFT,r=RIGHT):
        return self.O+r*(self.A-self.O),self.gamma(np.array(l))
    def bend(self):
        return (1-DIP)*(self.O+KNOT*(self.A-self.O))
    def boundary(self,steps,cut=True,l=LEFT,r=RIGHT):
        out=[]
        for i,p in enumerate(self.p):
            q=self.p[(i+1)%len(self.p)]
            if i in self.centers:
                c=self.centers[i]
                u,v=p-c,q-c
                angle=math.atan2(cross(u,v),u@v)
                assert 0<angle<math.pi/4
                ts=math.atan2(u[1],u[0])+np.arange(steps)*angle/steps
                out.append(c+np.column_stack((np.cos(ts),np.sin(ts))))
            elif i==14:
                if cut:
                    out.extend((self.endpoints(l,r)[0][None,:],self.bend()[None,:]))
                start=l if cut else 0
                out.append(self.gamma(np.linspace(start,1,steps,endpoint=False)))
            else:
                out.append(p[None,:])
        return np.vstack(out)
    def area(self,n,cut=True,l=LEFT,r=RIGHT):
        p=self.boundary(n,cut,l,r)
        q=np.roll(p,-1,axis=0)
        return -np.sum((q[:,0]-p[:,0])*(p[:,1]+q[:,1])/2)

class Reuleaux:
    def __init__(self,points):
        self.p=np.array(points)
        self.arcs=[]
        for p in self.p:
            vec=self.p-p
            lengths=(vec*vec).sum(axis=1)
            assert max(lengths)<1+4e-14
            ends=vec[abs(lengths-1)<4e-14]
            assert len(ends)==2
            a,b=np.arctan2(ends[:,1],ends[:,0])
            if (b-a)%TAU>math.pi: a,b=b,a
            self.arcs.append((p,a,(b-a)%TAU))
        assert abs(sum(d for _,_,d in self.arcs)-math.pi)<2e-12
    def support(self,t):
        x,y=np.cos(t),np.sin(t)
        h=np.maximum.reduce([p[0]*x+p[1]*y for p in self.p])
        for (u,v),a,d in self.arcs:
            h=np.where((t-a)%TAU<=d,1+u*x+v*y,h)
        return h

def regular(n):
    a=TAU*np.arange(n)/n
    return Reuleaux(.5/math.cos(math.pi/(2*n))*np.column_stack((np.cos(a),np.sin(a))))

class Fourier:
    def __init__(self,terms):
        self.terms=terms
        assert all(j%2 for j,_,_ in terms)
        assert sum((j*j-1)*math.hypot(a,b) for j,a,b in terms)<.5
    def support(self,t):
        return np.zeros_like(t)+.5+sum(a*np.cos(j*t)+b*np.sin(j*t) for j,a,b in self.terms)

class Mixture:
    def __init__(self,*terms):
        self.terms=terms
        assert abs(sum(w for w,_ in terms)-1)<1e-14 and min(w for w,_ in terms)>0
    def support(self,t):
        return sum(w*b.support(t) for w,b in self.terms)

def roots(body):
    def f(t):
        return sum(body.support(t+a) for a in TRIPLE)-1.5
    grid=np.linspace(0,TAU/6,385)
    v=f(grid)
    if max(abs(v))<2e-14: return [0.]
    ans=[x for x,y in zip(grid,v) if abs(y)<2e-14]
    ans.extend(brentq(f,a,b,xtol=5e-15) for a,b,y,z in zip(grid,grid[1:],v,v[1:]) if y*z<0)
    return sorted(set(round(q,14) for q in ans))

def moves(body):
    for base in roots(body):
        for j in range(6):
            a=base+j*TAU/6
            for flip in (1,-1):
                f=body.support(a+flip*TRIPLE)-.5
                t=-(2/3)*np.array([f@np.cos(TRIPLE),f@np.sin(TRIPLE)])
                yield a,flip,t

def planes(points):
    edge=np.roll(points,-1,axis=0)-points
    assert min(np.linalg.norm(edge,axis=1))>1e-12
    n=-turn(unit(edge))
    return np.arctan2(n[:,1],n[:,0]),n,np.sum(points*n,axis=1)

def excess(body,P,m):
    a,s,v=m
    t,n,b=P
    return float(np.max(body.support(a+s*t)+n@v-b))

def pressure(g,t):
    return Reuleaux(g.five(np.array(t)))

def e_pressure(g):
    flip=lambda p:2*project(g.v[0],g.v[3],p)-p
    return Reuleaux([g.p[3],g.S,g.R,flip(g.S),flip(g.p[3]),flip(g.z[8]),g.z[8]])

def cut_excesses(body,g):
    a,b=g.endpoints()
    vals=[]
    for p,q in ((a,g.bend()),(g.bend(),b)):
        n=-turn(unit(q-p))
        nr=g.reflect(n)-g.reflect(np.zeros(2))
        vals.append([float(body.support(math.atan2(u[1],u[0]))-n@p) for u in (n,nr)])
    return np.max(vals,axis=0)

def main():
    parser=argparse.ArgumentParser()
    for flag in ('area','cut','placement'):
        parser.add_argument('--corrupt-'+flag,action='store_true')
    args=parser.parse_args()
    start=monotonic()
    g=Cover()
    if args.corrupt_cut:
        # Move the retained chord endpoint into the centered unit disk.
        g.bend = lambda: np.zeros(2)
    p=g.boundary(192)
    t,n,b=planes(p)
    assert min(b)>.5-2e-12,'the cut excludes part of the unit disk'
    P=(t,n,b)
    samples=np.linspace(0,TAU,513)
    examples={'disk':Fourier([]),**{f'regular {j}':regular(j) for j in (3,5,7,9)}}
    for t0 in sorted(set(np.linspace(0,1,201))|set(np.linspace(.40,.46,61))|{0.,LEFT,RIGHT,LEFT-1e-7,LEFT+1e-7,RIGHT-1e-7,RIGHT+1e-7}):
        examples[f'A pressure {t0:.8f}']=pressure(g,t0)
    a,b0=g.endpoints()
    for label,q in (('straight endpoint',a),('new bend',g.bend()),('image endpoint',b0)):
        v=g.five_at(q)
        assert np.linalg.norm(v[0]-q)<1e-14
        examples['pressure through '+label]=Reuleaux(v)
    examples['E pressure']=e_pressure(g)
    f=Fourier([(3,.034,.014),(5,.004,-.0017),(7,.001,.0005)])
    examples['smooth odd modes']=f
    examples['smooth high modes']=Fourier([(5,.007,.002),(9,.0015,-.001),(11,.0006,.0001)])
    examples['mixed shapes']=Mixture((.51,pressure(g,.17)),(.31,regular(7)),(.18,f))
    for j in range(1,9):
        t0=min(LEFT,RIGHT)*j/10
        b1=Mixture((.421,pressure(g,t0)),(.579,pressure(g,t0+.006)))
        e=cut_excesses(b1,g)
        assert min(e)>1e-8,('expected penetration in both placements',t0,e)
        examples[f'double entry {j}']=b1
    # Minkowski sums keep constant width exactly in real arithmetic.
    near=[pressure(g,t) for t in (.38,.41,.42,.425,.43,.435,.44,.46)]
    for i,j in combinations(range(len(near)),2):
        for w in (.1,.35,.5,.75,.9):
            examples[f'pressure pair {i}/{j}/{w}']=Mixture((w,near[i]),(1-w,near[j]))
    for i,j,k in combinations(range(len(near)),3):
        triple=(near[i],near[j],near[k])
        for weights in ((1/3,1/3,1/3),(.8,.15,.05),(.05,.8,.15),(.15,.05,.8)):
            examples[f'grid triple {i}/{j}/{k}/{weights}']=Mixture(*zip(weights,triple))
    # Reflected components preserve the initial hexagon contacts and exchange
    # the two near-corner positions. Test both sides of the observed transition.
    class Mirror:
        def __init__(self,body):
            self.body=body
        def support(self,t):
            return self.body.support(2*math.pi/3-t)
    for t0 in (.425,.4269,.42698,.427,.43):
        for w in (.1,.5,.9):
            b1=pressure(g,t0)
            examples[f'reflected mixture {t0}/{w}']=Mixture((w,b1),(1-w,Mirror(b1)))
    rng=np.random.default_rng(13703)
    for k in range(150):
        indices=rng.choice(len(near),3,replace=False)
        weights=rng.dirichlet([1.,1.,1.])
        examples[f'pressure triple {k}']=Mixture(*[(w,near[i]) for w,i in zip(weights,indices)])
    for k in range(25):
        t=rng.uniform(.15,.55)
        q=g.O+t*(g.A-g.O)
        q+=rng.uniform(-.0008,.0008)*unit(q)
        examples[f'off-curve pentagon {k}']=Reuleaux(g.five_at(q))
    worst=-1.
    for name,b1 in examples.items():
        assert max(abs(b1.support(samples)+b1.support(samples+math.pi)-1))<2e-13,name
        err,m=min(((excess(b1,P,m),m) for m in moves(b1)),key=lambda v:v[0])
        if args.corrupt_placement and name=='disk':
            a,flip,v=m
            err=excess(b1,P,(a,flip,v+np.array((.001,0.))))
        assert err<5e-12,(name,err)
        worst=max(worst,err)
    # Four necessary lines already exclude this body for the deeper chord.
    # This numerical check uses analytic Reuleaux supports and independently
    # searched angles. Exhaustiveness is checked in the exact verifier.
    obstruction=pressure(g,.42698)
    edges=[(g.p[j],g.p[j+1]) for j in (2,4,8)]+[g.endpoints(.427,.427)]
    normals=np.array([-turn(unit(q-p)) for p,q in edges])
    necessary=(np.arctan2(normals[:,1],normals[:,0]),normals,
               np.array([n@p for n,(p,q) in zip(normals,edges)]))
    obstruction_excess=min(excess(obstruction,necessary,m) for m in moves(obstruction))
    assert obstruction_excess>1e-9,obstruction_excess
    area=[g.area(n) for n in (8192,32768,131072)]
    orig=g.area(131072,False)
    assert abs(area[-1]-area[-2])<2e-12
    assert area[-1]<(TARGET-1e-5 if args.corrupt_area else TARGET), 'area outside the claimed bound'
    assert abs(area[-1]-.844087886357653)<2e-13
    print('independent sliced areas' ,*[f'{x:.15f}' for x in area])
    print(f'net saving vs original Gibbs {Cover(1.5494).area(131072,False)-area[-1]:.14g}')
    print(f'same-slant removal {orig-area[-1]:.14g}')
    print(f'{len(examples)} whole-body fits, 8 perturbed double entries, worst excess {worst:.3g}')
    print(f'symmetric .427 chord: pressure .42698 excess {obstruction_excess:.9g}')
    print(f'seconds {monotonic()-start:.3f}')

if __name__=='__main__':
    main()
