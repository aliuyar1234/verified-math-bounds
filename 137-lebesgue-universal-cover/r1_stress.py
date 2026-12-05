"""Numerical, independent containment tests; never imported by the certificate."""
import math
from itertools import combinations
import numpy as np
from scipy.optimize import brentq
from r1_cert import CUTS, Geometry, add, sub, scale, unit_intersection, circle_hit, line, foot

TAU=math.tau

def vector_curve(g,ts):
    """Independently trace the image using the quadratic for a line-circle hit."""
    def hit(a,b,c):
        a,b=np.array(a),np.array(b)
        v=b-a
        u=c-a
        uv=u@v
        vs=v@v
        coeff=(uv+np.sqrt(uv*uv+vs*(1-(u*u).sum(axis=1))))/vs
        return a+coeff[:,None]*v
    O,A=np.array(g.pts[14]),np.array(g.pts[13])
    x=O+ts[:,None]*(A-O)
    z=g.z
    n=hit(z[2],z[3],x)
    l=hit(z[5],z[4],x)
    d=hit(z[1],z[0],l)
    delta=n-d
    left=np.column_stack((-delta[:,1],delta[:,0]))
    y=(n+d)/2+left*np.sqrt(1/(delta*delta).sum(axis=1)-.25)[:,None]
    # The mirror axis is normal to DE and passes through its midpoint.
    e=np.subtract(g.v[2],g.v[1]); e/=np.linalg.norm(e)
    return y-2*((y-np.array(g.M))@e)[:,None]*e

def boundary(g, steps=192, cuts=CUTS):
    points=g.pts+[g.curve(1),g.P]
    arcs={1:g.z[6],3:g.z[8],7:g.z[0],11:g.z[2],12:g.Q,15:g.G}
    out=[]
    for i,a in enumerate(points):
        b=points[(i+1)%len(points)]
        if i in arcs:
            c=arcs[i]
            u,v=sub(a,c),sub(b,c)
            angle=math.atan2(u[0]*v[1]-u[1]*v[0],u[0]*v[0]+u[1]*v[1])
            assert 0<angle<.5
            ts=math.atan2(u[1],u[0])+np.arange(steps)*angle/steps
            out.extend(np.column_stack((c[0]+np.cos(ts),c[1]+np.sin(ts))))
        elif i==14:
            ts=set(np.arange(steps)/steps)
            for t,h in cuts:
                lo,hi=float(t-h),float(t+h)
                ts={s for s in ts if s<=lo or s>=hi}
                ts.update((lo,hi))
            out.extend(vector_curve(g,np.array(sorted(ts))))
        else:
            out.append(a)
    return np.array(out)

class Reuleaux:
    def __init__(self,vertices):
        self.v=np.array(vertices)
        self.arcs=[]
        for i,p in enumerate(self.v):
            diffs=self.v-p
            lengths=np.sum(diffs**2,axis=1)
            assert max(lengths)<1+2e-14
            ends=diffs[abs(lengths-1)<2e-14]
            assert len(ends)==2
            a,b=np.arctan2(ends[:,1],ends[:,0])
            if (b-a)%TAU>math.pi:
                a,b=b,a
            self.arcs.append((p,a,(b-a)%TAU))
        assert abs(sum(d for _,_,d in self.arcs)-math.pi)<1e-12
    def support(self,t):
        x,y=np.cos(t),np.sin(t)
        h=np.maximum.reduce([p[0]*x+p[1]*y for p in self.v])
        for (u,v),a,d in self.arcs:
            h=np.where((t-a)%TAU<=d,1+u*x+v*y,h)
        return h

def regular(n):
    r=.5/math.cos(math.pi/(2*n))
    ts=TAU*np.arange(n)/n
    return Reuleaux(np.column_stack((r*np.cos(ts),r*np.sin(ts))))

def pressure(g,t):
    x=add(g.pts[14],scale(t,sub(g.pts[13],g.pts[14])))
    n=circle_hit(g.frames[0],x)
    l=circle_hit(g.frames[1],x)
    d=circle_hit(g.frames[2],l)
    y=unit_intersection(d,n)
    return Reuleaux([x,l,d,y,n])

class Fourier:
    def __init__(self,terms):
        self.terms=terms
        assert sum((j*j-1)*math.hypot(a,b) for j,a,b in terms)<.5
    def support(self,t):
        h=np.zeros_like(t)+.5
        for j,a,b in self.terms:
            h+=a*np.cos(j*t)+b*np.sin(j*t)
        return h

class Mixture:
    def __init__(self,bodies):
        self.bodies=bodies
        assert abs(sum(w for w,_ in bodies)-1)<1e-14
    def support(self,t):
        return sum(w*b.support(t) for w,b in self.bodies)

def faces(p):
    edge=np.roll(p,-1,axis=0)-p
    length=np.linalg.norm(edge,axis=1)
    n=np.column_stack((edge[:,1]/length,-edge[:,0]/length))
    return np.arctan2(n[:,1],n[:,0]),np.sum(p*n,axis=1)

TRIPLE=np.arange(3)*TAU/3
def roots(body):
    def mismatch(t):
        return sum(body.support(t+a) for a in TRIPLE)-1.5
    ticks=np.linspace(0,TAU/6,361)
    values=mismatch(ticks)
    if max(abs(values))<2e-14:
        return [0.]
    ans=[x for x,v in zip(ticks,values) if abs(v)<2e-14]
    ans.extend(brentq(mismatch,a,b,xtol=5e-15) for a,b,v,w in zip(ticks,ticks[1:],values,values[1:]) if v*w<0)
    return sorted(set(round(q,14) for q in ans))

def moves(body):
    for base in roots(body):
        for flip in [1,-1]:
            for j in range(6):
                a=base+j*TAU/6
                h=body.support(a+flip*TRIPLE)-.5
                t=-(2/3)*np.array([np.sum(h*np.cos(TRIPLE)),np.sum(h*np.sin(TRIPLE))])
                yield a,flip,t

def errors(body,planes,move):
    t,h=planes
    a,flip,v=move
    return body.support(a+flip*t)+v[0]*np.cos(t)+v[1]*np.sin(t)-h

def best(body,p):
    return min(((max(errors(body,p,m)),m) for m in moves(body)),key=lambda pair:pair[0])

def e_pressure(g):
    axis=line(g.v[0],g.v[3])
    def reflect(p):
        return sub(scale(2,foot(axis,p)),p)
    return Reuleaux([g.pts[3],g.S,g.r,reflect(g.S),reflect(g.pts[3]),
                     reflect(g.z[8]),g.z[8]])

def area_by_slices(g,n,cuts):
    p=boundary(g,n,cuts)
    q=np.roll(p,-1,axis=0)
    return -np.sum((q[:,0]-p[:,0])*(p[:,1]+q[:,1])/2)

def frame_trials(g):
    def hex_area(offset):
        rad=math.radians(offset)/2
        a=math.pi/6
        return (math.tan(a+rad)+math.tan(a-rad)+math.tan(a))/2
    for off in (.1,1):
        print(f'hexagon, normal offset {off} deg: area cost {hex_area(off)-hex_area(0):.12g}')
    def corner(angle):
        a,b=(.5*(math.tan(math.pi/6)-math.tan(math.radians(15+d*angle/2)))
             for d in (-1,1))
        return math.sqrt(3)*a*b/4
    for s in (1.4494,1.6494):
        print(f'one shifted slant {s} deg: pre-reduction area change '
              f'{corner(1.5494)-corner(s):.12g}')
    # Corresponding endpoints of contacts on all three pairs of original sides.
    for j,k,a,b in ((1,9,g.v[0],g.v[4]),(11,5,g.v[4],g.v[2])):
        mismatch=np.subtract(g.pts[j],g.pts[k])-np.subtract(a,b)
        assert np.linalg.norm(mismatch)<1e-14
    assert np.linalg.norm(np.subtract(g.P,g.G)-np.subtract(g.v[0],g.v[2]))<1e-14

def run():
    from time import monotonic
    start=monotonic()
    g=Geometry(math.tan(math.radians(1.5494/2)),True)
    frame_trials(g)
    p=faces(boundary(g,256))
    t=np.arange(1024)*TAU/1024
    circle=Fourier([])
    examples={'disk':circle}
    for n in (3,5,7,9):
        examples[f'Reuleaux {n}']=regular(n)
    for s in (0,.1,.118,.15,.17,.22,.244,.25,.5,.75,1):
        examples[f'A pressure {s}']=pressure(g,s)
    examples['E pressure at T']=e_pressure(g)
    examples['smooth asymmetric']=Fourier([(3,.034,.014),(5,.004,-.0017),(7,.001,.0005)])
    examples['smooth high modes']=Fourier([(5,.007,.002),(9,.0015,-.001),(11,.0006,.0001)])
    examples['asymmetric mixture']=Mixture([(.51,pressure(g,.17)),(.31,regular(7)),(.18,examples['smooth asymmetric'])])
    for name,b in examples.items():
        assert np.max(abs(b.support(t)+b.support(t+math.pi)-1))<2e-13,name
        err,(a,flip,v)=best(b,p)
        print(f'{name:23s} angle {math.degrees(a):10.5f} sign {flip:+d} '
              f'translation ({v[0]: .9f}, {v[1]: .9f}) max excess {err:.3g}')
        assert err<4e-12,(name,err)
    # Force the non-symmetry branch used in the proof. For this body this
    # supplies a separate witness even though an unchanged chord also fits.
    b=pressure(g,.17)
    m=next(m for m in moves(b) if m[1]==1 and 75<math.degrees(m[0])<76)
    assert max(errors(b,p,m))<4e-12
    areas=[area_by_slices(g,n,CUTS) for n in (4096,16384,65536)]
    base=area_by_slices(g,65536,())
    assert abs(areas[-1]-areas[-2])<3e-11
    assert abs(areas[-1]-.844093594279)<2e-12
    assert base-areas[-1]>1.05e-10
    print('vertical-strip areas:',*[f'{v:.15f}' for v in areas])
    print(f'independent baseline minus trimmed area {base-areas[-1]:.12g}')
    print(f'{len(examples)} bodies; {monotonic()-start:.3f} seconds')

if __name__=='__main__':
    run()
