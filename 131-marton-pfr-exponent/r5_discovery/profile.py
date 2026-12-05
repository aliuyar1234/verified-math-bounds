"""Generate cyclic supports with explicit costs for the two marginals and rotated posterior."""
from base import *
from scipy.sparse import coo_matrix
from itertools import product

def anchors(m):
    return [xx,ss,m.RU((),2),m.RU((),1),m.RU((2,),1)]
def transport(m,n):
    k,w,v,lo=n
    w,lo=space(tuple(w)),space(tuple(lo))
    b=next(j for j in w if reduce(j,lo))
    if k=='cyc':
        H=m.H
        def Q(z,u):
            f=flag(z,u)
            return m.R(f) if not m.ref and not m.kl else add(m.cost(f),m.h(f))
        cost=m.cost(flag(w,v))
    elif k in ('anycyc','ucyc'):
        H=m.U
        Q=m.RU
        cost=diff(Q(w,v),m.hu(w,v))
    else:raise ValueError(n)
    q=Q(w,v)
    x,s=m.cyclic(H,w,v,lo)
    return (cost,x,s,
            lin((F(1,2),Q(lo,v)),(F(1,2),Q(lo,v^b)),(-1,q)),
            diff(Q(lo,b),q),
            lin((F(1,2),Q(join(lo,v),b)),(F(1,2),Q(join(lo,v^b),b)),(-1,q)))

class Source:
    def __init__(self,src,curve,c,g):
        self.anc=anchors(src.m)
        original=src.m.primary
        # These coordinates are shared with the parent and cannot be peeled.
        src.m.primary=lambda: add(original(),*self.anc)
        self.p=p=StaticSolver(src,float(c),np.asarray(curve,float),float(g))
        src.m.primary=original
        self.anc=anchors(src.m)
        self.ids=[[p.idx[k] for k in r] for r in self.anc]
        self.vals=[list(r.values()) for r in self.anc]
        self.h=p.h
        for cols,v in zip(self.ids,self.vals):
            self.h.addRow(0,0,len(cols),np.array(cols,np.int32),np.asarray(v,float))
        self.start=len(p.active)
        self.status={}
    def price(self,vector,mask=None):
        h=self.h
        for i,b in enumerate(vector):
            h.changeRowBounds(self.start+i,b,b) if mask is None or mask[i] else h.changeRowBounds(self.start+i,-highspy.kHighsInf,highspy.kHighsInf)
        h.run()
        if h.getModelStatus()==highspy.HighsModelStatus.kOptimal:
            sol=h.getSolution()
            return np.r_[1., sol.row_dual[self.start:]],h.getObjectiveValue(),sol
        status,exists,ray=h.getDualRay()
        if exists:
            plane=np.asarray(ray[self.start:]); err=float(plane@np.array(vector))
            if abs(err)>1.e-7:
                sign=-1. if err>0 else 1.
                return np.r_[0., sign*plane/max(abs(plane))],0.,None
        return None

def main(a):
    prev=simplemenus();d=load(a.profile);ab=dirs(d);c=F(d['c']);g=F('4.69')
    src=build('inner',prev['inner']|readmenus('inner',[D4/'tangent_menu.json',D4/'polar_inner.json',D/'joint_support.json']),c,ab,g)
    for w in [(),(1,),(2,),(3,)]:
        for v in [1,2,3]:
            if not reduce(v,space(w)): continue
            for u in (0,*w):
                for kind in ('ucond','urevcond'):
                    register(src,(kind,w,v,(),u))
            if w:register(src,('anycyc',w,v,()))
    sp=Source(src,ab,c,g)
    mode=a.mode
    menu=prev[mode]|readmenus(mode,[D/'joint_support.json',D/'expand_outer.json',*a.menu])
    if mode=='kl':
        menu={(n[0].removeprefix('klself_'),*n[1:]) for n in menu if n[0]!='klplus'}
    s=build(mode,menu,c,ab,g,F('5.0455'),F('5.3747'),c)
    moves=[n for n,_,_,_ in s.brs if n[0] in ('cyc','anycyc','ucyc')]
    # Ensure all parent quantities used by the projection have coordinates.
    parts={n:transport(s.m,n) for n in moves}
    base=len(s.base)
    known={}
    for step in range(a.steps):
        for i,coef in list(known.items()):
            for n,pieces in parts.items():
                nm=('plane',i,n)
                if nm in s.seen:continue
                s.seen.add(nm)
                s.base.append((nm,lin((-coef[0],goal),(coef[0],pieces[0]),*zip(coef[1:],pieces[1:]))))
        p=StaticSolver(s,float(c),np.asarray(ab,float),float(g))
        val,_,sol=p.solve(s.m.primary())
        def ev(row):return sum(float(v)*sol.col_value[p.idx[k]] for k,v in row.items() if k in p.idx)
        importance=Counter()
        for n,wt in active(p,sol):
            if n[0] in ('cyc','ucyc','anycyc'):importance[n[:-1]]+=wt
            elif n[0]=='plane':importance[n[2]]+=wt
        best=[];fail=0
        for n in sorted(moves,key=lambda n:-importance[n])[:a.moves]:
            pieces=parts[n];vals=[ev(r) for r in pieces]
            z=sp.price(vals[1:],[all(k in p.idx for k in r) for r in pieces[1:]])
            if not z:
                fail+=1
                continue
            co,v,inn=z
            viol=(val-vals[0])*co[0]-float(co[1:]@np.array(vals[1:]))
            if viol>1.e-6:
                best.append((viol,co,n))
        best.sort(key=lambda t:-t[0])
        print(step,'outer objective',val,'cuts',len(known),'infeasible',fail,'violations',len(best),'max',best[0][:2] if best else None,flush=True)
        for v,co,n in best[:a.batch]:
            key=tuple(round(float(x),8) for x in co)
            if key not in known.values():known[len(known)]=key
        store(a.output,[list(t) for t in known.values()])
        if not best:break
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--profile',default=D/'joint_profile.json');p.add_argument('--mode',default='outer')
    p.add_argument('--menu',nargs='*',default=[]);p.add_argument('--steps',type=int,default=10)
    p.add_argument('--moves',type=int,default=18);p.add_argument('--batch',type=int,default=8)
    p.add_argument('--output',default='planes.json')
    main(p.parse_args())
