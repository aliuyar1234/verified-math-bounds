"""Price a full diagonal comparison inside each posterior, sharing polarized entropies and costs."""
from profile import *

def image(m,f):
    f=decode_f(f);w,v=f
    width=widths(f)
    if m.mode in ('gen','two','tworec'):width+=width%2
    copies=[shifted(f,j*width) for j in range(4)]
    def plus(k):
        subset=copies[:k]
        return flag(space(tuple(t for z,u in subset for t in z)),sum(u for z,u in subset))
    a,b=copies[:2]
    base=space(a[0]+b[0]); minus=flag(join(base,a[1]^b[1]),a[1])
    def Q(f):
        return m.R(f) if not m.kl and not m.ref else add(m.cost(f),m.h(f))
    pair=plus(2); triple=plus(3);four=plus(4)
    return (m.cost(f),diff(m.h(pair),m.h(f)),diff(m.h(triple),m.h(pair)),diff(m.h(four),m.h(triple)),diff(Q(pair),Q(f)),diff(Q(f),Q(minus)),m.distance(minus,shifted(minus,2*width)))

def diagonal(a):
    prev=simplemenus();d=load(a.profile);ab=dirs(d);c=F(d['c']);g=F('4.69')
    src=build('outer',prev['outer']|readmenus('outer',[D/'joint_support.json',D/'expand_outer.json']),c,ab,g)
    orig=image(src.m,((),1))[1:]
    import profile
    profile.anchors=lambda m:orig
    sp=Source(src,ab,c,g)
    mode=a.mode
    menu=prev[mode]|readmenus(mode,[D/'joint_support.json',D/'expand_outer.json',*a.menu])
    if mode=='kl':
        menu={(n[0].removeprefix('klself_'),*n[1:]) for n in menu if n[0]!='klplus'}
    s=build(mode,menu,c,ab,g,F('5.0455'),F('5.3747'),c)
    moves=list({n[1] for n,_,_ in s.invs if n[0]=='match' and 4*widths(n[1])<=245})
    pieces={f:image(s.m,f) for f in moves}
    known={}; activefs=set(); controls=[]
    for step in range(a.steps):
        for i,coef in known.items():
            for n,piece in pieces.items():
                nm=('plane',i,n)
                if nm in s.seen:continue
                s.seen.add(nm)
                s.base.append((nm,lin((-coef[0],goal),(coef[0],piece[0]),*zip(coef[1:],piece[1:]))))
        p=StaticSolver(s,float(c),np.asarray(ab,float),float(g))
        norm=s.m.primary() if mode!='inner' else lin((ab[a.direction][0],xx),(ab[a.direction][1],ss))
        val,_,sol=p.solve(norm)
        def ev(row):return sum(float(v)*sol.col_value[p.idx[k]] for k,v in row.items() if k in p.idx)
        importance=Counter()
        for n,wt in active(p,sol):
            if n[0] in ('match','tr_match','klself_match'):importance[n[1]]+=wt
            elif n[0]=='plane':importance[n[2]]+=wt
        best=[];fail=0
        for f in sorted(moves,key=lambda n:-importance[n])[:a.moves]:
            vals=[ev(r) for r in pieces[f]]
            z=sp.price(vals[1:],[all(k in p.idx for k in r) for r in pieces[f][1:]])
            if not z:
                fail+=1
                continue
            co,v,inn=z
            viol=(val-vals[0])*co[0]-float(co[1:]@np.array(vals[1:]))
            if viol>1.e-6:
                best.append((viol,co,f))
        best.sort(key=lambda t:-t[0])
        print(step,'objective',val,'cuts',len(known),'infeasible',fail,'violations',len(best),'max',best[0][:2] if best else None,flush=True)
        for v,co,f in best[:a.batch]:
            key=tuple(round(float(x),8) for x in co)
            if key not in known.values():known[len(known)]=key
        store(a.output,[list(t) for t in known.values()])
        if not best:break
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--profile',default=D/'joint_profile.json');p.add_argument('--mode',default='outer')
    p.add_argument('--menu',nargs='*',default=[]);p.add_argument('--steps',type=int,default=10)
    p.add_argument('--moves',type=int,default=40);p.add_argument('--batch',type=int,default=8)
    p.add_argument('--direction',type=int,default=61);p.add_argument('--output',default='diagonal_planes.json')
    diagonal(p.parse_args())
