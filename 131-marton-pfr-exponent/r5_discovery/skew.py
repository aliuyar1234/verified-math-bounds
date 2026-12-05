"""Price asymmetric cyclic envelopes without identifying the two endpoint marginals."""
from base import *
from functools import lru_cache
from itertools import product as iprod
yy={-4:1}
class Skew(Diagram):
    @lru_cache(maxsize=60000)
    def U(self,w):
        w=space(w);p=space(tuple(v>>1 for v in w))
        if not w:return {}
        if 1 in w:return add(diff(ss,xx),self.H(p))
        if len(w)==1 and (w[0]>>1).bit_count()==1:return diff(ss,yy) if w[0]&1 else yy
        return self.var(('raw_u',code_key(w,self.special)))
    @lru_cache(maxsize=60000)
    def RU(self,w,v):
        w=space(w);v=reduce(v,w);assert v
        if 1 in w:return self.R((space(tuple(t>>1 for t in w)),v>>1))
        enc=space(tuple(t<<1 for t in w)+((v<<1|1),))
        return self.var(('raw_ru',code_key(enc,('out',)+self.special)))
    def row(self,n,c,ab,g=None):
        if n[0]=='skroot':return lin((ab[n[1]][0],xx),(ab[n[1]][1],ss),(-1,goal))
        if n[0]=='skrot':
            aa,bb=ab[n[2]]
            return lin((1+bb,xx),(bb,yy if n[1] else diff(ss,yy)),(1+aa,diff(ss,yy) if n[1] else yy),(-1,goal))
        if n[0]=='skpos':return yy if n[1] else diff(ss,yy)
        assert n[0] not in ('uminfo','pcyc','pconv','pmatch','psub','pmix','pcond','prevcond','prevconv')
        return super().row(n,c,ab,g)

def fliprow(n,mask):
    t,*args=n
    def V(v):return v^(((v>>1)&mask).bit_count()%2)
    def W(w):return space(tuple(map(V,w)))
    if t in ('usub',):return (t,*map(W,args))
    if t in ('usub_multi',):return t,tuple(map(W,args[0]))
    if t=='reflect':return t,W(args[0]),tuple(map(W,args[1]))
    if t in ('ucond','urevcond'):return t,W(args[0]),V(args[1]),W(args[2]),V(args[3])
    if t in ('anycyc','ucyc'):return t,W(args[0]),V(args[1]),W(args[2])
    if t=='drop':return t,W(args[0])
    return n

def run(a):
    d=load(D/'short5_profile.json');ab=dirs(d);c=F(d['c']);g=F(d['general_trial'])
    menu=simplemenus()['inner']|readmenus('inner',[D/'short5_support.json',D/'shared0.json',D/'overlap_inner.json',D/'channel_inner.json'])
    s=old.Search.empty('inner');s.m=Skew('inner')
    for n in menu:
        if n[0] in ('uminfo','uinfo') or n[0].startswith('p') and n[0]!='pos':continue
        for mask in [0,-1,1,2,3,7,15,0x55555555555555]:
            new=fliprow(n,mask);register(s,new)
            if new==n and n[0] not in ('ucyc','anycyc','reflect','usub','usub_multi','ucond','urevcond','drop'):break
    for j in range(len(ab)):
        for n in [('skroot',j),('skrot',0,j),('skrot',1,j)]:
            s.base.append((n,s.m.row(n,c,ab,g)))
    for i in [0,1]:s.push(('skpos',i))
    p=StaticSolver(s,float(c),np.asarray(ab,float),float(g));A=p.h;anchor=[xx,yy,diff(ss,yy)]
    for row in anchor:A.addRow(0,0,len(row),np.array([p.idx[k] for k in row],np.int32),np.array(list(row.values()),float))
    pool=[];used=set()
    for x in [.005,.03,.10,.2,.3,.4,.5,.65,.8,.9,.98]:
        for frac in [0,.03,.12,.30,.5]:
            y=frac*(1-x);z=1-x-y
            for i,num in enumerate([x,y,z]):A.changeRowBounds(len(p.active)+i,num,num)
            A.run();assert A.getModelStatus()==highspy.HighsModelStatus.kOptimal
            sol=A.getSolution();row=list(sol.row_dual[-3:]);val=A.getObjectiveValue()
            oldval=min(float(aa)*x+float(bb)*(1-x) for aa,bb in ab)
            pool.append(row)
            for i,v in enumerate(sol.row_dual[:-3]):
                if v< -1e-10:
                    n=p.rows[p.active[i]][0];used.add(n[:-1] if n[0] in BRANCH else n)
            print(x,frac,'gain',oldval-val,'plane',row,flush=True)
        store('skew_planes.json',pool);store('skew_support.json',{'skew':sorted(used,key=repr)})
if __name__=='__main__':run(None)
