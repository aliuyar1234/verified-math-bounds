"""Rank every positive weighted Fano orbit by an eliminated top-entropy bound at a live LP optimum."""
from base import *
from weighted3 import orbits,burnside
from r3_columns import price_cols
from polar import parity

def mat(counts):
    columns=[i+1 for i,n in enumerate(counts) for _ in range(n)]
    return space(tuple(sum(1<<j for j,t in enumerate(columns) if t>>k&1)
                       for k in range(len(counts).bit_length())))

def main():
    d=load(D/'short5_profile.json');ab=dirs(d);c=F(d['c']);g=F(d['general_trial'])
    menu=simplemenus()['outer']|readmenus('outer',[D/'short5_support.json',D/'channel_outer.json',D/'grow_outer.json'])
    s=build('outer',menu,c,ab,g);p=StaticSolver(s,float(c),np.asarray(ab,float),float(g));obj,_,sol=p.solve(s.m.primary())
    def evaluate(row):
        return sum(float(v)*sol.col_value[p.idx[k]] for k,v in row.items()) if all(k in p.idx for k in row) else None
    L=np.zeros(37);known=np.zeros(37,dtype=bool)
    for k in range(1,37):
        val=evaluate(s.m.H(((1<<k)-1,)))
        if val is not None:L[k]=val;known[k]=True
    # The unpriced line values have interval [0,(k-1)D] by entropy gain monotonicity.
    top=np.where(known,L,np.arange(37)-1);low=np.where(known,L,0.)
    # Rank-two parallel classes indexed by sorted positive triples.
    upper=np.zeros((37,37,37));lower=np.zeros_like(upper)
    for i in range(1,35):
        for j in range(i,36-i):
            for k in range(j,37-i-j):
                val=evaluate(s.m.H(mat([i,j,k])))
                lb=max(low[i]+low[j],low[j]+low[k],low[i]+low[k])
                ub=min(top[i+j]+top[j+k],top[i+j]+top[i+k],top[j+k]+top[i+k])
                for a,b,h in set(__import__('itertools').permutations((i,j,k))):
                    upper[a,b,h]=ub if val is None else val;lower[a,b,h]=lb if val is None else val
    mult=np.array(list(orbits(36)),dtype=int);assert len(mult)==burnside(36)==60194
    Y=np.column_stack([mult[:,[i-1 for i in range(1,8) if (i&a).bit_count()%2]].sum(axis=1) for a in range(1,8)])
    up=[];lb=np.zeros(len(Y))
    for a in range(1,8):
        pairs=[(i,i^a) for i in range(1,8) if 0<i<i^a]
        cells=[mult[:,u-1]+mult[:,v-1] for u,v in pairs];up.append(upper[tuple(cells)])
        line=[i for i in range(1,8) if not (a&i).bit_count()%2]
        rest=[i for i in range(1,8) if i not in line]
        lb=np.maximum(lb,lower[tuple(mult[:,i-1] for i in line)]+low[mult[:,np.array(rest)-1]].max(axis=1))
    score=np.full(len(Y),np.inf);up=np.asarray(up);points=np.array(ab,float)
    for k0 in range(1,8):
        planes=[a for a in range(1,8) if not (a&k0).bit_count()%2]
        for j in planes:
            o,q=[a for a in planes if a!=j]
            x=up[o-1]+up[q-1]-lb-low[Y[:,k0-1]]
            y=2*up[j-1]+up[o-1]+up[q-1]-2*lb-2*low[Y[:,k0-1]]
            rep=[a for a in range(1,8) if (j&a).bit_count()%2]
            cost=2*top[Y[:,np.array(rep)-1]].min(axis=1)+up[j-1]-lb
            for A,B in points[::3]:score=np.minimum(score,A*x+B*y+cost)
    sel=np.argsort(score,kind='stable')[:64];print('priced',len(score),'relaxed min',score[sel[0]],'point',obj,flush=True)
    for i in sel:
        v=tuple(map(int,mult[i]));kernels(s,v);w=mat(v);price_cols(s,w,False)
        for a in range(1,8):
            cells=[j for j in range(1,8) if not (a&j).bit_count()%2]
            keep=sum(1<<j for j,t in enumerate([i+1 for i,n in enumerate(v) for _ in range(n)]) if t in cells)
            for mask in (keep,supp(w)^keep):s.push(('minor',w,mask))
    sub=ab[::2];p=StaticSolver(s,float(c),np.asarray(sub,float),float(g));val,_,sl=p.solve(s.m.primary())
    print('full constrained solve',val,'active',len(geoms(p,sl)),flush=True);store('fano.json',{'outer':sorted(geoms(p,sl),key=repr)})
if __name__=='__main__':main()
