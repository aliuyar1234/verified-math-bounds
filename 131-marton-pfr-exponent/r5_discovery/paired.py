"""Price independent reflection of each pair in a symmetrized cyclic experiment."""
from base import *
from r3_search import SMALL
from itertools import product as iprod

def main():
    d=load(D/'coupled_profile.json');ab=dirs(d);c=F(d['c']);g=F('4.65')
    names=simplemenus()['inner']|readmenus('inner',[D/'joint_support.json',D/'minor_inner.json',D/'shared0.json'])
    s=build('inner',names,c,ab,g)
    s.paired_diagram()
    # Enumerate two coupled pair planes and all three-pair scalar quotients with local labels.
    for pattern in ((1,1,1),(1,1,2),(1,2,2),(2,2,2),(1,2,3),(2,3,3)):
        for labels in [(),(0,),(1,),(0,1),(0,2),(0,1,2)]:
            W=tuple(((2 if pattern[i]==1 else 1)<<(2*i)) for i in labels)
            def lv(v):return sum(pattern[i]<<(2*i) for i in indices(v))
            def lift(w):return space(W+tuple(lv(v) for v in w))
            for t in SMALL:
                pls=list(hyperplanes(t))
                for (u,_),(z,_) in combinations(pls,2):s.push(('psub',lift(u),lift(z)))
                for w,v in pls:
                    ww=lift(w);vv=lv(v)
                    for sub,b in hyperplanes(w):
                        kk=lift(sub);s.branch(('pcyc',ww,vv,kk))
                        for shift in (0,b):
                            for tag in ('pcond','prevcond'):s.push((tag,ww,vv,kk,lv(shift)))
                    if (supp(ww)|vv).bit_length()<=4:s.inverse(('pmatch',(ww,vv)))
    sub=ab[::2];p=StaticSolver(s,float(c),np.asarray(sub,float),float(g));keep=set()
    for i in (32,38,28,40,19,45,10,1):
        val,_,sol=p.solve(lin((ab[i][0],xx),(ab[i][1],ss)));keep|=geoms(p,sol)
        print(i,val,len(keep),sum(n[0].startswith('p') for n in keep),flush=True);store('paired.json',{'inner':sorted(keep,key=repr)})
if __name__=='__main__':main()
