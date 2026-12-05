"""Couple high-multiplier flags by partially identifying their independent input positions."""
from minors import *
from random import Random
from itertools import permutations
def run(a):
    prev=simplemenus();mode=a.mode;d=load(D/'coupled_profile.json');ab=dirs(d);c=F('4.055');g=F('4.59');one=F('4.95');two=F('5.28')
    menu=prev[mode]|readmenus(mode,[D/f'minor_{mode}.json',D/f'channel_{mode}.json',D/f'distance_{mode}.json',*a.menu])
    if mode=='kl':menu={(n[0].removeprefix('klself_'),*n[1:]) for n in menu if n[0]!='klplus'}
    s=build(mode,menu,c,ab,g,one,two,c);probe=StaticSolver(s,float(c),np.asarray(ab,float),float(g))
    flags={};weights=Counter()
    for j in ([30,39,20] if mode=='inner' else [None]):
        _,_,sol=probe.solve(s.m.primary() if j is None else lin((ab[j][0],xx),(ab[j][1],ss)))
        for n,z in active(probe,sol):
            for f in extract(n):
                f=flag(*f)
                if mode not in ('gen','tworec','two'):f=compress(f)
                key=code_key(space(tuple(t<<1 for t in f[0])+((f[1]<<1|1),)),s.m.special)
                flags[key]=f;weights[key]+=z
    fs=[flags[k] for k,n in weights.most_common(a.flags)]
    tw=mode=='tworec';sym=mode=='symrec';typed=tw or mode=='gen'
    def reg(n):
        if n[0].startswith(('q','tr_')):
            r=s.m.row(n,c,ab,g);k=('fixed',tuple(sorted(r.items())))
            if r and k not in s.seen:s.seen.add(k);s.base.append((n,r))
        else:register(s,n)
    def elementary(t,*args):
        if sym:reg(('tr_'+t,*args))
        elif tw:
            for kind in ('X','Y'):reg(('qbound',kind,t,*args))
        else:reg((t,*args))
    rng=Random(1315)
    for i,f in enumerate(fs):
        w,v=f;axis=tuple(indices(supp(w)|v));width=widths(f);width+=width%2 if typed else 0
        for other in fs[:a.partners]:
            z,u=other;bx=tuple(indices(supp(z)|u))
            for k in range(a.samples):
                mapping={};used=set()
                for kind in ([0,1] if typed else [0]):
                    A=[j for j in axis if not typed or j%2==kind];B=[j for j in bx if not typed or j%2==kind]
                    if k>=4:rng.shuffle(A);rng.shuffle(B)
                    elif k%4==1:A.reverse()
                    elif k%4==2:B.reverse()
                    count=min(len(A),len(B))
                    if k>=4 and count>1:count=rng.randrange(1,count+1)
                    for x,y in zip(B[:count],A[:count]):mapping[x]=y
                    for x in B[count:]:mapping[x]=width+x
                def lift(vector):return sum(1<<mapping[j] for j in indices(vector))
                h=flag(space(tuple(map(lift,z))),lift(u));zz,uu=h
                common=space(w+zz+(v^uu,))
                if not reduce(uu,common):continue
                for a0,b0 in ((f,h),(h,f)):elementary('bridge',a0,b0)
                for W,x in ((w,v),(zz,uu)):
                    for t in ('cond','revcond'):elementary(t,common,x,W,0)
                    if len(common)==len(W)+1:
                        reg(('cyc',common,x,W))
                        if sym or tw:reg(('proxycyc',common,x,W))
                s.push(('sub',join(w,v),join(zz,uu)))
        if i%10==0:print(i,len(s.base),len(s.brs),flush=True)
    print('geoms',len(s.base),len(s.invs),len(s.brs),flush=True)
    sub=[ab[j] for j in [0,5,10,14,18,21,24,28,30,32,34,36,38,39,41,43,46,47]]
    p=StaticSolver(s,float(c),np.asarray(sub,float),float(g));keep=set()
    for i in ([None] if mode!='inner' else [30,39,20,45,12,35,3]):
        norm=s.m.primary() if i is None else lin((ab[i][0],xx),(ab[i][1],ss))
        v,_,sol=p.solve(norm);keep|=geoms(p,sol);print(i,v,len(keep),flush=True);store(a.output,{mode:sorted(keep,key=repr)})
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--mode',default='outer');p.add_argument('--flags',type=int,default=45);p.add_argument('--partners',type=int,default=14)
    p.add_argument('--samples',type=int,default=12);p.add_argument('--menu',nargs='*',default=[]);p.add_argument('--output',required=True)
    run(p.parse_args())
