"""Price colored diagrams and intermediate reference ensembles on active flags."""
from minors import *
from typed import renamed
from itertools import product as iprod

def main(a):
    prev=simplemenus();mode=a.mode;tw=mode=='tworec';sym=mode=='symrec'
    d=load(a.profile);ab=dirs(d);c=F(d['c']);g=F('4.65712')
    menu=prev[mode]|readmenus(mode,[D/f'minor_{mode}.json',*a.menu]);base=set(menu)
    pool=prev['outer']|prev['kl']|prev['inner']|readmenus('outer',[D/'minor_outer.json',D/'expand_outer.json',D/'joint_support.json'])
    s=build(mode,menu,c,ab,g,F(a.one),F(a.two),c)
    def reg(n):
        if n[0].startswith(('q','tr_','proxymatch')):
            r=s.m.row(n,c,ab,g);k=('fixed',tuple(sorted(r.items())))
            if r and k not in s.seen:s.seen.add(k);s.base.append((n,r))
        else:register(s,n)
    for it,n in enumerate(sorted(pool,key=repr)):
        n=(n[0].removeprefix('klself_'),*n[1:]);t=n[0]
        if t not in ('match','mix','conv','revconv','bridge','general','sub','minor','column_gain','cyc','cond','revcond','klflag','klupper','direct','klpos'):continue
        pats=[lambda j:0,lambda j:j%2,lambda j:(j//2)%2,lambda j:(j//3)%2,lambda j:j==0,lambda j:j<2,lambda j:j%3==0,lambda j:j%4==0,lambda j:j<3]
        if not tw and mode!='gen':pats=[None]
        elif a.exhaust:
            mask=geometry(n) if t not in ('minor','column_gain','klflag','klupper','klpos') else (supp(n[1]) if t in ('minor','column_gain') else supp(n[1][0])|n[1][1]|(supp(n[2]) if t=='klflag' else 0))
            ax=tuple(indices(mask))
            if 1<len(ax)<=a.exhaust:
                pats+=[lambda j,z=z:((z>>j)&1) for zz in range(1,1<<len(ax)-1) for z in [sum(1<<j for i,j in enumerate(ax) if zz>>i&1)]]
        for pat in pats:
            z=renamed(n,pat) if pat else n
            if z is None:continue
            if t in ('match','mix','cyc','general','sub','minor','column_gain'):
                reg(z)
                if t=='cyc' and mode!='gen':reg(('proxycyc',*z[1:]))
            if mode=='gen':
                if t in ('cond','revcond','conv','revconv','bridge','direct'):reg(z)
                continue
            if t in ('cond','revcond','conv','revconv','bridge','klflag','klpos'):
                if sym:reg(('tr_'+t,*z[1:]))
                else:
                    for kind in (('XY'[z[3]%2],) if t=='klflag' else ('X','Y')):reg(('qbound',kind,*z))
            if sym and t in ('match','mix','general'):reg(('tr_'+t,*z[1:]))
            if tw and t=='match':reg(('qmatch',z[1]))
    print('coloring',len(s.base),len(s.invs),len(s.brs),flush=True)
    if mode!='gen':
        flagset={}
        for n in base:
            for f in extract(n):
                f=flag(*f)
                if widths(f)>50:continue
                k=code_key(space(tuple(t<<1 for t in f[0])+((f[1]<<1|1),)),s.m.special)
                flagset.setdefault(k,f)
        fs=sorted(flagset.values(),key=lambda z:(widths(z),z))
        print('flags',len(fs),flush=True)
        for f in fs:
            off=widths(f);off+=off%2 if tw else 0
            reg(('proxymatch',f))
            for h in fs[:a.partners]:
                other=shifted(h,off)
                for k in ('X','Y') if tw else ('X',):reg(('proxycap',k,f,h))
                if tw:
                    for kind in ('X','Y'):reg(('qpair',f,other,kind))
                    for p in (F(1,3),F(1,2),F(2,3)):
                        for alpha in (max(0,2*p-1),min(1,2*p)):
                            reg(('qcouple',f,other,str(p),str(alpha)))
                else:
                    reg(('tr_general',f,other))
                    for p in ('1/3','1/2','2/3'):reg(('tr_mix',f,other,p))
        print('references',len(s.base),len(s.invs),len(s.brs),flush=True)
    sub=[ab[j] for j in [0,5,10,16,19,23,25,28,32,39,40,44,47,50,53,55,59,61,64,67,70,74,77,80,81]]
    p=StaticSolver(s,float(c),np.asarray(sub,float),float(g))
    v,_,sol=p.solve(s.m.primary());keep=geoms(p,sol)
    print(mode,v,len(keep),flush=True);store(a.output,{mode:sorted(keep,key=repr)})
if __name__=='__main__':
    from expand import geometry
    a=argparse.ArgumentParser()
    a.add_argument('--mode',default='tworec');a.add_argument('--exhaust',type=int,default=5)
    a.add_argument('--profile',default=D/'joint_profile.json');a.add_argument('--one',default='5.03');a.add_argument('--two',default='5.345')
    a.add_argument('--partners',type=int,default=18);a.add_argument('--menu',nargs='*',default=[]);a.add_argument('--output',required=True)
    main(a.parse_args())
