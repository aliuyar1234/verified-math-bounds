"""Close important Blackwell comparisons under independent sum and posterior observations."""
from minors import *
from polar import parity,star
def main(a):
    prev=simplemenus();mode=a.mode;pf=load(D/'coupled_profile.json');ab=dirs(pf);c=F('4.06');g=F('4.60')
    menu=prev[mode]|readmenus(mode,[D/f'minor_{mode}.json',D/'joint_support.json',*a.menu])
    if mode=='kl':menu={(n[0].removeprefix('klself_'),*n[1:]) for n in menu if n[0]!='klplus'}
    s=build(mode,menu,c,ab,g,F('5.00'),F('5.31'),c)
    d=load(R/'r4_weights.json');prices=Counter();flagweights=Counter();reps={}
    for e in d['identities']:
        if e['id'] not in ('branch61','branch74','outer','klstep18','symstep16','twostep16','genstep12') or e['mode']!=mode:continue
        for n,i in e['weights']:
            n=freeze(n);wt=float(F(int(i),int(e['weight_denominator'])))
            for f in extract(n):
                f=flag(*f)
                if mode not in ('gen','tworec','two'):f=compress(f)
                key=code_key(space(tuple(t<<1 for t in f[0])+((f[1]<<1|1),)),s.m.special)
                reps[key]=f;flagweights[key]+=wt
            if n[0]=='qbound':n=(n[2],*n[3:])
            n=(n[0].removeprefix('tr_'),*n[1:])
            if n[0] in ('cond','revcond'):prices[n[1:]]+=wt
            if n[0] in ('conv','revconv'):
                f,h=map(decode_f,n[1:]);coarse=space(f[0]+h[0]);v=f[1]^h[1];fine=join(coarse,h[1]);prices[(fine,v,coarse,0)]+=wt
            if n[0]=='cyc':
                w,v,k,j=n[1:];b=next(t for t in w if reduce(t,k))
                for sh in (0,b): prices[(w,v,k,sh)]+=wt/2
    for n in menu:
        if n[0]=='qbound':n=(n[2],*n[3:])
        n=(n[0].removeprefix('tr_'),*n[1:])
        if n[0] in ('cond','revcond'):prices[n[1:]]+=.000001
    atoms=[parity(1),parity(2),star(2),parity(3),star(3),parity(4),star(4),((3,),5),((6,10),3),((15,),3)]
    fs=list(dict.fromkeys([*atoms,*[reps[k] for k,n in flagweights.most_common(a.flags)]]))
    tw=mode=='tworec';sym=mode=='symrec'
    def reg(n):
        if n[0].startswith(('q','tr_')):
            r=s.m.row(n,c,ab,g);k=('fixed',tuple(sorted(r.items())))
            if r and k not in s.seen:s.seen.add(k);s.base.append((n,r))
        else:register(s,n)
    def cond(w,v,k,sh):
        for t in ('cond','revcond'):
            if sym:reg(('tr_'+t,w,v,k,sh))
            elif tw:
                for kind in ('X','Y'):reg(('qbound',kind,t,w,v,k,sh))
            else:reg((t,w,v,k,sh))
    def state(w,v):
        f=flag(w,v);reg(('match',f,f))
        if sym:reg(('tr_match',f,f))
        if tw:reg(('qmatch',f))
    for j,((w,v,k,sh),wt) in enumerate(prices.most_common(a.chains)):
        off=(supp(w)|v|sh).bit_length();off+=off%2 if mode in ('gen','tworec') else 0
        for f in fs:
            if widths(f)+off>90:continue
            noise=shifted(f,off);z,u=noise;W=space(w+z);K=space(k+z);out=v^sh
            reg(('channel_loss',w,v,k,sh,noise))
            cond(W,v^u,K,sh);state(W,v^u);state(K,out^u)
            Z=join(W,out^u);L=join(K,out^u)
            cond(Z,out,L,0);state(Z,out);state(L,out)
            if reduce(out,W):
                reg(('cyc',Z,out,W))
            if reduce(out,K):reg(('cyc',L,out,K))
            for coarse,fine,y in ((W,Z,out),(K,L,out)):
                cond(fine,y,coarse,0)
        if j%60==0:print(j,len(s.base),len(s.invs),len(s.brs),flush=True)
    print('geoms',len(s.base),len(s.invs),len(s.brs),flush=True)
    sub=[ab[j] for j in [0,5,10,14,18,21,24,28,30,32,34,36,38,39,41,43,46,47]]
    p=StaticSolver(s,float(c),np.asarray(sub,float),float(g));keep=set()
    for i in ([None] if mode!='inner' else [30,39,20,45,12,35,3]):
        norm=s.m.primary() if i is None else lin((ab[i][0],xx),(ab[i][1],ss))
        v,_,sol=p.solve(norm);keep|=geoms(p,sol)
        print(i,v,len(keep),Counter(n[0] for n in keep if n[0]=='channel_loss'),flush=True)
        store(a.output,{mode:sorted(keep,key=repr)})
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--mode',default='outer');p.add_argument('--flags',type=int,default=10);p.add_argument('--chains',type=int,default=130)
    p.add_argument('--menu',nargs='*',default=[]);p.add_argument('--output',required=True)
    main(p.parse_args())
