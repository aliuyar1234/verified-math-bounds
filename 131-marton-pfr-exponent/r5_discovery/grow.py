"""Grow one parallel or series class of an active marked comparison at a time."""
from expand import *
from minors import extract
from itertools import combinations
def main(a):
    prev=simplemenus();mode=a.mode
    pf=load(D/'joint_profile.json');ab=dirs(pf);c=F('4.19');g=F('4.68') if mode=='kl' else c+1
    menu=prev[mode]|readmenus(mode,[D/'joint_support.json',D/'expand_outer.json',*a.menu])
    if mode=='kl':menu={(n[0].removeprefix('klself_'),*n[1:]) for n in menu if n[0]!='klplus'}
    strategies=[parity(k) for k in (2,3,5,8,13,21,32)]+[star(k) for k in (2,3,5,8,13,21,32)]
    weights=Counter(); source=load(R/'r4_weights.json')
    for e in source['identities']:
        if e['id'] not in (('outer','branch61','branch74') if mode=='inner' else ('outer','klstep18')):continue
        for n,i in e['weights']:
            n=freeze(n);n=n[:-1] if n[0] in BRANCH else n
            n=(n[0].removeprefix('klself_'),*n[1:])
            if n[0]=='klupper':n=('direct',*n[1:])
            weights[n]+=float(F(int(i),int(e['weight_denominator'])))
    s=build(mode,menu,c,ab,g)
    ordered=[n for n,_ in weights.most_common() if n[0] in ('column_gain','minor') or geometry(n)]
    for it,n in enumerate(ordered[a.start:a.start+a.rows]):
        kind=n[0];mask=(supp(n[1]) if kind in ('column_gain','minor') else geometry(n));axis=tuple(indices(mask));length=len(axis)
        if length<2:continue
        # Exact-equivalent sites with identical column or dual-column signatures are enough.
        sites=list(range(length))
        if length>10:sites=sorted(set([0,1,2,3,length//3,length//2,length-2,length-1]))
        for j in sites:
            for leaf in strategies[:a.depth]+strategies[7:7+a.depth]:
                seq=[((),1)]*length;seq[j]=leaf
                if length+widths(leaf)-1>a.width:continue
                if kind in ('column_gain','minor'):
                    if kind=='column_gain' and axis[j]==n[4]:continue
                    fake=('sub',n[1],()); top=transform(fake,axis,seq)
                    if top is None:continue
                    w=top[1]
                    off=0;bitmap={}
                    for ix,f in zip(axis,seq):
                        bitmap[ix]=((1<<widths(f))-1)<<off;off+=widths(f)
                    if kind=='minor':out=('minor',w,sum(bitmap[k] for k in indices(n[2]))&supp(w))
                    else:
                        pbit=bitmap[n[4]]
                        assert pbit.bit_count()==1
                        if not pbit&supp(w):continue
                        out=('column_gain',w,n[2],sum(bitmap[k] for k in indices(n[3]))&supp(w),pbit.bit_length()-1)
                        # The coefficient-type test is cheap on the sparse restricted spaces.
                        try: s.push(out)
                        except AssertionError: pass
                        continue
                else:
                    out=transform(n,axis,seq)
                if out is None:continue
                if mode=='kl' and out[0]=='direct':
                    out=('klupper',*out[1:]);f=out[1];sh=f[1]^out[2]
                    for i in list(indices(out[2]))[:3]:register(s,('klflag',f,f[0],i,sh))
                register(s,out)
        if it%40==0:print(it,len(s.base),len(s.invs),len(s.brs),flush=True)
    print('geoms',len(s.base),len(s.invs),len(s.brs),flush=True)
    sub=[ab[j] for j in [0,5,10,16,19,23,25,28,32,39,40,44,47,50,53,55,59,61,64,67,70,74,77,80,81]]
    p=StaticSolver(s,float(c),np.asarray(sub,float),float(g));keep=set()
    for i in ([None] if mode!='inner' else [61,74,50,40,32,10,67,81]):
        norm=s.m.primary() if i is None else lin((ab[i][0],xx),(ab[i][1],ss))
        val,_,sol=p.solve(norm);keep|=geoms(p,sol)
        print(i,val,len(keep),flush=True);store(a.output,{mode:sorted(keep,key=repr)})
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--mode',default='outer');p.add_argument('--start',type=int,default=0);p.add_argument('--rows',type=int,default=300)
    p.add_argument('--depth',type=int,default=4);p.add_argument('--width',type=int,default=51)
    p.add_argument('--menu',nargs='*',default=[]);p.add_argument('--output',required=True)
    main(p.parse_args())
