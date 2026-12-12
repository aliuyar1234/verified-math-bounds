"""Supply proof terms for each selected fixed-order source, keyed by semantic names.
Instructions only select existing theorems, arguments, and binder indices."""
import sys,zlib,inspect,itertools
from pathlib import Path
src=Path(sys.argv[1])
sys.path.insert(0,str(src))
sys.dont_write_bytecode=True
import r2_sources as rs, r2_rejected as rj, verify_r2 as vr
root=Path(__file__).resolve().parents[1]
def color(c):return 'Y' if c==1 else 'N'
def app(name,*args):
    return [name]+[str(i) for i in args]
def prep(name):
    k=name=='K10'
    f=root/'ES7/Data'/(name+'.bin')
    n,_,ret,_=vr.prefix(zlib.decompress((root.parent/('r2_'+name+'.rup.z')).read_bytes()))
    b=memoryview(f.read_bytes()).cast('I')
    assert b[0]==n
    offset=2
    selected=set(ret)
    instructions=[]
    atoms={}
    def atom(idx,key):
        head,*args=key
        key={'turn':'T','incoming':'I','outgoing':'O','ends':'E','four':'A','five':'B','six':'C','true':'yes'}[head]
        if key in ['I','O','E','A']:args[0]=color(args[0])
        if key in ['I','O']:args[-1]-=1
        atoms[idx]=app(key,*args)
    def keep(id,row):
        nonlocal offset
        if id not in selected:return
        lits=sorted(set(row),key=abs)
        assert [len(lits)]+[2*abs(i)+(i<0) for i in lits]==list(b[offset:offset+len(lits)+1])
        offset+=len(lits)+1
        line=sys._getframe(3).f_lineno
        d=sys._getframe(3).f_locals
        i,j,l,r,c=(d.get(t) for t in ['i','j','l','r','c'])
        h=d.get('k')
        def arg(lit):
            return '@'+str(len(lits)-1-lits.index(-lit))
        def find(prop):
            for lit in lits:
                if atoms[abs(lit)]==prop:return lit
            raise ValueError((prop,lits))
        def count(n):return str(n)
        def output(t,p):
            if t:
                a=arg(-t)
                p=(p+[a,'*']) if t<0 else ([a]+p+['*'])
            instructions.append(' '.join(p))
        def rank(P,c,i,j,r):
            if r==0:return app('base'+P,color(c),i,j)
            return [arg(abs(find(app(P,color(c),i,j,r))))]
        a=color(c)
        if line in (26,29):
            output(lits[0],['triple']+atoms[lits[0]][1:]+['!'])
        elif line in (41,43,44,46,49):
            p=app({41:'core',43:'cap',44:'ext',46:'spec',49:'high'}[line],i,j)+['!']
            output(lits[0],p)
        elif line==37:
            P=atoms[abs(lits[0])][0]
            p=app('down'+P,a,i,j,r-2)+rank(P,c,i,j,r-1)+['*']
            output(find(app(P,a,i,j,r-2)),p)
        elif line==39:
            s=d['limit']-r
            p=app('limit',a,i,j,r-1,s)+['!']+rank('I',c,i,j,r-1)+['*']+rank('O',c,i,j,s)+['*']
            output(None,p)
        elif line in range(56,63):
            key={56:'growI',57:'growO',59:'raiseI',60:'lowerI',61:'raiseO',62:'lowerO'}[line]
            P=key[-1]
            x,y,z,t={56:(i,j,j,h),57:(j,h,i,j),59:(i,j,i,h),60:(i,h,i,j),61:(j,h,i,h),62:(i,h,j,h)}[line]
            u=d['turn']*c*(-1 if line in [60,62] else 1)
            p=app(key,a,i,j,h,r-1)+['!',arg(u),'*']+rank(P,c,x,y,r-1)+['*']
            dest=r if line<=57 else r-1
            if dest==d['limit']-1:
                if P=='I':
                    p=app('limit',a,z,t,dest,0)+['!']+p+['*']+app('baseO',a,z,t)+['*']
                else:
                    p=app('limit',a,z,t,0,dest)+['!']+app('baseI',a,z,t)+['*']+p+['*']
                output(None,p)
            else:output(find(app(P,a,z,t,dest)),p)
        elif line==63:
            output(d['turn'],app('chord',i,j,h)+['!',arg(abs(find(app('C',i,h)))),'*'])
        elif line in (68,69):
            v=1 if line==68 else -1
            packet=d['packet']
            seq=[u for u in packet if u in list(map(abs,lits))]
            ix=list(itertools.combinations(packet,3)).index(tuple(seq))
            output(seq[1]*v,app('packet'+str(ix),color(v),i,j,h,l)+['!',arg(v*seq[0]),'*',arg(v*seq[2]),'*'])
        elif line in [72,73,74,75,76]:
            key={72:'ends',73:'four',74:'polygon',75:'five',76:'six'}[line]
            args=([a] if line<=74 else [])+[i,j,h,l]
            p=app(key,*args)+['!']
            if line<=73: p += [arg(d['u']*c),'*']
            else:
                p += [arg(abs(find(app('A',a if line==74 else 'Y',i,j,h) if line<76 else app('B',i,j,h)))),'*']
            p += [arg(d['x']*(c if line<=74 else 1)),'*']
            if line==74:
                p+=[arg(abs(find(app('E',color(-c),i,l)))),'*']
                output(None,p)
            else:output(next(x for x in lits if x>0 and atoms[x][0] in ('A','E','B','C')),p)
        else: raise ValueError((line,lits))
    dims=rj.high_points(10 if k else 12,2 if k else 1,k,keep,atom,gap=int(k))
    assert dims[0]==len(atoms)
    assert len(instructions)==n
    rows=[' '.join(atoms[i]) for i in range(1,len(atoms)+1)]
    f.with_suffix('.terms').write_text('\n'.join(rows)+'\n--\n'+'\n'.join(instructions)+'\n')
    print(name,len(rows),len(instructions))
for n in ('H12','K10'):prep(n)
