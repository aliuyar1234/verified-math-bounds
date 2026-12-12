"""Generate typed proof instructions for the retained terminal clauses.
All case splits, aliases and implications are rechecked in Lean."""
from pathlib import Path
import zlib,sys,itertools
sys.dont_write_bytecode=True
sys.path.insert(0,sys.argv[1])
import verify_r2 as vr, r2_sources as rs
root=Path(__file__).resolve().parents[1]
n,_,ret,_=vr.prefix(zlib.decompress((root.parent/'r2_T24.rup.z').read_bytes()))
b=memoryview((root/'ES7/Data/T24.bin').read_bytes()).cast('I')
assert b[0]==n
off=2
selected=set(ret)
instructions=[]
atoms={}
def app(*xs):
    return ' '.join(map(str,xs))
def mp(p,*args):
    return p+''.join(' '+a+' *' for a in args)
def color(c):return 'Y' if c==1 else 'N'
def atom(idx,key):
    head,*args=key
    tag={'true':'yes','occupied':'used','count':'count','before':'earlier','live':'live',
        'chronological cup':'T','last':'lastAt','incoming':'I','outgoing':'O','label':'label',
        'predecessor':'pred','four':'A','ends':'E'}[head]
    if tag=='count':args=[args[1]+1,args[2]]
    if tag in ('I','O','pred','A','E'):args[0]=color(args[0])
    if tag in ('I','O','pred','label'):args[-1]-=1
    if tag=='label':args[-2]-=1
    atoms[idx]=app(tag,*args)
def keep(id,row):
    global off
    if id not in selected:return
    lits=sorted(set(row),key=abs)
    assert [len(lits)]+[2*abs(i)+(i<0) for i in lits]==list(b[off:off+len(lits)+1])
    off+=len(lits)+1
    frame=sys._getframe(3)
    line=frame.f_lineno
    d=frame.f_locals
    i,j,k,l,r,c,x,y=(d.get(t) for t in ['i','j','k','l','r','c','x','y'])
    a=color(c)
    keys={atoms[abs(v)]:v for v in lits}
    def arg(t):
        if type(t)==str:t=-keys[t]
        return '@'+str(len(lits)-1-lits.index(-t))
    def out(t,p):
        if type(t)==str:t=keys[t]
        if t:
            other=arg(-t)
            p=mp(other,p) if t>0 else mp(p,other)
        instructions.append(p)
    def only():
        assert len(lits)==1
        return lits[0]
    def live(i,j):return arg(app('live',i,j))
    def active(i):
        if i>=35:return app('isTail',i,'!')
        return mp(app('isActive',i),arg(app('used',i)))
    def count(i,k):
        if k==0:return app('count0',i)
        return arg(app('count',i,k))
    def finishCount(i,k,p):
        if k>i:out(None,mp(app('countHigh',i,k,'!'),p))
        else:out(app('count',i,k),p)
    def move(c,i,j,r,s,p):
        if r==s:return p
        return mp(app('moveI',color(c),i,j,r,s,'!'),p)
    def rank(P,c,i,j,r):
        t=d['inc' if P=='I' else 'out'][c,i,j,r+1]
        assert t!=-1
        key=atoms[t]
        if key.startswith('live'):
            return move(c,i,j,0,r,mp(app('base'+P,color(c),i,j),arg(t)))
        s=int(key.split()[-1])
        assert key==app(P,color(c),i,j,s)
        return move(c,i,j,s,r,arg(t))
    def finishRank(P,c,i,j,r,p):
        t=d['inc' if P=='I' else 'out'][c,i,j,r+1]
        if t==-1:
            return out(None,mp(app('top'+P,color(c),i,j),move(c,i,j,r,4,p)))
        key=atoms[t]
        if key.startswith('live'):return out(t,mp(app('live'+P,color(c),i,j,r),p))
        s=int(key.split()[-1])
        assert key==app(P,color(c),i,j,s)
        return out(t,move(c,i,j,r,s,p))
    if line in [159,161]:out(only(),'init0' if line==159 else 'init1')
    elif line==162:out(None,mp('init2',arg('used 2'),arg('used 3')))
    elif line==65:out(app('count',i+1,k),mp(app('growCount',i,k),count(i,k)))
    elif line==66:out(app('count',i+1,k),mp(app('incCount',i,k-1),count(i,k-1),arg(x)))
    elif line==67:finishCount(i,k-1,mp(app('prevCount',i,k-1),count(i+1,k)))
    elif line==68:finishCount(i,k,mp(app('sameCount',i,k),count(i+1,k),arg(-x)))
    elif line in (71,73):out(only(),'total' if line==71 else 'excess')
    elif line in (182,183,184,185):
        u,v=d['a'],d['b'];o=d['o']
        if line==182:out(app('used',u),mp(app('leftUsed',u,v,'!'),live(u,v)))
        elif line==183:out(app('used',v),mp(app('rightUsed',u,v,'!'),live(u,v)))
        elif line==184:out(o,mp(app('before' if o>0 else 'after',u,v),live(u,v)))
        else:
            if o==1:p=mp(app('liveF',u,v,'!'),active(u),active(v))
            else:p=mp(app('liveA',u,v) if o>0 else app('liveB',u,v,'!'),active(u),active(v),arg(o))
            out(app('live',u,v),p)
    elif line==202:
        p=mp(app('trans',i,j,k),live(i,j),live(j,k))
        if d['live'][i,k]==-1:out(None,mp(app('impossible',i,k,'!'),p))
        else:out(app('live',i,k),p)
    elif line==208:out(only(),app('tailT',*d['t'],'!'))
    elif line==211:out(app('used',i),mp(app('endLive',i),arg(app('lastAt',i))))
    elif line==214:out(None,mp(app('endNo',i,j,'!'),arg(app('lastAt',i)),live(i,j)))
    elif line==216:out(d['sign'][i,j,k],mp(app('lastT',i,j,k,'!'),arg(app('lastAt',i))))
    elif line==217:out(None,mp('allLast',*[arg(app('lastAt',s)) for s in range(35)]))
    elif line==241:finishRank('I',c,i,j,r-1,mp(app('downI',a,i,j,r-1),rank('I',c,i,j,r)))
    elif line in (246,247,248,249):
        u=x-1;v=y-1
        p=mp(app({246:'lX',247:'lY',248:'lNX',249:'lNY'}[line],i,j,u,v),arg(app('label',i,j,u,v)))
        if line<248:finishRank('I',1 if line==246 else -1,i,j,u if line==246 else v,p)
        else:out(None,mp(p,rank('I',1 if line==248 else -1,i,j,x if line==248 else y)))
    elif line==252:
        proof=mp(app('allLabel',i,j),live(i,j))
        for u,v in itertools.product(range(4),repeat=2):
            key=app('label',i,j,u,v)
            proof=mp(proof,arg(key) if key in keys else app('invalid',i,j,u,v,'!'))
        out(None,proof)
    elif line==256:
        u=x-1;v=y-1
        proof=mp(app('allCorner',j,u,v,'!'),arg(app('used',j)))
        for s in range(35):
            key=app('label',s,j,u,v)
            proof=mp(proof,arg(key) if key in keys else app('invalid',s,j,u,v,'!'))
        out(None,proof)
    elif line==264:finishRank('O',c,i,j,r-2,mp(app('downO',a,i,j,r-2),rank('O',c,i,j,r-1)))
    elif line==265:
        out(None,mp(app('limit',a,i,j,5-r,r-1,'!'),rank('I',c,i,j,5-r),rank('O',c,i,j,r-1)))
    elif line in [286,287,299,301]:
        turn=d['turn']
        if line==286:finishRank('I',c,j,k,r,mp(app('growI',a,i,j,k,r-1),rank('I',c,i,j,r-1),live(j,k),arg(turn)))
        elif line==287:finishRank('O',c,i,j,r,mp(app('growO',a,i,j,k,r-1),rank('O',c,j,k,r-1),live(i,j),arg(turn)))
        elif line==299:finishRank('I',c,i,k,r-1,mp(app('raiseI',a,i,j,k,r-1),rank('I',c,i,j,r-1),live(j,k),arg(turn)))
        else:finishRank('I',-c,i,j,r-1,mp(app('lowerI',color(-c),i,j,k,r-1),rank('I',-c,i,k,r-1),live(i,j),live(j,k),arg(turn)))
    elif line in (306,307,308):
        p=mp(app({306:'pI',307:'pT',308:'pL'}[line],a,i,j,k,r-1),arg(d['w']))
        if line==306:finishRank('I',c,i,j,r-1,p)
        elif line==307:out(d['turn'],p)
        else:out(d['live'][j,k],p)
    elif line==320:
        proof=mp(app('allPred',a,i,j,r-2,'!'),rank('I',c,i,j,r-1))
        for s in range(35):
            key=app('pred',a,s,i,j,r-2)
            if key in keys:p=arg(key)
            else:
                bad=(s==i or d['inc'][c,s,i,r-1]==-1)
                p=app('noPred' if bad else 'backPred',a,s,i,j,r-2,'!')
            proof=mp(proof,p)
        out(None,proof)
    elif line in (330,331,332,334):
        p=mp(app({330:'fourLive',331:'fourI',332:'fourT',334:'fourE'}[line],a,i,j,k),arg(d['z']))
        if line==330:out(d['live'][i,j],p)
        elif line==331:finishRank('I',c,j,k,2,p)
        elif line==332:out(c*d['sign'][i,j,k],p)
        else:out(d['ends'][c,i,k],p)
    elif line in (349,350,353,355):
        packet=d['packet']
        if line in (349,350):
            v=1 if line==349 else -1
            q=d['z']
            ix=list(itertools.combinations(packet,3)).index((x,y,q))
            head=app('packet'+str(ix),color(v),i,j,k,l)
            out(v*y,mp(head,live(i,j),live(j,k),live(k,l),arg(v*x),arg(v*q)))
        elif line==353:
            out(d['four'][c,i,k,l],mp(app('four',a,i,j,k,l),live(i,j),live(j,k),live(k,l),arg(c*packet[0]),arg(c*packet[3])))
        else:
            out(None,mp(app('polygon',a,i,j,k,l),arg(d['four'][c,i,j,k]),live(k,l),arg(c*packet[3]),arg(d['ends'][-c,i,l])))
    else:raise ValueError((id,line,lits,keys))
dims=rs.generate('T',24,keep,atom)
assert dims[0]==len(atoms)
assert len(instructions)==n
rows=[atoms[i] for i in range(1,len(atoms)+1)]
(root/'ES7/Data/T24.terms').write_text('\n'.join(rows)+'\n--\n'+'\n'.join(instructions)+'\n')
print(len(rows),len(instructions))
