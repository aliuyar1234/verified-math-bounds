"""Generate Lean term plans for the variable-order contact formulas.

Pass the directory of the R2 generators, then any list of case names.
Coordinates of chain labels are numbers of turns in Lean, one less than
the edge counts in the generator. Each retained row is matched by ID
and literal sequence before generating its proof.
"""
from pathlib import Path
import zlib,sys
sys.dont_write_bytecode=True
sys.path.insert(0,sys.argv[1])
import verify_r2 as vr
root=Path(__file__).resolve().parents[1]
def app(*xs):
    return ' '.join(map(str,xs))
def mp(p,*args):
    return p+''.join(' '+a+' *' for a in args)
def color(c):return 'Y' if c==1 else 'N'
def coord(t):
    bits=atoms[t].split()
    if bits[0]=='live':return (*map(int,bits[1:]),0)
    assert bits[0]=='I',bits
    return tuple(map(int,bits[2:]))
def atom(idx,key):
    if idx in atoms:return
    head,*args=key
    tag={'true':'yes','occupied':'used','count':'count','before':'earlier','live':'live',
        'turn':'T','last':'lastAt','incoming':'I','extended':'O','both':'pair',
        'pivot':'pivot','down':'down','span':'span','four':'A','ends':'E','five':'B','six':'C'}[head]
    if tag=='count':args=[args[1]+1,args[2]]
    if tag in ('I','pivot','A','E'):args[0]=color(args[0])
    if tag in ('I','O'):args[-1]-=1
    if tag in ('pivot','down'):args[-2]-=1
    if tag=='pair':
        i,j,r=coord(args[0]);u,v,s=coord(args[1])
        assert (i,j)==(u,v)
        args=[i,j,r,s]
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
        if i>=20:return app('isTail',i,'!')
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
    def rank(c,i,j,r):
        t=d['inc'][c,i,j,r+1]
        assert t!=-1
        _,_,s=coord(t)
        p=arg(t) if s else mp(app('baseI',color(c),i,j),arg(t))
        return move(c,i,j,s,r,p)
    def finishRank(c,i,j,r,p):
        t=d['inc'][c,i,j,r+1]
        if t==-1:
            return out(None,mp(app('topI',color(c),i,j),move(c,i,j,r,5 if c==1 else 4,p)))
        _,_,s=coord(t)
        if not s:return out(t,mp(app('liveI',color(c),i,j,r),p))
        return out(t,move(c,i,j,r,s,p))
    def dead(i,j):
        if i==j:return app('notSelf',i)
        if d['live'][i,j]==-1:return app('impossible',i,j,'!')
    def neg(c,i,j,r):
        if (p:=dead(i,j)):return mp(app('nLiveI',color(c),i,j,r),p)
        t=d['inc'][c,i,j,r+1]
        if t==-1:
            s=5 if c==1 else 4
            p=app('topI',color(c),i,j)
        else:
            _,_,s=coord(t)
            p=arg(-t)
            if not s:return mp(app('nLiveI',color(c),i,j,r),p)
        if s==r:return p
        return mp(app('nMove',color(c),i,j,r,s,'!'),p)
    def ext(i,j,r):
        t=d['out'][i,j,r+1]
        assert t!=-1
        if atoms[t].startswith('live'):
            return mp(app('redO',i,j,'!') if r else app('baseO',i,j),arg(t))
        return arg(t)
    def finishExt(i,j,r,p):
        t=d['out'][i,j,r+1]
        if t==-1:return out(None,mp(app('absentO',i,j,r,'!'),p))
        if atoms[t].startswith('live'):return out(t,mp(app('liveO',i,j,r),p))
        return out(t,p)
    def peel(pred,bound,h,deny):
        for s in reversed(range(bound)):
            h=mp(app('peel',s),pred,h,deny(s))
        out(None,mp('done',pred,h))
    if line==55:out(only(),app('fullUsed',atoms[x].split()[1],'!'))
    elif line==65:out(app('count',i+1,k),mp(app('growCount',i,k),count(i,k)))
    elif line==66:out(app('count',i+1,k),mp(app('incCount',i,k-1),count(i,k-1),arg(x)))
    elif line==67:finishCount(i,k-1,mp(app('prevCount',i,k-1),count(i+1,k)))
    elif line==68:finishCount(i,k,mp(app('sameCount',i,k),count(i+1,k),arg(-x)))
    elif line in (71,73):out(only(),'total' if line==71 else 'excess')
    elif line in (86,87,88):
        z=d['z']
        p=atoms[z].split()[1:]
        if line==88:out(z,mp(app('both',*p),arg(x),arg(y)))
        else:out(x if line==86 else y,mp(app('partL' if line==86 else 'partR',*p),arg(z)))
    elif line in [114,115]:out(only(),'init0' if line==114 else 'init1')
    elif line==116:out(None,mp('init2',arg('used 2'),arg('used 3')))
    elif 159<=line<=165:
        u,v=d['u'],d['v'];o=d['earlier']
        if line==159:out(app('used',u),mp(app('leftUsed',u,v,'!'),live(u,v)))
        elif line==160:out(app('used',v),mp(app('rightUsed',u,v,'!'),live(u,v)))
        elif line==161:out(o,mp(app('before' if o>0 else 'after',u,v),live(u,v)))
        elif line==162:
            if o==1:p=mp(app('liveF',u,v,'!'),active(u),active(v))
            else:p=mp(app('liveA',u,v) if o>0 else app('liveB',u,v,'!'),active(u),active(v),arg(o))
            out(app('live',u,v),p)
        else:out(only(),app('absent',u,v,'!'))
    elif line==174:
        p=mp(app('trans',i,j,k),live(i,j),live(j,k))
        if d['live'][i,k]==-1:out(None,mp(app('impossible',i,k,'!'),p))
        else:out(app('live',i,k),p)
    elif line in (178,180,182):out(only(),app('tailT',*(d['block'] if line==182 else d['group']),'!'))
    elif line==185:out(app('used',i),mp(app('lastUsed',i,'!'),arg(d['z'])))
    elif line==188:out(None,mp(app('lastNo',i,j,'!'),arg(d['z']),live(i,j)))
    elif line==190:out(d['sign'][i,j,k],mp(app('lastT',i,j,k,'!'),arg(d['z'])))
    elif line==192:out(-d['sign'][i,d['a'],j],mp(app('fallT',i,d['a'],j,'!'),arg(d['z'])))
    elif line==193:peel('lastAt',core,'lastExists',lambda s:arg(app('lastAt',s)))
    elif line==195:
        h=d['group']
        out(None,mp(app('kept6',*h,'!'),*[arg(d['sign'][h[t:t+3]]) for t in range(4)]))
    elif line==209:finishRank(c,i,j,r-1,mp(app('downI',a,i,j,r-1),rank(c,i,j,r)))
    elif line==214:
        u=min(d['ys'])-1
        finishRank(-1,i,j,u,mp(app('minCap',i,j,x-1,u,'!'),rank(1,i,j,x-1),neg(1,i,j,x)))
    elif line==215:
        u=max(d['ys'])
        out(None,mp(app('maxCap',i,j,x-1,u,'!'),rank(1,i,j,x-1),neg(1,i,j,x),rank(-1,i,j,u)))
    elif line in (222,228,309):
        j=d['a']+1 if line==309 else i
        s=3 if line==222 else 4
        peel(app('atRank',j,s),core,app('highRank' if line==222 else 'specRank',j,'!'),lambda t:neg(1,t,j,s))
    elif line==226:
        def noCorner(t):
            if (p:=dead(t,i)):return mp(app('noBox',t,i,x-1,y-1),p)
            for key in keys:
                if key.startswith(app('pair',t,i)+' '):
                    return mp(app('forbidPair',t,i,x-1,y-1,*key.split()[3:],'!'),arg(key))
            return app('impossibleLabel',t,i,x-1,y-1,'!')
        peel(app('box',i,x-1,y-1),core,mp(app('corner',i,x-1,y-1,'!'),arg(app('used',i))),noCorner)
    elif line==231:out(None,mp(app('lastRank',i,j,r-1,'!'),arg(app('lastAt',i)),rank(1,i,j,r-1)))
    elif line==246:finishExt(i,j,r-2,mp(app('downO',i,j,r-2),ext(i,j,r-1)))
    elif line==247:out(None,mp(app('limit',i,j,5-r,r-1,'!'),rank(-1,i,j,5-r),ext(i,j,r-1)))
    elif line==261:finishRank(c,i,j,r-1,mp(app('pivotI',a,j,r-1,i),arg(d['pivot'])))
    elif line==264:out(c*d['sign'][i,j,k],mp(app('pivotT',a,j,r-1,i,k),arg(d['pivot']),rank(c,j,k,r)))
    elif line in (266,269):
        def noPivot(t):
            key=app('pivot',a,j,r-1,t)
            if key in keys:return arg(key)
            return mp(app('noPivot',a,j,r-1,t),neg(c,t,j,r-1))
        if line==266:h=mp(app('pivotInit',a,j,r-1,'!'),active(j))
        else:h=mp(app('pivotCont',a,j,r-1,k),rank(c,j,k,r))
        peel(app('pivot',a,j,r-1),total,h,noPivot)
    elif line==281:finishExt(j,k,r-1,mp(app('downRank',j,r-1,k),arg(d['pivot'])))
    elif line==284:out(-d['sign'][i,j,k],mp(app('downTurn',j,r-1,k,i,'!'),arg(d['pivot']),ext(i,j,r)))
    elif line==286:
        def noDown(t):
            key=app('down',j,r-1,t)
            if key in keys:return arg(key)
            p=dead(j,t)
            q=mp(app('nLiveO',j,t,r-1),p) if p else app('absentO',j,t,r-1,'!')
            return mp(app('noDown',j,r-1,t),q)
        peel(app('down',j,r-1),total,mp(app('chooseDown',j,r-1,i,'!'),ext(i,j,r)),noDown)
    elif line==293:finishRank(c,j,k,r,mp(app('growI',a,i,j,k,r-1),rank(c,i,j,r-1),live(j,k),arg(d['s'])))
    elif line==295:finishRank(c,i,k,r-1,mp(app('raiseI',a,i,j,k,r-1),rank(c,i,j,r-1),live(j,k),arg(d['s'])))
    elif line==296:finishRank(c,i,j,r-1,mp(app('lowerI',a,i,j,k,r-1),rank(c,i,k,r-1),live(i,j),live(j,k),arg(-d['s'])))
    elif line==298:finishExt(i,j,r,mp(app('growO',i,j,k,r-1),ext(j,k,r-1),live(i,j),arg(-d['sign'][i,j,k])))
    elif line in (301,303):
        h=live(j,k) if line==301 else app('tailLive',j,k,'!')
        out(None,mp(app('noExt',i,j,k),rank(1,i,j,4),h,arg(d['sign'][i,j,k])))
    elif line==305:finishRank(1,i,d['a'],4,mp(app('transferRank',i,d['a'],j,'!'),rank(1,i,j,4)))
    elif line==307:out(None,mp(app('third',i,j,k,'!'),rank(1,i,j,3),arg(d['sign'][i,j,k])))
    elif line==313:out(only(),app('noLowLast',i,'!'))
    elif line==316:
        k=d['a']
        finishRank(1,j,k,4,mp(app('growI','Y',i,j,k,3),rank(1,i,j,3),app('highToTail',j,k,'!'),arg(d['sign'][i,j,k])))
    elif line==319:out(d['sign'][i,j,l],mp(app('highSpecial',i,j,l,'!'),rank(1,j,l,4)))
    elif line in (327,328,329,331,334,335,336):
        tag={327:'fourLive',328:'fourI',329:'fourT',331:'fourE',334:'fiveLive',335:'fiveI',336:'fiveT'}[line]
        p=mp(app(tag,a,i,j,k) if line<=331 else app(tag,i,j,k),arg(d['u']))
        if line in (327,334):out(d['live'][i,j],p)
        elif line==328:finishRank(c,j,k,2,p)
        elif line==335:finishRank(1,j,k,3,p)
        elif line in (329,336):out((c if line==329 else 1)*d['sign'][i,j,k],p)
        else:out(d['reach'][c,i,k],p)
    elif line==339:out(d['live'][i,k],mp(app('sixLive',i,k),arg(d['v'])))
    elif line==340:out(d['sign'][i,j,k],mp(app('sixT',i,j,k),arg(d['v']),live(i,j),live(j,k)))
    elif line in (346,347):
        v=1 if line==346 else -1
        head=app('packet1' if d['s']==d['u'] else 'packet3',color(v),i,j,k,l)
        out(v*d['t'],mp(head,live(i,j),live(j,k),live(k,l),arg(v*d['s']),arg(v*d['z'])))
    elif line==350:out(d['four'][c,i,k,l],mp(app('four',a,i,j,k,l),live(i,j),live(j,k),live(k,l),arg(c*d['u']),arg(c*x)))
    elif line==353:out(None,mp(app('polygon',a,i,j,k,l),arg(d['four'][c,i,j,k]),live(k,l),arg(c*x),arg(d['reach'][-c,i,l])))
    elif line==355:out(d['five'][i,k,l],mp(app('five',i,j,k,l),arg(d['four'][1,i,j,k]),live(k,l),arg(x)))
    elif line==357:out(d['six'][i,l],mp(app('six',i,j,k,l),arg(d['five'][i,j,k]),live(k,l),arg(x)))
    elif line==383:peel('span',core,'spanExists !',lambda s:arg(app('span',s)))
    elif 368<=line<=382:
        u,v=d['a'],d['b']
        p=arg(d['z'])
        if line==368:out(app('used',i),mp(app('spanUsed',i,'!'),p))
        elif line in (369,382):
            t=u if line==369 else j
            out(d['sign'][i,t,v],mp(app('spanTail',i,t,v,'!'),p))
        elif line==370:out(None,mp(app('spanRank',i,u,'!'),p,rank(1,i,u,2)))
        elif line==372:out(None,mp(app('spanLow',i,'!'),p))
        elif line==376:out(None,mp(app('spanCap',j,i),p,rank(-1,j,i,2)))
        elif line==379:out(None,mp(app('spanStep',j,i,u,'!'),p,rank(1,j,i,1),arg(d['sign'][j,i,u])))
        elif line==380:out(d['sign'][i,j,v],mp(app('spanT',i,j,v,'!'),p,live(i,j)))
    else:raise ValueError((id,line,lits,keys))

for task in sys.argv[2:]:
    assert task[0] in ('F','J')
    size=int(task[1:])
    core=20+size
    total=core+(13 if task[0]=='J' else 11)
    n,_,ret,_=vr.prefix(zlib.decompress((root.parent/f'r2_{task}.rup.z').read_bytes()))
    b=memoryview((root/f'ES7/Data/{task}.bin').read_bytes()).cast('I')
    assert b[0]==n
    off=2
    selected=set(ret)
    instructions=[]
    atoms={}
    dims=vr.contacts(task[0],23 if task[0]=='F' else 21,size,keep,atom)
    assert dims[0]==len(atoms)
    assert len(instructions)==n
    rows=[atoms[i] for i in range(1,len(atoms)+1)]
    (root/f'ES7/Data/{task}.terms').write_text('\n'.join(rows)+'\n--\n'+'\n'.join(instructions)+'\n')
    inp='.Input' if (root/f'ES7/{task}/Input.lean').exists() else ''
    code=(200 if task[0]=='J' else 100)+size
    mod=f'''import ES7.FixedCompiler
import ES7.ContactLogic
import ES7.{task}{inp}
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.proveSources \x60ES7.{task} {code} "ES7/Data/{task}"
'''
    (root/f'ES7/Encode{task}.lean').write_text(mod)
    print(task,len(rows),len(instructions),flush=True)
