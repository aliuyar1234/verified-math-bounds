"""Supply proposed rank and schedule arguments for the two twelve-label traces."""
from translate import make,r,src
from inspect import currentframe
import zlib
from pathlib import Path
from collections import Counter

def idx(x):
    assert x.bit_count()==1
    return x.bit_length()-1

def code(d):
    return sum((idx(x)%4)<<(8*i+2*j) for i in range(3)
               for j,x in enumerate([d['t'][i],d['u'][i],*d['rest'][i]]))
def turn(seq):
    return sum(x<<i for i,x in enumerate(seq))

def run(first):
    nm='ScheduleExistence' if first else 'ScheduleChoice'
    name='schedule-existence' if first else 'schedule-choice'
    orig,con=r.Formula.add,r.Formula.conjunction
    info=[None,None]
    conj={}
    def track(self,*lits):
        z=con(self,*lits)
        d=currentframe().f_back.f_locals
        assert z<-1
        record=(code(d),None if len(lits)==3 else turn(d['order']),lits)
        assert conj.setdefault(-z,record)==record
        return z
    def add(self,*cl):
        n=len(self.clauses)
        orig(self,*cl)
        if n==len(self.clauses):return
        f=currentframe().f_back
        d=f.f_locals
        line=f.f_lineno
        arg=()
        if line==970:arg=d['i'],idx(d['start'])
        elif line==1002:
            arg=d['p'].index((d['x1'],d['x2'])),idx(d['a']),idx(d['b']),int(d['U']==d['H']),int(d['W']==d['H'])
        elif line==1004:arg=d['y'].index(d['s']),
        info.append((line,cl,arg))
    r.Formula.add,r.Formula.conjunction=add,track
    try:g=make(name)
    finally:r.Formula.add,r.Formula.conjunction=orig,con
    assert len(info)==len(g.clauses)+1
    ids=set()
    for line in zlib.decompress((src/'proofs_r2'/f'{name}.z').read_bytes()).splitlines():
        terms=list(map(int,line.split()))
        ids.update(x for x in terms[terms.index(0)+1:] if x<=len(g.clauses))
    vs=[None,None]
    for s in range(4096):
        lo=max((s&x).bit_count() for x in (15,240,3840))
        for k in range(lo+1,min(4,s.bit_count())+1):
            vs.append((s,k))
    assert len(vs)==min(conj)
    key=sum((8*s+k)<<(30*i) for i,(s,k) in enumerate(vs[2:],2))
    for z,(u,o,terms) in conj.items():
        key|=((1<<27)+u if o is None else (1<<28)+(o<<24)+u)<<(30*z)
    out=[]
    for cid in sorted(ids):
        l,cl,arg=info[cid]
        if l in (103,107):
            a,b=-cl[0],cl[1]
            s,k=vs[a]
            t,h=vs[b]
            rule=[0,a,b,s,t,k,h]
        elif l==108:
            a,b=-cl[0],cl[1]
            s,k=vs[a]
            t,h=vs[b]
            rule=[1,a,b,t,idx(s^t),h]
        elif l in (112,116):
            d,e=cl[-2:]
            s,k=vs[d]
            t,h=vs[e]
            assert h==k
            a,b=(-cl[0],-cl[1]) if l==112 else (1,-cl[0])
            rule=[2,a,b,d,e,s,t,k-1]
        elif l==110:
            a=-cl[0]
            s,k=vs[a]
            assert k==4 and s.bit_count()==5
            z=sum(x<<(14*idx(s^vs[x][0])) for x in cl[1:])
            rule=[3,a,s,z]
        elif l in (972,974,977,979):
            a=cl[0]
            rule=[4,a,vs[a][0]]
        elif l==970:rule=[5,cl[0],*arg]
        elif l==994:
            i=cl[0];u,o,_=conj[i]
            rule=[6,i,u,o]
        elif l==997:rule=[7,-cl[0]]
        elif l==1004:
            i,a,b=cl
            u,o,_=conj[i]
            rule=[8,i,a,b,u,o,*arg]
        elif l==1002:
            i,a,b,d=cl
            u,o,_=conj[i]
            rule=[9,i,a,-b,-d,u,o,*arg]
        elif l==1006:
            u=conj[cl[0]][0]
            data=sum(i<<(14*conj[i][1]) for i in cl)
            rule=[10,u,data]
        elif l in (68,69):
            i=cl[-1] if l==68 else -cl[0]
            u,o,terms=conj[i]
            if o is None:rule=[11,*terms,i]
            else:rule=[12,-terms[0],*terms[1:],i,u]
        else:raise ValueError((l,cl))
        out.append(' '.join(map(str,rule)))
    print(nm,len(ids),Counter(x.split()[0] for x in out),flush=True)
    Path(f'Rota/Ends/{nm}.lean').write_text(f'''import Rota.Ends.Importer
import Rota.Certificates.{nm}

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false
justifySchedule {nm} {int(first)} 0x{key:x} "{';'.join(out)}"
''')
if __name__=='__main__':
    run(True)
    run(False)
