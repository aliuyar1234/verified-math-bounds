"""Supply rule choices for each input of the two nine-label certificates."""
from translate import make, r, src
from pathlib import Path
import zlib

def write(name, top):
    g=make(name)
    ids=set()
    for line in zlib.decompress((src/'proofs_r2'/f'{name}.z').read_bytes()).splitlines():
        terms=list(map(int,line.split()))
        ids.update(x for x in terms[terms.index(0)+1:] if x<=len(g.clauses))
    vs = [None,None]
    for s in range(512):
        lo=max((s & row).bit_count() for row in (7,56,448))
        for k in range(lo+1,min(top,s.bit_count())+1):
            vs.append((s,k))
    assert len(vs)==g.n+1
    key=sum((8*s+k)<<(12*i) for i,(s,k) in enumerate(vs[2:],2))
    def tag(s,k):
        return vs.index((s,k)) if (s,k) in vs else 4096+s*8+k
    out=[]
    for cid in sorted(ids):
        c=g.clauses[cid-1]
        l=list(map(abs,c))
        if len(c)==1:
            if top==3:
                s,k=vs[c[0]]
                i=(7^(s&7)).bit_length()-1
                j=s.bit_length()-1-i
                out.append([3,*l,i,j])
            else:
                out.append([4,*l])
        elif all(x<0 for x in c):
            out.append([5 if top==3 else 6,*l])
        elif len(c)==2 and c[0] < 0:
            (s,k),(t,u)=map(vs.__getitem__,l)
            out.append([0,*l] if k==u else [1,*l,(s^t).bit_length()-1])
        elif len(c)==6:
            out.append([7,*l])
        else:
            (s,k),(t,u)=map(vs.__getitem__,l[-2:])
            out.append([2,tag(s|t,k),tag(s&t,k-1),*l[-2:]])
    nm='RankThree' if top==3 else 'ThreePlanes'
    rules=';'.join(' '.join(map(str,z)) for z in out)
    Path(f'Rota/{nm}Rules.lean').write_text(f'''import Rota.Certificates.{nm}
import Rota.RuleImporter

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
justifyNine {nm} 0x{key:x} "{rules}"
''')
write('rank-three',3)
write('three-planes',4)
