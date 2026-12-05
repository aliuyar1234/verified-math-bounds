"""Numerical discovery only. Import the track's earlier sparse LP implementation."""
import sys
from pathlib import Path
D = Path(__file__).resolve().parent
R = D.parent
D4 = R / 'r4_discovery'
sys.path[:0] = [str(D4), str(R), str(R / 'r3_discovery')]
from export import *
from r5_cert import Diagram
old.Diagram = Diagram

def load(path):
    return json.loads(Path(path).read_text())

def store(path, content):
    put(D / path, content)

def r4menus():
    weights=load(R / 'r4_weights.json')
    result={}
    for e in weights['identities']:
        names=result.setdefault(e['mode'],set())
        for n,_ in e['weights']:
            n=freeze(n)
            names.add(n[:-1] if n[0] in BRANCH else n)
    return result

def dirs(k):
    return [tuple(map(F,p)) for p in k['curve']]

def build(mode,names,c,curve,g,rcap=None,pcap=None,kcap=None):
    s=old.Search.empty(mode)
    s.m.reference_cap=rcap
    s.m.pair_cap=pcap
    s.m.kl_cap=kcap
    for n in sorted(names,key=repr):
        if n[0].startswith(('q','tr_','klself_','proxymatch')):
            s.base.append((n,s.m.row(n,c,curve,g)))
        else:
            register(s,n)
    return s

def active(p,sol):
    return [(p.rows[p.active[i]][0],-v) for i,v in enumerate(sol.row_dual[:-p.extra]) if v < -1e-10]

def geoms(p,sol):
    return {n[:-1] if n[0] in BRANCH else n for n,v in active(p,sol)}

def readmenus(mode,paths):
    return {freeze(n) for path in paths for n in load(path).get(mode,[])}

def simplemenus():
    paths=list(D.glob('base_*.json'))
    return {p.stem[5:]:{freeze(n) for n in load(p)} for p in paths}

if __name__=='__main__':
    menu=r4menus()
    for mode,n in menu.items():
        store('base_'+mode+'.json',sorted(n,key=repr))
    d=load(R/'r4_weights.json');selected=['outer','kl','klstep18','symstep16','twostep16','genstep12']
    for e in d['identities']:
        if e['id'] not in selected:continue
        fam=Counter(); points=Counter()
        for n,num in e['weights']:
            weight=F(int(num),int(e['weight_denominator']))
            if n[0] in BRANCH:points[n[-1]]+=float(weight)
            fam[n[0]]+=float(weight)
        print(e['id'],float(F(e['bound'])),points.most_common(10),fam.most_common(6),flush=True)
