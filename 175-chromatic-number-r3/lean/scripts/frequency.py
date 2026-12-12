"""Generate integer proposals for the sample evaluator from the Lean data."""
from pathlib import Path
import re
from collections import defaultdict

root=Path(__file__).resolve().parents[1]
out=root/'Track175/Interval'
R=[48,78,125,203,250,375,500,625,750,875,945,978,1010,1055,1125,1250,1375,1500,1000]
M=[[[0]*21 for _ in range(21)] for _ in range(135)]
S=defaultdict(int)
for p in sorted((root/'Track175/Data').glob('Bank*.lean')):
    for key,args,val in re.findall(r'\(\.(\w+) ([\d ]+), (-?\d+)\)',p.read_text()):
        v=int(val)
        l,*a=map(int,args.split())
        if key=='scalar':
            S[l]+=v
            continue
        i,j=([R.index(r) for r in a]+[19,19])[:2]
        if i!=j:
            assert v%2==0
            M[l][i][j]+=v//2
            M[l][j][i]+=v//2
        else:
            M[l][i][j]+=v
for m in M:
    for i in range(20):
        m[i][20]=m[20][i]=-sum(m[i][:20])
    m[20][20]=-sum(m[20][:20])
    assert all(0<=2**48+x<2**49 for row in m for x in row)

def packed(m):
    return sum((2**48+m[i][j]) << (192*(i+22*j)) for i in range(21) for j in range(21))

def literal(x):
    return 'bigHex% "' + format(x,'x') + '"'

sc=sum((c*2000*2**33//d) << (192*(3000-d)) for d,c in S.items())
code='''module

public import Track175.Interval.Check
import Track175.Interval.Candidates

@[expose] public section

namespace Track175.Interval.Exact

def matrices : List ℕ := [
  '''+',\n  '.join(literal(packed(m)) for m in M)+''']

def scalarCode : ℤ := '''+('-' if sc<0 else '')+'(('+literal(abs(sc))+''':ℕ):ℤ)

end Track175.Interval.Exact
'''
(out/'Matrices.lean').write_text(code)
