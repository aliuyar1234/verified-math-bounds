"""Write sample proposals. The integer checker verifies each proposed value."""
from pathlib import Path
import sys
here=Path(__file__).resolve().parents[1]
folder=here/'Track175/Interval/Samples'
folder.mkdir(exist_ok=True)
data=list(map(int,Path(sys.argv[1]).read_text().splitlines()))
assert len(data)==27247

def term(k, n):
    if n==1:return f'earned{k}'
    i=n//2
    return f'(Batch.append {term(k,i)} {term(k+i,n-i)})'

def generate(k,n):
    out='''module

public import Track175.Interval.Batch
import Track175.Interval.Candidates

namespace Track175.Interval.Exact
set_option maxHeartbeats 0
set_option maxRecDepth 8192

'''
    for j in range(k,k+n):
        out+=f'''private theorem earned{j} : Batch {j} [{data[j-1]}] :=
  ⟨[node% {j}], by decide +kernel⟩
'''
    out+='\n@[expose] public def samples'+str(k)+' : List ℤ := [\n  '
    out+=',\n  '.join(', '.join(map(str,data[i-1:min(k+n-1,i+7)])) for i in range(k,k+n,8))
    out+=f''']

public theorem verified{k} : Batch {k} samples{k} :=
  {term(k,n)}

end Track175.Interval.Exact
'''
    return out

for k in range(1,len(data)+1,256):
    (folder/f'S{k:05}.lean').write_text(generate(k,min(256,len(data)-k+1)))
