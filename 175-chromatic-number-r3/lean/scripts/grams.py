"""Generate upper triangles for the multiplier matrices. Input is record.json."""
from pathlib import Path
import hashlib
import json
import sys

raw = Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(raw).hexdigest() == '7eb5fea24aa9d011316a80be6042d9242eff58a803b859dba8fe5a98a7434abb'
record = json.loads(raw)
out = Path(__file__).resolve().parents[1]/'Track175'/'Gram'
out.mkdir(exist_ok=True)

def augment(matrix, last):
    assert len(last)==len(matrix)+1
    return [row+[last[i]] for i,row in enumerate(matrix)]+[last]

mats = [('covariance',record['B']),('evenTail',record['tailV'][0]),('oddTail',record['tailV'][1])]
for l,(V,q) in enumerate(zip(record['V'],record['deriv'],strict=True)):
    A=augment(V,q)
    mats.append((f'degree{l:03}',A))
    if not l:
        mats.append(('background',augment(A,record['background'][1][0])))
header='''module

public import Track175.PSD

@[expose] public section

namespace Track175.Gram
open Elimination

set_option maxHeartbeats 0
set_option maxRecDepth 8192
'''
imports=[]
groups=[]
for start in range(0,len(mats),10):
    bank=f'Group{start//10:02d}'
    imports.append(f'public import Track175.Gram.{bank}')
    names=[]
    s=header
    for name,A in mats[start:start+10]:
        n=len(A)
        assert all(len(r)==n for r in A) and all(A[i][j]==A[j][i] for i in range(n) for j in range(n))
        s+=f'\ndef {name} : Rows := [\n  '+',\n  '.join(str(row[i:]) for i,row in enumerate(A))+']\n'
        names.append(f'({n}, {name})')
    s+=f'\ndef group{start:03d} : List (ℕ × Rows) := [\n  ' + ',\n  '.join(names) + ']\n'
    s+=f'''
theorem checked{start:03d} : group{start:03d}.all (fun q => check q.1 1 q.2) = true := by
  decide +kernel

end Track175.Gram
'''
    groups.append((f'group{start:03d}',f'checked{start:03d}'))
    (out/f'{bank}.lean').write_text(s)
s='module\n\n'+'\n'.join(imports)+'''
@[expose] public section

namespace Track175.Gram
open Elimination

def multipliers : List (ℕ × Rows) :=
  '''+' ++\n  '.join(a for a,b in groups)+'''

theorem all_checked : multipliers.all (fun q => check q.1 1 q.2) = true := by
  simp only [multipliers, List.all_append, '''+', '.join(b for a,b in groups)+''', Bool.and_true]

theorem multipliers_psd : multipliers.length = 139 ∧ ∀ q ∈ multipliers, PSD q.2 := by
  refine ⟨by decide +kernel, fun q h => ?_⟩
  exact check_correct (by decide : (0 : ℤ) < 1) (List.all_eq_true.mp all_checked q h)

end Track175.Gram
'''
(out/'All.lean').write_text(s)
print(len(mats),'matrices')
