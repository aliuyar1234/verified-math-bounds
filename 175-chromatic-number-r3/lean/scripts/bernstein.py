"""Generate exact homogeneous Bernstein proposals for two quarter-unit cells."""
from pathlib import Path
from math import comb, factorial
import sys
root=Path(__file__).resolve().parents[1]
folder=root/'Track175/Interval'
values=list(map(int,Path(sys.argv[1]).read_text().splitlines()))
assert len(values)==27247
values=values[:47][::-1]+[1000010479265]+values
def word(qs):
    assert all(0<=x<2**50 for x in qs)
    return 'bigHex% "'+''.join(f'{x:048x}' for x in reversed(qs))+'"'
def pieces(a,skip=None):
    coeffs=[1]
    for i in range(96):
        if i==skip:continue
        x=2*(47-i)+a
        coeffs=[x*p+(x+1)*q for p,q in zip(coeffs+[0],[0]+coeffs)]
    return coeffs
base='''module

public import Track175.Interval.TestGrid
import Track175.Interval.Candidates
import Track175.Interval.Literals

@[expose] public section

namespace Track175.Interval.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 8192

'''
(folder/'SamplesWord.lean').write_text(base+'noncomputable def Y : ℕ := '+word(values)+'\n\ndef lead : ℕ := '+word(values[:48])+'\n\nend Track175.Interval.Grid\n')
for a in [0,1]:
    mul=[(-1)**(95-i)*comb(95,i) for i in range(96)]
    rows=list(zip(*[[m*c for c in pieces(a,i)] for i,m in enumerate(mul)]))
    q=pieces(a)
    for j,row in enumerate(rows):
        assert sum(row)==factorial(95)*2**95*comb(95,j)
    s=base+f'noncomputable def table{a} : Table where\n  z := [\n    '+',\n    '.join('integers% "'+' '.join(map(str,r))+'"' for r in rows)+']\n  q := '+str(q)+'\n  mul := '+str(mul)+'\n\nend Track175.Interval.Grid\n'
    (folder/f'Table{a}.lean').write_text(s)
for a in [0,1]:
    parts=[]
    s=f'''module

public import Track175.Interval.Table{a}
public import Track175.Interval.SamplesWord

@[expose] public section

namespace Track175.Interval.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 8192

noncomputable def certified{a} (j : ℕ) :=
  relation table{a} {a} j && rowOK table{a} j && lower table{a} Y j

'''
    for j in range(0,96,8):
        r=f"(List.range' {j} 8)"
        name=f'check{a}from{j}'
        s+=f'''private theorem {name} : {r}.all certified{a} = true := by
  decide +kernel

'''
        parts.append((r,name))
    s+=f'''theorem certificate{a} : (List.range 96).all certified{a} = true := by
  rw [show List.range 96 = '''+' ++\n    '.join(r for r,_ in parts)+''' by decide +kernel]
  simp only [List.all_append,''' + ',\n    '.join(n for _,n in parts)+''',Bool.and_self]

end Track175.Interval.Grid
'''
    (folder/f'Certificate{a}.lean').write_text(s)
