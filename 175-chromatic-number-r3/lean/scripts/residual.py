"""Generate compact prefixes and the direct and uniform PSD checks."""
import sys,json,hashlib
from pathlib import Path
src = Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(src).hexdigest() == '7eb5fea24aa9d011316a80be6042d9242eff58a803b859dba8fe5a98a7434abb'
obj=json.loads(src)
R=obj['radii']
out=Path(__file__).resolve().parents[1]/'Track175'/'Residual'
def write(name,text):
    path=out/(name+'.lean')
    path.parent.mkdir(exist_ok=True,parents=True)
    if not path.exists() or path.read_text()!=text:
        path.write_text(text)
data='''module

public import Track175.Residual.Matrix
public import Track175.Gram.All
import Track175.Residual.PrefixLiteral

@[expose] public section

namespace Track175.Words
open Elimination Gram
set_option maxHeartbeats 0
set_option maxRecDepth 8192
'''
charge=[0]*18
for i,r in enumerate(R):
    entries=[]
    for j in range(i,18):
        s=R[j]
        vals=[]
        even=odd=0
        for ii,jj,d,w in obj['linked']:
            if (ii,jj)!=(j,i): continue
            a,b=r*r+s*s-d*d,2*r*s
            if abs(a)==b:
                even+=w
                odd+=w*(a//b)
            else:
                vals.append(f'{a},{b},{w}')
                charge[i]+=abs(w)
                charge[j]+=abs(w)
        entries.append('⟨%s, %s, lowWord%% "%s"⟩'%(even,odd,';'.join(vals)))
    data+=f'\nnoncomputable def lead{i:02} : List Prefix := [\n  '+',\n  '.join(entries)+']\n'
data+='\nnoncomputable def leads : List (List Prefix) := [\n  '+', '.join(f'lead{i:02}' for i in range(18))+']\n'
data+='\ndef degrees : List Rows := [\n  '+',\n  '.join(f'degree{i:03}' for i in range(135))+']\n'
data+=f'''
def diagonal : List ℤ := {obj["G"]}
def errors : List ℤ := {charge}
def weights : List ℤ := {obj["weights"]}
def budgets : List ℤ :=
  [2696479389, 2021971393, 7877714536, 2036162608, 8118995666, 4888746348,
   9124874332, 12392547723, 20846421756, 37370486759, 58672463669, 190034533651,
   306057386656, 69431624328, 52922057523, 53704972138, 11917978009, 6396119732]

def parityMatrix (l : ℕ) := if l%2 = 0 then evenTail else oddTail

def degreeMatrix (l : ℕ) :=
  if l < 135 then degrees[l]?.getD [] else parityMatrix l

def zeroRows : Rows := List.replicate 18 (List.replicate 18 0)

noncomputable def lowMatrix (l : ℕ) : Rows :=
  matrix (fun p => p.read l) (degreeMatrix l) (if l = 0 then covariance else zeroRows)
    (List.zipWith (fun g e => 2*S*g - 2^54*e) diagonal errors) leads

noncomputable def highMatrix (l : ℕ) : Rows :=
  matrix (fun p => p.base l) (parityMatrix l) zeroRows
    (List.zipWith (fun g e => S*(2*g - e)) diagonal budgets) leads

end Track175.Words
'''
write('Low',data)
dirs=[]
for l in range(0,1200,24):
    name=f'Range{l:04}'
    dirs.append(name)
    write('Direct/'+name, f'''module

public import Track175.Residual.Low

@[expose] public section

namespace Track175.Words
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem range{l:04} : testRange lowMatrix {l} 24 = true := by decide +kernel

end Track175.Words
''')
text='module\n\n'+''.join(f'public import Track175.Residual.Direct.{name}\n' for name in dirs)
text+='''
@[expose] public section

namespace Track175.Words
open Elimination
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem low_psd {l : ℕ} (h : l < 1200) : PSD (lowMatrix l) := by
'''
for l in range(0,1200,24):
    text+=f'  by_cases h{l} : l < {l+24}\n  · exact of_range range{l:04} (by omega) h{l}\n'
text+='''  omega

theorem high_psd (l : ℕ) : PSD (highMatrix l) := by
  have he : testRange highMatrix 0 2 = true := by decide +kernel
  have h := of_range he (l := l%2) (by omega) (by omega)
  simpa only [highMatrix, parityMatrix, Prefix.base, Nat.mod_mod] using h

end Track175.Words
'''
write('Direct/All',text)
