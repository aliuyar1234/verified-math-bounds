"""Generate proposed angular words for each upper triangular matrix position.

The Lean elaborator constructs the integer literals. The proof checks their
three-term recurrence, initial values, final energy and signed accumulation.
"""
import json, sys, hashlib
from pathlib import Path
from math import isqrt
from collections import defaultdict

src = Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(src).hexdigest() == '7eb5fea24aa9d011316a80be6042d9242eff58a803b859dba8fe5a98a7434abb'
obj = json.loads(src)
R = obj['radii']
cells = defaultdict(list)
for i,j,d,w in obj['linked']:
    cells[j,i].append((d,w))
out = Path(__file__).resolve().parents[1]/'Track175'/'Residual'/'Banks'
out.mkdir(exist_ok=True)
def cap(a,b):
    if abs(a)==b:
        return 0
    u=2**104
    v=u*a//b
    for l in range(1,16384):
        u,v=v,((2*l+1)*a*v-l*b*u)//((l+1)*b)
    return 1+isqrt(100*((u*u+v*v)*b-2*a*u*v)*b//(99*(b*b-a*a)*2**128))

prefix='''module

public import Track175.Residual.Check
import Track175.Residual.Proposal

@[expose] public section

namespace Track175.Words.Data
set_option maxHeartbeats 0
set_option maxRecDepth 8192
'''
for i,r in enumerate(R):
    for j in range(i,len(R)):
        s=R[j]
        name=f'c{i:02}{j:02}'
        entries=[]
        tags=[]
        for d,w in cells[i,j]:
            a,b=r*r+s*s-d*d,2*r*s
            entries.append(f'⟨{d}, {w}, {cap(a,b)}⟩')
            tags.append(f'{a},{b},{w}')
        args='"'+';'.join(tags)+'"'
        proof=f'⟨columns% {args}, by decide +kernel⟩' if tags else '⟨[], by decide +kernel⟩'
        value=f'weightedColumns% {args}' if tags else '0'
        txt=prefix+f'''
def {name} : List Link := [
  '''+',\n  '.join(entries)+f''']

noncomputable def {name}Word : ℤ := {value}

theorem {name}Checked : Certified {r} {s} {name} {name}Word :=
  {proof}

end Track175.Words.Data
'''
        p=out/f'{name.upper()}.lean'
        if not p.exists() or p.read_text()!=txt:
            p.write_text(txt)
    print(i, flush=True)
header='module\n\n'+''.join('public import Track175.Residual.Banks.C%02d%02d\n'%(i,j) for i in range(18) for j in range(i,18))
text=header+'''
@[expose] public section

namespace Track175.Words
open Data
structure Cell where
  r : ℕ
  s : ℕ
  links : List Link
  z : ℤ

def Cell.Valid (c : Cell) := Certified c.r c.s c.links c.z

def Valid (l : List Cell) := ∀ c ∈ l, c.Valid

theorem cons {c : Cell} {cs : List Cell} (h : c.Valid) (hs : Valid cs) :
    Valid (c :: cs) := by
  intro u hu
  rcases List.mem_cons.mp hu with he | hm
  · exact he.symm ▸ h
  · exact hs _ hm

theorem nil : Valid [] := by simp [Valid]

set_option maxHeartbeats 0
set_option maxRecDepth 8192
'''
for i,r in enumerate(R):
    entries=',\n  '.join(f'⟨{r}, {R[j]}, c{i:02}{j:02}, c{i:02}{j:02}Word⟩' for j in range(i,18))
    text+=f'\nnoncomputable def row{i:02} : List Cell := [\n  {entries}]\n'
    text+=f'\ntheorem valid{i:02} : Valid row{i:02} := by\n  unfold row{i:02}\n'
    for j in range(i,18):
        text+=f'  refine cons c{i:02}{j:02}Checked ?_\n'
    text+='  exact nil\n'
text+='\nnoncomputable def rows : List (List Cell) := [\n  '+', '.join(f'row{i:02}' for i in range(18))+']\n'
text+='\ntheorem valid : ∀ row ∈ rows, Valid row := by\n  simp only [rows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]\n  exact ⟨'+', '.join(f'valid{i:02}' for i in range(18))+'⟩\n\nend Track175.Words\n'
(out.parent/'Columns.lean').write_text(text)
# Keep already-built small cells independent. Share module loading in the
# denser region. Each proof still checks a single upper triangle position.
paths=sorted(p for p in out.glob('C*.lean') if p.stem>='C0317')
imports=''
chunk, count, number=[],0,0
for p in paths:
    body=p.read_text().split('set_option maxRecDepth 8192\n')[1].split('end Track175.Words.Data')[0]
    chunk.append(body)
    count+=body.count('⟨')
    if count>=220 or p==paths[-1]:
        name=f'Bundle{number:02}'
        path=out/(name+'.lean')
        txt=prefix+''.join(chunk)+'end Track175.Words.Data\n'
        if not path.exists() or path.read_text()!=txt:
            path.write_text(txt)
        imports+='public import Track175.Residual.Banks.'+name+'\n'
        chunk,count,number=[],0,number+1
for p in paths:
    text=text.replace('public import Track175.Residual.Banks.'+p.stem+'\n','')
    p.unlink()
text=text.replace('@[expose] public section',imports+'\n@[expose] public section')
(out.parent/'Columns.lean').write_text(text)
