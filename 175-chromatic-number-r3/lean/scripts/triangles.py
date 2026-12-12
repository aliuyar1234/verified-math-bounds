"""Write the upper constraints and four-point tests. Link terms come from the certified columns."""
from pathlib import Path
import sys,json,hashlib
raw=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(raw).hexdigest()=='7eb5fea24aa9d011316a80be6042d9242eff58a803b859dba8fe5a98a7434abb'
obj=json.loads(raw)
assert not obj['lower'] and all(k in (1,3) for k,*_ in obj['cuts'])
def entry(q):
    return '⟨'+', '.join(map(str,q))+'⟩'
us=',\n  '.join(map(entry,obj['upper']))
cs=',\n  '.join(entry(['true' if k==3 else 'false',*r,*d,w]) for k,r,d,w in obj['cuts'])
s=f'''module

public import Track175.Triangles

@[expose] public section

namespace Track175.Triangle
open Words

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def uppers : List Upper := [
  {us}]

def cuts : List Cut := [
  {cs}]

theorem upper_geometry : uppers.length = 1108 ∧ uppers.all upperOK = true := by decide +kernel

theorem cut_geometry : cuts.length = 384 ∧ cuts.all gram = true := by decide +kernel

noncomputable def links := entries.flatMap linked

noncomputable def combined := links ++ (uppers.map upperItem ++ cuts.flatMap cutItems)

theorem cancellation : settle 22 combined = true := by decide +kernel

theorem triple_cost {{F : ℕ → ℝ}} {{T : Key → ℝ}} (hn : ∀ k, 0 ≤ T k)
    (hu : ∀ u ∈ uppers, routed T u.a u.b u.c ≤ F u.d)
    (hc : ∀ c ∈ cuts, Cut.Holds F T c) :
    value T links ≤ (uppers.map (upperScalar F)).sum + (cuts.map (cutScalar F)).sum := by
  have hh := settle_sound hn cancellation
  rw [combined, value_append, value_append] at hh
  linarith only [hh, uppers_positive hu, cuts_positive hc]

end Track175.Triangle
'''
(Path(__file__).resolve().parents[1]/'Track175'/'TriangleData.lean').write_text(s)
