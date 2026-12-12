"""Generate bounded elimination lemmas. Every branch is an explicit hypothesis."""
from pathlib import Path
import itertools
p=Path(__file__).resolve().parents[1]/'ES7/BoardLogic.lean'
s=p.read_text().split('-- Finite elimination')[0]
s+='-- Finite elimination\n'
for name,args,pattern,premise in [
 ('allLast','','D.lastAt {}','D.existsLast'),
 ('allPred','(c : Bool) (j k r : ℕ) (g : decide (j < 35) = true) (u : D.I c j k (r+1))','D.pred c {} j k r','D.hasPred c j k r g u'),
 ('allCorner','(j x y : ℕ) (g : decide (j < 35 ∧ x < 4 ∧ column j x = y+1 ∧ (x+1 < 4 → column j (x+1) ≤ y)) = true) (h : D.used j)','D.label {} j x y','D.corner j x y g h')]:
    s+=f'\ntheorem {name} {args}\n'
    s+='\n'.join(f'    (h{i} : ¬ {pattern.format(i)})' for i in range(35))
    s+=' : False := by\n'
    s+=f'  obtain ⟨i,hi,hu⟩ := {premise}\n'
    s+='  have rangeI : '+' ∨ '.join('i = '+str(i) for i in range(35))+' := by omega\n'
    s+='  rcases rangeI with '+' | '.join(['rfl']*35)+'\n'
    for i in range(35): s+=f'  · exact h{i} hu\n'
s+='\ntheorem allLabel (i j : ℕ) (g : D.live i j)\n'
s+='\n'.join(f'    (h{x}{y} : ¬ D.label i j {x} {y})' for x,y in itertools.product(range(4),repeat=2))
s+=''' : False := by
  obtain ⟨x,hx,y,hy,u⟩ := D.hasLabel i j g
  have xx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
  have yy : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
  rcases xx with rfl | rfl | rfl | rfl <;> rcases yy with rfl | rfl | rfl | rfl
'''
for x,y in itertools.product(range(4),repeat=2):s+=f'  · exact h{x}{y} u\n'
s+='\nend ES7.Board\n'
p.write_text(s)
