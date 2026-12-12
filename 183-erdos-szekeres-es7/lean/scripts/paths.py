"""Generate ordinary declarations for the fixed lengths used by the paper."""
from itertools import combinations
from pathlib import Path
lines=[]
def out(t=''):lines.append(t)
out('''import ES7.Endpoints

/-! Fixed-length chains. Each input requests only consecutive signs. -/
noncomputable section
namespace ES7.Frame
open Finset
variable {S : Finset Point} {F : Frame S} {c : Bool} {T : Finset ℝ}
''')
def join(s):return ' '.join(s)
def st(s):return '{'+','.join(s)+'}'
def arrow(s):
    if len(s)==2:return 'h.l'+s
    return f'(h.l{s[:2]}.trans {arrow(s[1:])})'
def mem(i,s):
    if i==s[0]:return '(mem_insert_self _ _)' if len(s)>1 else '(mem_singleton_self _)'
    return '(mem_insert_of_mem '+mem(i,s[1:])+')'
def subset(s):
    if len(s)==1:return f'(singleton_subset_iff.mpr h.m{s})'
    return f'(insert_subset h.m{s[0]} {subset(s[1:])})'
for n in range(3,8):
    s='abdefgz'[:n]; x=s[0]; y=s[-1]
    P='Path'+str(n)
    out(f'structure {P} (F : Frame S) (c : Bool) ({join(s)} : ℝ) : Prop where')
    for i in s: out(f'  m{i} : {i} ∈ F.Q')
    for a,b in zip(s,s[1:]):out(f'  l{a+b} : {a} < {b}')
    for i in range(n-2):out(f'  t{s[i:i+3]} : F.turn c {join(s[i:i+3])}')
    out(f'\nnamespace {P}\nvariable {{{join(s)} : ℝ}} (h : F.{P} c {join(s)})\ninclude h\n')
    out(f'theorem sub : ({st(s)} : Finset ℝ) ⊆ F.Q :=\n  {subset(s)}\n')
    out(f'theorem card : ({st(s)} : Finset ℝ).card = {n} := by')
    for i in range(n-2):
        out('  rw [card_insert_of_notMem (by simp ['+', '.join(arrow(s[i:j+1])+'.ne' for j in range(i+1,n))+'])]')
    out(f'  rw [card_pair h.l{s[-2:]}.ne]\n')
    out(f'theorem span : Between {st(s)} {x} {y} := by')
    out(f'  refine ⟨{mem(x,s)},{mem(y,s)},?_⟩')
    out('  intro i hi\n  simp only [mem_insert,mem_singleton] at hi')
    out('  rcases hi with '+' | '.join(['rfl']*n))
    for j in range(n):
        l=arrow(s[:j+1])+'.le' if j else 'le_rfl'
        r=arrow(s[j:])+'.le' if j<n-1 else 'le_rfl'
        out(f'  · exact ⟨{l},{r}⟩')
    out(f'\ntheorem chain : F.chain c {st(s)} := by')
    if n==3:
        out('  exact triple h.ma h.mb h.md h.lab h.lbd h.tabd')
    else:
        z=s[1:]; a,b,d=s[:3]
        hs = [f'h.m{i}' for i in z]+[f'h.l{z[i:i+2]}' for i in range(n-2)]+[f'h.t{z[i:i+3]}' for i in range(n-3)]
        out(f'  have p : F.Path{n-1} c {join(z)} := ⟨'+','.join(hs)+'⟩')
        out(f'  refine p.chain.prepend p.sub h.ma {mem(b,z)} {mem(d,z)} h.lab h.lbd ?_ h.tabd')
        out('  intro i hi ne\n  simp only [mem_insert,mem_singleton] at hi')
        out('  rcases hi with '+' | '.join(['rfl']*(n-1)))
        out('  · exact (ne rfl).elim\n  · exact le_rfl')
        for j in range(3,n):out('  · exact '+arrow(s[2:j+1])+'.le')
    if n==6:
        out('''\ntheorem last : ∀ i ∈ ({a,b,d,e,f,g} : Finset ℝ), i ≠ g → i ≤ f := by
  intro i hi hne
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl''')
        for i in range(4):out('  · exact '+arrow(s[i:5])+'.le')
        out('  · exact le_rfl\n  · exact (hne rfl).elim')
    out(f'\nend {P}\n')
    if n in [5,6]:
        out(f'theorem unpack{n} (hs : T ⊆ F.Q) (sz : T.card = {n}) (ch : F.chain c T) :')
        out(f'    ∃ {join(s)}, F.{P} c {join(s)} ∧ T = {st(s)} := by')
        out('  let p := T.orderEmbOfFin sz')
        for i in range(n):out(f'  have m{i} : p {i} ∈ T := orderEmbOfFin_mem T sz {i}')
        for i in range(n-1):out(f'  have l{i} : p {i} < p {i+1} := p.strictMono (by decide)')
        out(f'  have h : F.{P} c '+join(f'(p {i})' for i in range(n))+' :=')
        out('    ⟨'+','.join(f'hs m{i}' for i in range(n))+','+','.join(f'l{i}' for i in range(n-1))+',')
        out('      '+',\n      '.join(f'ch _ m{i} _ m{i+1} _ m{i+2} l{i} l{i+1}' for i in range(n-2))+'⟩')
        out('  refine ⟨'+','.join('p '+str(i) for i in range(n))+',h,?_⟩')
        out('  symm\n  refine eq_of_subset_of_card_le ?_ (by rw [h.card,sz])')
        out('  exact '+('(insert_subset m0 '+''.join(f'(insert_subset m{i} ' for i in range(1,n-1))+f'(singleton_subset_iff.mpr m{n-1})'+')'*(n-1))+'\n')
out('end ES7.Frame')
(Path(__file__).resolve().parents[1]/'ES7/Paths.lean').write_text('\n'.join(lines)+'\n')
