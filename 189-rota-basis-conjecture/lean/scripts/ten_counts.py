from translate import make,r
from pathlib import Path
g=make('repair-three')
gates={v:p for p,v in g.gates.items()}
out=['''import Rota.Repair.ThreeGates
import Rota.TwoSpecial

/- Counter verification by induction along the gate graph.
Each auxiliary value has a numerical bound or its complement. -/
namespace Rota.Fifteen.Repair
open Three
open Two (wt total tally ob oz tally_eq)

theorem unit_le (p : Prop) : wt p ≤ 1 := by unfold wt; split <;> decide

''']
for flat,target,num in [(6,8,5162),(14,5,5233),(22,5,5298),(30,4,5335)]:
    seq=[flat|a for a in r.bits(992|31744)]
    vals=[g.local_atoms[s] for s in seq]
    def sumname(n):
        return f'v{flat}_{n} I'
    def prop(n,j):
        return f'p{flat}_{n}_{j}'
    bits={}
    def bit(n,j):
        if (n,j) in bits: return bits[n,j]
        v=r.count_bit(g,vals[:n],j)
        bits[n,j]=v
        return v
    def threshold(n,j):
        v=bit(n,j)
        if n==1: return f'I {seq[0]} ↔ 1 ≤ {sumname(1)}'
        return f'g{abs(v)} I ↔ '+(f'{j} ≤ {sumname(n)}' if v>0 else f'{sumname(n)} < {j}')
    for n,z in enumerate(seq,1):
        previous=(sumname(n-1)+' + ') if n>1 else ''
        out.append(f'noncomputable def v{flat}_{n} (I : Test) := {previous}wt (I {z})\n')
        out.append(f'theorem b{flat}_{n} (I : Test) : {sumname(n)} ≤ {n} := by\n')
        if n==1: out.append('  exact unit_le _\n')
        else: out.append(f'  exact Nat.add_le_add (b{flat}_{n-1} I) (unit_le _)\n')
        for j in range(max(1,target-(10-n)),min(n,target)+1):
            v=bit(n,j)
            out.append(f'theorem {prop(n,j)} (I : Test) : {threshold(n,j)} := by\n')
            if n==1:
                out.append(f'  by_cases a : I {z} <;> simp [v{flat}_1,wt,a]\n')
                continue
            aux=[f'g{abs(v)}']
            prev=[]
            if j<n: prev.append(prop(n-1,j))
            if j>1: prev.append(prop(n-1,j-1))
            if j<n and j>1:
                x=bit(n-1,j)
                y=bit(n-1,j-1)
                plus=g.gates[tuple(sorted((-y,-vals[n-1])))]
                assert v==g.gates[tuple(sorted((x,-plus)))]
                aux.append(f'g{plus}')
            out.append(f'  have bound := b{flat}_{n-1} I\n' if j==n else '')
            out.append(f'  simp only [{", ".join(aux+prev)}, v{flat}_{n}]\n')
            out.append(f'  by_cases h : I {z}\n  · rw [show wt (I {z}) = 1 by simp [wt,h]]; grind\n  rw [show wt (I {z}) = 0 by simp [wt,h]]; grind\n')
    assert bit(10,target)==num and g.n==5608
    out.append(f'''theorem check{flat} (I : Test)
    (h : {target} ≤ tally (ob I {flat}) + tally (oz I {flat})) : g{num} I := by
  apply ({prop(10,target)} I).mpr
  rw [tally_eq,tally_eq] at h
  simp only [total,Nat.add_assoc] at h
  simp only [{','.join(f'v{flat}_{n}' for n in range(1,11))},Nat.add_assoc]
  exact h

''')
Path('Rota/Repair/TenCounts.lean').write_text(''.join(out)+'end Rota.Fifteen.Repair\n')
