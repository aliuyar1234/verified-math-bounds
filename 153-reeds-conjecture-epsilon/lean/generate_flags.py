"""Generate the accelerators for the graph-side verifier, independently replayed in Lean."""
import sys
import itertools
from pathlib import Path
from collections import defaultdict
from fractions import Fraction as F
import base64,zlib,json
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent))
import verify_r2 as r

def put(name,lines):
    (ROOT/'ReedConjecture'/f'{name}.lean').write_text('\n'.join(lines)+'\n')

def main():
    groups=r.r.orbit_partition()
    reps=[g[0] for g in groups]
    put('Partition',['import ReedConjecture.Orbit','namespace Reed.Six','set_option maxRecDepth 8192','set_option maxHeartbeats 0','def representatives : List Nat := ['+','.join(map(str,reps))+']','theorem orbit_partition : representatives.length = 156 ∧ partitionCheck (representatives.map orbit) = true := by decide +kernel','end Reed.Six'])
    def perms(vs):
        if not vs: return [()]
        return [s[:i]+(vs[0],)+s[i:] for s in perms(vs[1:]) for i in range(len(s)+1)]
    ps=perms(tuple(range(6)))
    lines=['import ReedConjecture.Bitmap','namespace Reed.Bitmap','set_option maxRecDepth 8192','set_option maxHeartbeats 0']
    for e,(i,j) in enumerate(r.r.EDGES):
        pat=[r.r.BIT[tuple(sorted((p[i],p[j])))] for p in ps]
        data=sum(sum((1<<idx) for idx,b in enumerate(pat) if rep&b)<<(1024*k) for k,rep in enumerate(reps))
        lines.append(f'def edge{e} : Nat := 0x{data:x}')
        lines.append(f'theorem edge{e}_valid : edge{e} = edgePlane {i} {j} := by decide +kernel')
    lines+=['def ep (i j : Nat) : Nat :=','  match Six.edgeIndex i j with']
    lines+= [f'  | {e} => edge{e}' for e in range(15)]+['  | _ => 0','end Reed.Bitmap']
    put('EdgePlanes',lines)
if __name__=='__main__':main()

