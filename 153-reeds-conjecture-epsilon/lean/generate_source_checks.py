"""Connect decoded witness keys to the graph evaluators and certify the square moment cache."""
import base64
from collections import defaultdict
import json
from pathlib import Path
import sys
import zlib
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent))
import verify_r2 as r

def put(name,lines):
    (ROOT/'ReedConjecture'/f'{name}.lean').write_text('\n'.join(lines)+'\n')

def key(k):
    tag=k[0]
    if tag.startswith('g'):
        n=int(tag[1:])
        return '.offer '+({1:'.first',2:'.second'}.get(n,f'(.hermite .n{n-3})'))
    if tag in ('q','Q'):
        return f'.square {k[1]} {k[2]} {100 if tag=="q" else 1000} ['+','.join(map(str,k[3]))+']'
    if tag=='s': return '.sparse '+' '.join(map(str,k[1:]))
    if tag.startswith('d'):
        tag=tag[1:]
        sel=f'(.degree {k[1]} {str(bool(k[2])).lower()})'
        tail=k[3:]
    else:
        sel='(.pattern '+' '.join(map(str,k[1:4]))+')'
        tail=k[4:]
    if tag=='h': return f'.hereditary {sel} {tail[0]}'
    flags=('false false false' if tag=='j' else ' '.join(str(bool(v)).lower() for v in tail[1:])+' true')
    return f'.split {sel} {tail[0]} {flags}'

def gram_data(keys):
    sq=[k for k in keys if k[0] in ('q','Q')]
    roots=sorted({(k[1],k[2]) for k in sq})
    groups=r.r.orbit_partition()
    nums=defaultdict(lambda:defaultdict(int))
    for i,grp in enumerate(groups):
        for m in grp:
            for t in (0,2,4):
                bits=tuple(r.r.BIT[a,b] for a,b in r.r.EDGES if a<t and b<t)
                rt=r.r.encode(m,bits)
                if (t,rt) not in roots: continue
                a=r.r.square_code(m,t,0); b=r.r.square_code(m,t,1)
                nums[t,rt,a,b][i]+=720//len(grp)
    return roots, nums

def main():
    z,keys,ii,gen=json.loads(zlib.decompress(base64.b85decode(r.DATA)))
    if '--pilot' in sys.argv:
        lines=['import ReedConjecture.GraphRows','import ReedConjecture.Tables','namespace Reed.Bitmap','set_option maxHeartbeats 0','set_option maxRecDepth 8192']
        for i in [50,4,0]:
            lines.extend([f'def pilotKey{i} : Flags.Key := {key(keys[i])}',f'theorem pilotRow{i} : rowAgrees row{i} pilotKey{i} gram = true := by decide +kernel'])
        put('Pilot',lines+['end Reed.Bitmap'])
        return
    roots,nums=gram_data(keys)
    files=[]
    for t,rt in roots:
        rows=[(a,b,cs) for (u,r,a,b),cs in nums.items() if u==t and r==rt]
        rows.sort()
        name=f'Gram{t}_{rt}'
        files.append(name)
        lines=['import ReedConjecture.GraphRows','namespace Reed.Bitmap','set_option maxHeartbeats 0','set_option maxRecDepth 8192']
        # Sparse counts use 192-bit places. Most four-root cells involve just two graph types.
        lines+=[f'def gramTable{t}_{rt} : List (Nat × Nat × Nat) := [']
        for a,b,cs in rows:
            val=' + '.join(f'({v} <<< {192*i})' for i,v in sorted(cs.items()))
            lines.append(f'  ({a},{b},{val}),')
        lines+= [']',f'theorem gramTable{t}_{rt}_valid : gramTable{t}_{rt}.all (fun (a,b,v) => v == gram {t} {rt} a b) = true := by decide +kernel','end Reed.Bitmap']
        put(name,lines)
    ls=[f'import ReedConjecture.{name}' for name in files]+['namespace Reed.Bitmap','def gramTable : Nat → Nat → List (Nat × Nat × Nat)']
    for t,rt in roots:ls.append(f'  | {t},{rt} => gramTable{t}_{rt}')
    ls+= ['  | _,_ => []','def cachedGram (t rt a b : Nat) := match (gramTable t rt).find? (fun (x,y,_) => x==a && y==b) with | some q => q.2.2 | none => gram t rt a b','end Reed.Bitmap']
    ls.pop()
    ls += ['theorem gramTable_valid (t rt : Nat) : (gramTable t rt).all (fun (a,b,v) => v == gram t rt a b) = true := by',
           '  unfold gramTable', '  split']
    ls += [f'  next => exact gramTable{t}_{rt}_valid' for t,rt in roots]
    ls += ['  next => rfl',
           'theorem cachedGram_correct (t rt a b : Nat) : cachedGram t rt a b = gram t rt a b := by',
           '  unfold cachedGram', '  split', '  next q h =>',
           '    obtain ⟨x,y,v⟩ := q',
           '    have eq := List.find?_some h',
           '    have valid := List.all_eq_true.mp (gramTable_valid t rt) _ (List.mem_of_find?_eq_some h)',
           '    simp at eq valid', '    obtain ⟨rfl,rfl⟩ := eq', '    exact valid',
           '  next => rfl','end Reed.Bitmap']
    put('GramCache',ls)
    # All published matrix cells in each of the used root types exist for both canonical flags.
    cases=[]
    for k in range(0,len(keys),64):
        name=f'Source{k//64:02}';cases.append(name)
        lines=['import ReedConjecture.Matrix','import ReedConjecture.Tables','namespace Reed.Bitmap','set_option maxHeartbeats 0','set_option maxRecDepth 8192']
        for i in range(k,min(len(keys),k+64)):
            lines.append(f'def key{i} : Flags.Key := {key(keys[i])}')
            lines.append(f'theorem row{i}_agrees : matchesRow row{i} key{i} = true := by decide +kernel')
        put(name,lines+['end Reed.Bitmap'])
    put('Sources',[f'import ReedConjecture.{n}' for n in cases])

def attachment():
    _,keys,intervals,generic=json.loads(zlib.decompress(base64.b85decode(r.DATA)))
    ls=['import ReedConjecture.Sources','import ReedConjecture.Witnesses',
        'namespace Reed.Provenance','open Bitmap Flags','set_option maxRecDepth 8192',
        'structure Checked where','  row : Row','  key : Key','  agrees : matchesRow row key = true',
        'def permittedSparse (percent : Nat) (k : Key) : Bool :=','  match k with',
        '  | .offer _ | .square .. => true','  | .sparse _ _ s => s == percent','  | _ => false']
    for i in range(len(keys)):
        ls.append(f'def checked{i} : Checked := ⟨row{i},key{i},row{i}_agrees⟩')
    for j,ws in enumerate([w for _,_,w in intervals]+[w for _,w in generic]):
        value=','.join(f'(checked{i},{w})' for i,w in ws)
        ls.append(f'def source{j} : List (Checked × Nat) := [{value}]')
        ls.append(f'theorem attachment{j} : source{j}.map (fun (c,m) => (c.row,m)) = witness{j}.rows := rfl')
        if j>=31:
            ls.append(f'theorem compatible{j} : source{j}.all (fun (c,_) => permittedSparse {generic[j-31][0]} c.key) = true := by decide +kernel')
    put('Provenance',ls+['end Reed.Provenance'])

if __name__=='__main__':
    if '--attachment' not in sys.argv: main()
    if '--pilot' not in sys.argv: attachment()

