"""Supply finite normalization witnesses for the two-row lemma."""
from itertools import permutations
from pathlib import Path
from translate import r

ids=r.factor_pairs()
perm=list(permutations(range(5)))
ds=[p for p in perm if all(i!=j for i,j in enumerate(p))]
base=[ids[0][1],ids[-1][1]]

def code(p):
    return sum(x << (3*i) for i,x in enumerate(p))
def pat(p,q):
    return code(p)+(code(q)<<15)
def edges(p):
    return [frozenset([i,j]) for i,j in enumerate(p)]
def score(p,q):
    a,b=edges(p),edges(q)
    return sum(min(a.count(x),b.count(x)) for x in set(a))
def labels(p):
    return [frozenset([i,j]) for i,j in enumerate(p)]
def moves(before,after,u):
    def inc(p,i):
        return frozenset(j for j,x in enumerate(p) if i in x)
    a=[inc(before,i) for i in range(5)]
    b=[frozenset(u[x] for x in inc(after,i)) for i in range(5)]
    if set(a)!=set(b): return []
    return [v for v in perm if all(a[v[i]]==b[i] for i in range(5))]
def relabel(before,after):
    for u in perm:
        for t in (0,1):
            aa=moves(before[t],after[0],u)
            if not aa: continue
            bb=moves(before[1-t],after[1],u)
            for x in aa:
                for y in bb:
                    yield code(u)+(code(x)<<15)+(code(y)<<30)+(t<<45)
def sig(sets):
    def inc(s):
        return tuple(sorted(sum(1<<j for j in range(5) if i in s[j]) for i in range(5)))
    return tuple(sorted(inc(s) for s in sets))
def catalogue():
    d={}
    for i,p,q in ids:
        for u in perm:
            def transform(p):
                return [labels(p)[u.index(j)] for j in range(5)]
            d[sig([transform(p),transform(q)])]=(i,p,q)
    return d
catalog=catalogue()
def match(before):
    i,p,q=catalog[sig(before)]
    return (pat(p,q),next(relabel(before,[labels(p),labels(q)])))
def emit():
    out=['namespace Rota.Residual.Mix\n']
    out.append('def representatives : List Nat := ['+', '.join(str(pat(p,q)) for _,p,q in ids)+']')
    out.append('def cost (w : Nat) : Nat :=')
    for i,p,q in ids:
        out.append(f'  if w == {pat(p,q)} then {score(p,q)} else')
    out.append('  6')
    out.append('def kinds : List Nat := ['+', '.join(str(code(p)) for p in base)+']')
    out.append('def derangements : List Nat := ['+', '.join(str(code(p)) for p in ds)+']')
    out.append('def reduceFirst : List (Nat × Nat × Nat) := [')
    rows=[]
    for a in ds:
        k,u=next((k,u) for k in base for u in perm if all(u[k[j]]==a[u[j]] for j in range(5)))
        rows.append(f'  ({code(a)}, {code(k)}, {code(u)})')
    out.append(',\n'.join(rows)+']')
    out.append('def reduceBoth : List (Nat × Nat × Nat × Nat) := [')
    rows=[]
    for a in base:
        for b in ds:
            w,u=match([labels(a),labels(b)])
            rows.append(f'  ({code(a)}, {code(b)}, {w}, {u})')
    out.append(',\n'.join(rows)+']')
    out.append('end Rota.Residual.Mix\n')
    Path('Rota/Mix/Cases.lean').write_text('\n'.join(out))

if __name__=='__main__':emit()
