"""Translate the R2 traces to compact inputs for the Lean proof generator.
Run with python3 -B scripts/translate.py from lean/. No solver required.
"""
from pathlib import Path
import zlib, sys, hashlib
from functools import lru_cache

src = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(src))
import verify_r2 as r

def make(name):
    if name.startswith('residual-'):
        i, p, q = next(u for u in r.factor_pairs() if u[0] == int(name.split('-')[1]))
        return r.residual(p, q)[0]
    if name.startswith('girth-four-'):
        return r.no_repair_high_girth(int(name[-1]))
    if name.startswith('isolated-') or name.startswith('repair-'):
        d = dict(three=3, four=4, five=5)[name.split('-')[1]]
        return (r.repair if name.startswith('repair') else r.isolated_donor)(d)
    if name.startswith('schedule-'):
        return r.rank_four_schedule(name.endswith('existence'))
    if name == 'rank-three':
        g = r.Formula()
        ge = r.rank_table(g, 9, 3, (7, 56, 448))
        for i in range(3):
            for start in (8, 64):
                g.add(ge((7 ^ (1 << i)) | (start << i), 3))
        orders = list(r.permutations(range(3)))
        for p, q in r.product(orders, repeat=2):
            g.add(*(-ge((1 << i) | (8 << p[i]) | (64 << q[i]), 3) for i in range(3)))
        assert (g.n, len(g.clauses)) == (352, 4255)
        return g
    return {'repeat': r.repeated_prefix, 'linked': r.three_rows, 'cyclic': r.two_rows,
            'three-planes': r.three_distinct_planes, 'two-defects': r.two_defects}[name]()

# Five payload bits per character, continuation at 32, no quotes or backslash.
alphabet = bytes(i for i in range(35,100) if i != 92)
@lru_cache(maxsize=None)
def num(x):
    return bytes([alphabet[x]]) if x<32 else bytes([alphabet[x%32+32]]) + num(x//32)

def translate(name):
    g = make(name)
    trace = zlib.decompress((src/'proofs_r2'/f'{name}.z').read_bytes()).splitlines()
    n = len(g.clauses)
    used = set()
    for line in trace:
        ns = list(map(int,line.split()))
        used.update(ns[ns.index(0)+1:])
    ids = sorted(i for i in used if i <= n)
    remap = [0]*(n+len(trace)+1)
    for k,i in enumerate(ids):
        remap[i] = k
    for i in range(1,len(trace)+1):
        remap[n+i] = len(ids)+i-1
    out = bytearray(num(g.n)+num(len(ids))+num(len(trace)))
    for i in ids:
        c = g.clauses[i-1]
        assert c
        out.extend(num(len(c)))
        for x in c:
            out.extend(num(2*abs(x) + (x<0)))
    pivots = 0
    endpoints = []
    for j,line in enumerate(trace):
        ns = list(map(int,line.split()))
        k = ns.index(0)
        refs = ns[k+1:]
        assert refs and all(0<i<=n+j for i in refs)
        pivots += len(refs)-1
        out.extend(num(len(refs)))
        for i in reversed(refs):
            out.extend(num(remap[i]))
        endpoints.append(len(out))
    module = ''.join(s.title() for s in name.split('-'))
    chunks = [0]
    prev = 0
    headerdata = num(g.n)+num(len(ids))+num(len(trace))
    for j,size in enumerate(endpoints):
        if size - prev > 9_000_000 and len(out)-size > 2_000_000:
            chunks.append(j+1)
            prev = size
    chunks.append(len(trace))
    ancestor = "RotaGen"
    for lo,hi in zip(chunks,chunks[1:]):
        subname = module if hi == len(trace) else module + "To" + str(hi)
        target = Path('Rota/Certificates')/(subname+'.lean')
        header = f"""import {ancestor}

/- Source: {name}.z. The inputs are the {len(ids)} cited clauses of {n},
   in increasing source order. Full trace: {len(trace)} lines, {pivots} binary resolutions. -/
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
refute {module} {lo} {hi} \""""
        data = out[:endpoints[hi-1]] if lo == 0 else headerdata+out[endpoints[lo-1]:endpoints[hi-1]]
        target.write_bytes(header.encode()+data+b'"\n')
        ancestor = 'Rota.Certificates.' + subname
    print(module, n, len(ids), len(trace), pivots, len(out), hashlib.sha256(out).hexdigest(), flush=True)

if __name__ == '__main__':
    for name in sys.argv[1:] or [t.stem for t in sorted((src/'proofs_r2').glob('*.z'),key=lambda p:p.stat().st_size)]:
        translate(name)
