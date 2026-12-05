"""Export exact rational row arrays for the Lean checker, directly from the supplied data.

An entry sums all 720 permutations of the labels, including stabilizer multiplicity.
Each integer column uses equal-width binary fields and stores its offset and divisor.
"""
from pathlib import Path
import base64
import json
import sys
import zlib
from fractions import Fraction as F
from math import lcm

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent))
import verify_r2 as r

def rat(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f'({x.numerator}/{x.denominator})'

def pack(xs):
    d = lcm(*(F(x).denominator for x in xs))
    ns = [int(x*d) for x in xs]
    off = max(0,-min(ns))
    width = max(1,max(x+off for x in ns).bit_length())
    value = sum((x+off) << (width*i) for i,x in enumerate(ns))
    return f'⟨{width},{off},{d},spaced {width} 0x{value:x}⟩' if value else f'⟨{width},{off},{d},0⟩'

def ident(tag):
    return {'0':'.zero','h':'.hereditary','u':'.partition','j':'.edges'}[tag[0]] + (' '+ ' '.join(map(str,tag[1:])) if tag[0] in ('h','u') else '')

def write(name, lines):
    (ROOT / 'ReedConjecture' / (name+'.lean')).write_text('\n'.join(lines)+'\n')

def main():
    pilot = '--pilot' in sys.argv
    z,keys,intervals,generic=json.loads(zlib.decompress(base64.b85decode(r.DATA)))
    groups=r.r.orbit_partition()
    raw,den=r.r.enumerate_coefficients(r.r.WITNESSES)
    coef=r.Coefficients(groups,raw,den)
    selected=intervals[:1] if pilot else intervals
    cases=[(F(a),F(b),F(z),ws,None) for a,b,ws in selected]
    if not pilot:
        cases += [(F(0),F(1),F(0),ws,F(n,d)) for (s,ws),(n,d) in zip(generic,[(22767117397,175000000000),(2181080783653,10**13)])]
    lines=['import ReedConjecture.Certificate','namespace Reed',f'def orbitSizes : Packed := {pack([720]*156)}']
    for i in sorted({i for *_,ws,_ in cases for i,m in ws}):
        base,anchor,wcol,tag=coef.spec(r.freeze(keys[i]))
        cols=[pack([x*720 for x in col]) for col in (base,anchor,wcol)]
        obj=str(keys[i][0].startswith('g')).lower()
        lines.append(f'def row{i} : Row := ⟨{obj},{ident(tag)},'+','.join(cols)+'⟩')
    lines+=['end Reed']
    write('Tables',lines)
    lines=['import ReedConjecture.Tables','namespace Reed','set_option maxRecDepth 10000','set_option maxHeartbeats 0']
    for j,(lo,hi,z,ws,tgt) in enumerate(cases):
        # A common exact denominator scales every orbit sum. The Lean check tests integrality.
        factors=[]
        for i,m in ws:
            b,a,w,t=coef.spec(r.freeze(keys[i]))
            cost=r.rowcost(t,lo,hi,z)
            for col,k in ((b,F(m)),(a,m*cost),(w,m*(1-lo))):
                D=lcm(*(F(x*720).denominator for x in col))
                factors.append((k/D).denominator)
        target=tgt if tgt is not None else z*hi+F(1,10**6)
        unit=lcm(*factors,target.denominator)
        lines.append(f'def witness{j} : Witness := ⟨{rat(lo)},{rat(hi)},{rat(z)},{unit},['+','.join(f'(row{i},{m})' for i,m in ws)+']⟩')
        if tgt is None:
            expr=f'checksReed orbitSizes witness{j}'
        else:
            expr=f'checksMinimum orbitSizes witness{j} {rat(tgt)}'
        lines.append(f'theorem witness{j}_verified : {expr} = true := by decide +kernel')
    lines.append('end Reed')
    write('Witnesses',lines)

if __name__ == '__main__':
    main()

