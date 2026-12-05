"""Export raw kernel coefficients and grid minima for independent checking by Lean."""
import json
import sys
from fractions import Fraction
from math import factorial
from pathlib import Path

sys.dont_write_bytecode = True
track = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(track))
import pruned_r3
import support_r3
import verify_r1


def rotation(freq, grid, precision):
    t = freq / grid
    cosine = sum((-1)**k * t**(2*k)/factorial(2*k) for k in range(11))
    sine = sum((-1)**k * t**(2*k+1)/factorial(2*k+1) for k in range(10))
    return int(precision*cosine), int(precision*sine)


def rational(q):
    q = Fraction(q)
    return str(q.numerator) if q.denominator == 1 else f'({q.numerator}/{q.denominator})'


def export(name, zero, terms, grid, precision, shift, normalization, intervals):
    columns = []
    data = []
    normarg = max(max(abs(l),abs(r)) for l,r,_ in intervals)
    for freq,c,s,amp in terms:
        a,b = rotation(freq,grid,precision)
        data.append(f'  ⟨{rational(freq)}, {c}, {s}, {rational(amp)}, ⟨{a}, {b}⟩⟩')
        x,y = precision,0
        column = []
        for _ in range(normarg+1):
            column.append((x,y))
            x,y = (x*a-y*b)//precision,(x*b+y*a)//precision
        columns.append(column)
    spec = f'def {name} : Polynomial where\n  grid := {grid}\n  precision := {precision}\n  zero := {zero}\n'
    spec += '  modes := [\n' + ',\n'.join(data) + ']\n'
    spec += f'  shift := {rational(shift)}\n  normalization := {rational(normalization)}\n\n'
    certs = []
    for left,right,level in intervals:
        def value(t):
            acc = zero*precision
            for col,(_,c,s,_) in zip(columns,terms):
                x,y = col[abs(t)]
                acc += c*x+s*(y if t>=0 else -y)
            return acc
        low = min(value(t) for t in range(left,right+1))
        certs.append(f'⟨{left}, {right}, {low}, {rational(level)}⟩')
        N = max(abs(left),abs(right))
        err = Fraction(12*N*sum(abs(c)+abs(s) for _,c,s,_ in terms),precision)
        curv = sum(v*w*w/2 for w,c,s,v in terms)
        assert Fraction(low,precision)-err-curv/(4*grid*grid) >= level*normalization-shift
    return spec + f'def {name}Intervals : List IntervalCheck := ['+', '.join(certs)+']\n'


def gather():
    zero = pruned_r3.ROWS[0][1]
    raw = [(Fraction(j,4),c,0,Fraction(abs(c))) for j,c in pruned_r3.ROWS[1:]]
    q0,weights,_ = pruned_r3.kernel()
    norm = raw[0][1]/weights[0][1]
    yield 'Pruned', 'pruned', export('pruned',zero,raw,2000,10**20,q0*norm-zero,norm,[(-2640,2640,0)])
    overlap = json.loads((track/'overlap_kernels_r3.json').read_text())
    for i,((level,z,rows),(q0,_,_)) in enumerate(zip(overlap,pruned_r3.overlap_polys())):
        raw = [(Fraction(j,4),c,0,Fraction(abs(c))) for j,c in rows]
        name = f'overlap{i+1}'
        yield 'Overlap', name, export(name,z,raw,1000,10**20,q0*level-z,level,[(-1201,1201,0),(383,1015,1)])
    support = json.loads((track/'support_kernels_r3.json').read_text())
    for i,((z,rows),(q0,amps,_)) in enumerate(zip(support,support_r3.polynomials())):
        raw = [(support_r3.frequencies(j)[0],c,s,verify_r1.sqrt_up(Fraction(c*c+s*s,10**16))*10**8)
               for j,c,s in rows]
        norm = raw[0][-1]/amps[0][1]
        name = f'support{i:02}'
        yield 'Support', name, export(name,z,raw,2000,10**22,q0*norm-z,norm,
                                      [(-(i+1)*40-2,2000-i*40+2,0)])


def write_changed(path, text):
    if not path.exists() or path.read_text() != text:
        path.write_text(text)


def main():
    grouped = {}
    for family,name,spec in gather():
        grouped.setdefault(family,[]).append((name,spec))
    dest = track/'lean'/'DiffBases'
    for family,rows in grouped.items():
        source = 'import DiffBases.GridArithmetic\n\nnamespace DiffBases.KernelGrid.Data\n\n'
        source += '\n'.join(s for _,s in rows)
        source += '\nend DiffBases.KernelGrid.Data\n'
        write_changed(dest/(family+'KernelData.lean'), source)
        checks = f'import DiffBases.{family}KernelData\n\nnamespace DiffBases.KernelGrid.Data\n\n'
        checks += 'set_option maxRecDepth 32768\nset_option maxHeartbeats 0\n\n'
        for name,_ in rows:
            checks += f'theorem {name}_nodes : {name}Intervals.all (fun t ↦ t.passes {name}) = true := by decide +kernel\n\n'
        checks += 'end DiffBases.KernelGrid.Data\n'
        write_changed(dest/(family+'KernelChecks.lean'), checks)
        parab = f'import DiffBases.{family}KernelData\nimport DiffBases.GridParameters\n\nnamespace DiffBases.KernelGrid.Data\n\n'
        parab += 'set_option maxHeartbeats 0\nset_option maxRecDepth 8192\n\n'
        for name,_ in rows:
            parab += f'theorem {name}_parameters : {name}Intervals.all (fun t ↦ t.parameters {name}) = true := by decide +kernel\n\n'
        parab += 'end DiffBases.KernelGrid.Data\n'
        write_changed(dest/(family+'KernelParameters.lean'), parab)


if __name__ == '__main__':
    main()
