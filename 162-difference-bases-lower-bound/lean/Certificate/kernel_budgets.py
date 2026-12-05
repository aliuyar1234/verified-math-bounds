"""Supply rational ceiling witnesses for the general-frequency spectral bounds."""
from fractions import Fraction
from math import factorial, isqrt
from pathlib import Path
import json
import sys

sys.dont_write_bytecode = True
from kernel_inputs import track, rational, write_changed
import support_r3
import pruned_r3
import verify_r1

precision = 10**22
trial = verify_r1.TH


def mode_bounds(freqs, m):
    rows = []
    pi_lo = Fraction(314159265358979323846,10**20)
    for f in sorted(freqs):
        turns = (f+pi_lo)//(2*pi_lo)
        z = f-2*turns*pi_lo
        approx = sum((-1)**k*z**(2*k+1)/factorial(2*k+1) for k in range(20))
        upper = approx+abs(z)**40/factorial(40)+Fraction(2*turns,10**20)
        squared = 1-2*m+2*m*upper/f
        witness = isqrt(squared.numerator*precision**2//squared.denominator)+1
        rows.append((f,turns,witness))
    return rows


def main():
    overlap = json.loads((track/'overlap_kernels_r3.json').read_text())
    line_freqs = {Fraction(t,4) for t,_ in pruned_r3.ROWS[1:]} | {Fraction(t,4) for _,_,rows in overlap for t,_ in rows}
    support = json.loads((track/'support_kernels_r3.json').read_text())
    support_freqs = {support_r3.frequencies(t)[0] for _,rows in support for t,_,_ in rows if t != -1}
    base = track/'lean'/'DiffBases'
    for family,freqs,m in [('Line',line_freqs,Fraction(4000000,9737931)),('Support',support_freqs,Fraction(10000,24347)),
                           ('Periodic',{k*trial for k in range(2,13)},Fraction(4000000,9737931))]:
        rows = mode_bounds(freqs,m)
        name = family.lower()+'Budget'
        source = 'import DiffBases.ModeBudget\n\nnamespace DiffBases.KernelGrid.Data\n\n'
        source += f'def {name} : List ModeBudget := [\n'
        source += ',\n'.join(f'  ⟨{rational(f)}, {k}, {u}/{precision}⟩' for f,k,u in rows)+']\n\n'
        source += 'set_option maxHeartbeats 0 in\nset_option maxRecDepth 8192 in\n'
        source += f'theorem {name}_sound : {name}.all (fun v ↦ v.check {rational(m)}) = true := by decide +kernel\n'
        source += '\nend DiffBases.KernelGrid.Data\n'
        write_changed(base/(family+'ModeData.lean'),source)


if __name__ == '__main__':
    main()
