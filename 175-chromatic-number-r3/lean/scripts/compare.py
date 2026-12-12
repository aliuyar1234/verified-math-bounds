"""Cross-check every transcribed monomial against the published independent reader.
Run with the read-only directory containing independent.py and record.json.
This script is for provenance. Lean checks the real function in the generated files.
"""
import hashlib
import importlib.util
import re
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

sys.dont_write_bytecode = True
src = Path(sys.argv[1])
raw = src/'record.json'
assert hashlib.sha256(raw.read_bytes()).hexdigest() == '7eb5fea24aa9d011316a80be6042d9242eff58a803b859dba8fe5a98a7434abb'
spec = importlib.util.spec_from_file_location('reference',src/'independent.py')
ref = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ref)
K, C, R, V, D, deriv, gamma = ref.read(raw, Fraction(1241,10000))
assert (K, D, gamma) == (48250630394, 10**12, 3136164011)
expect = Counter()
for d, c in C.items():
    expect['scalar',d] += c
for degree,(matrix,row) in enumerate(zip(V,deriv)):
    f = -2*degree-1
    for i,r in enumerate(R):
        for j,s in enumerate(R):
            expect['pair',degree,max(r,s),min(r,s)] += f*matrix[i][j]
        expect['mixed',degree,r] += 2*f*row[i]
    expect['square',degree] += f*row[-1]
got = Counter()
base = Path(__file__).resolve().parents[1]/'Track175'/'Data'
for bank in sorted(base.glob('Bank*.lean')):
    for line in bank.read_text().splitlines():
        if line.startswith('  (.'):
            kind, indices, coeff = re.fullmatch(r'  \(\.(\w+) ([\d ]+), (-?\d+)\)[,\]]',line).groups()
            args = list(map(int,indices.split()))
            if kind=='pair':
                args[1:] = sorted(args[1:],reverse=True)
            got[(kind,*args)] += int(coeff)
assert got == expect
print(len(got),'nonzero signed monomials match, including all radii, degrees, and derivatives.')
