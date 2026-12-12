"""Propose the sample integers for samples.py and bernstein.py.

Run with Python, NumPy and SciPy. Write standard output to a text file
and pass that path to both generators. Lean proves an error bound for each
integer using separately generated fixed-point data. Small differences in
rounding between platforms have no role in the proof.
"""
from pathlib import Path
import re
import numpy as np
from scipy.special import spherical_jn

root = Path(__file__).resolve().parents[1]
radii = [48,78,125,203,250,375,500,625,750,875,945,978,1000,1010,1055,1125,1250,1375,1500]
coeffs = np.zeros((135,20,20))
scalar = []
for bank in sorted((root / 'Track175/Data').glob('Bank*.lean')):
    for key, args, value in re.findall(r'\(\.(\w+) ([\d ]+), (-?\d+)\)', bank.read_text()):
        degree, *rs = map(int,args.split())
        if key == 'scalar':
            scalar.append((degree,int(value)))
        else:
            i,j = ([radii.index(r) for r in rs]+[19,19])[:2]
            coeffs[degree,i,j] += int(value)
assert len(scalar) == 331
d, c = np.array(scalar).T

def proposed(k):
    t = k/2
    orders = np.arange(135)
    x = t[:,None] * np.array(radii)[None,:] / 1000
    fields = np.empty((len(t),135,20))
    fields[:,:,:19] = spherical_jn(orders[None,:,None], x[:,None,:])
    fields[:,:,19] = spherical_jn(orders[None,:],t[:,None],derivative=True)*t[:,None]
    quadratic = np.einsum('tli,lij,tlj->t',fields,coeffs,fields)
    terms = np.sinc(t[:,None]*(d/1000)[None,:]/np.pi) @ c
    return 48250630394 + 3136164011*np.cos(t) + terms + quadratic

for ks in np.array_split(np.arange(1,27248), 110):
    for x in proposed(ks):
        print(round(float(x)))
