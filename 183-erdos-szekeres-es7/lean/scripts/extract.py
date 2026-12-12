"""Regenerate retained inputs from the published generator, then slice the proof."""
import os, sys, pathlib, subprocess
P = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, sys.argv[1])
sys.dont_write_bytecode = True
import verify_r2 as vr
vr.ROOT = P.parent
exe = P / '.lake' / 'trim'
subprocess.run(['c++','-std=c++17','-O3',str(P/'scripts/trim.cpp'),'-o',str(exe)],check=True)
for name in sys.argv[2:]:
    entry = next(row for row in vr.PROOFS if row[0]+str(row[1]) == name)
    os.environ['OUTPUT'] = str(P/'ES7/Data'/(name+'.bin'))
    vr.replay([exe],entry,False)
