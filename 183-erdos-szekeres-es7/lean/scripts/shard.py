"""Generate module boundaries and offsets. These are proof construction hints."""
from pathlib import Path
from array import array
from hashlib import sha256
import sys
root = Path(__file__).resolve().parents[1]
def shard(file):
    b = memoryview(file.read_bytes()).cast('I')
    ns, nl = b[0:2]
    off = 2
    table = array('I',[0])
    cuts = [0]
    cost = 0
    for i in range(1,ns+nl+1):
        table.append(off)
        off+=b[off]+1
        if i>ns:
            cost+=b[off]
            off+=1+2*b[off]
            if cost>=1500000 and i+1500<ns+nl:
                cuts.append(i-ns)
                cost=0
    assert off==len(b)
    cuts.append(nl)
    file.with_suffix('.bin.idx').write_bytes(table)
    name = file.stem
    folder = root/'ES7'/name
    folder.mkdir(exist_ok=True)
    tag = sha256(b).hexdigest()
    prefix = f'''module
public meta import ES7.Compiler
'''
    common = f'''
-- Input and propagation plan, SHA-256 {tag}
public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
'''
    data = f'`ES7.{name} "ES7/Data/{name}.bin"'
    if len(cuts)>2:
        (folder/'Input.lean').write_text(prefix+common+f'run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.header {data}\n')
    prev = 'Input'
    for k,(a,b) in enumerate(zip(cuts,cuts[1:])):
        last = b==nl
        part = f'P{k:03}'
        f = root/'ES7'/(name+'.lean') if last else folder/(part+'.lean')
        deps = '' if len(cuts)==2 else f'public import ES7.{name}.{prev}\n'
        src = prefix+deps+common
        if len(cuts)==2:
            src+=f'run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.header {data}\n'
        src+=f'run_cmd Lean.Elab.Command.liftCoreM <| CompileRUP.shard {data} {a} {b}\n'
        f.write_text(src)
        prev = part
    print(name,len(cuts)-1)
for f in sorted((root/'ES7/Data').glob('*.bin')):
    if not sys.argv[1:] or f.stem in sys.argv[1:]: shard(f)
