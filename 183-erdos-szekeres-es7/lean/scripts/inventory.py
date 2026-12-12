"""Cross-check the case headers, row indexes, plans and input hashes."""
from pathlib import Path
import hashlib,struct,sys
d=Path('ES7/Data')
files=sorted(p for p in d.iterdir() if p.suffix in ('.bin','.idx','.terms'))
assert len(files)==63
manifest=[]
ns=nr=steps=0
for f in files:
    data=f.read_bytes()
    h=hashlib.sha256(data).hexdigest()
    manifest.append(f'{h}  {f}')
    if f.suffix!='.bin':continue
    name=f.stem
    assert h in Path(f'ES7/{name}.lean').read_text()
    i,j=struct.unpack_from('<II',data)
    assert f.with_suffix('.bin.idx').stat().st_size==4*(i+j+1)
    ins=f.with_suffix('.terms').read_text().split('\n--\n')
    assert len(ins)==2 and len(ins[1].splitlines())==i
    idx=memoryview(f.with_suffix('.bin.idx').read_bytes()).cast('I')
    b=memoryview(data).cast('I')
    offset=2
    for t in range(1,i+j+1):
        assert offset==idx[t]
        offset+=b[offset]+1
        if t>i:
            steps+=b[offset]
            offset+=1+2*b[offset]
    assert b[idx[-1]]==0 and len(b)==offset
    print(name,i,j)
    ns+=i
    nr+=j
print(f'{ns} sources, {nr} derived clauses, {steps} reasons, {sum(f.stat().st_size for f in files)} bytes')
contents='\n'.join(manifest)+'\n'
file=Path('inputs.sha256')
if sys.argv[1:]==['--write']:
    file.write_text(contents)
else:
    assert file.read_text()==contents
