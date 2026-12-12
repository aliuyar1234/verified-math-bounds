import gzip, hashlib, subprocess, tempfile
from pathlib import Path
archive=Path('squares_r2.txt.gz')
s=gzip.open(archive,'rb').read()
assert hashlib.sha256(s).hexdigest()=='98bbe6216d3b4f02f7c5f92b9c71704420e1ebefe2ee6fd247aadfdbbefc3723'
v=s.splitlines(keepends=True)
assert len(v)==432385
with tempfile.TemporaryDirectory() as w:
    runs=[]
    for i in range(8):
        f=Path(w)/str(i)
        f.write_bytes(b''.join(v[i::8]))
        with f.open('rb') as lines:
            runs.append(subprocess.Popen(['./checkref'], stdin=lines, stdout=subprocess.PIPE))
    totals=[]
    for run in runs:
        out,_=run.communicate()
        assert run.returncode==0
        for line in out.decode().splitlines():
            if line.startswith('LIVE '):print(line,flush=True)
            else:
                h,*t=line.split()
                assert h=='TOTAL' and len(t)==9
                totals.append(list(map(int,t)))
    assert len(totals)==8
    print([sum(t) for t in zip(*totals)])
