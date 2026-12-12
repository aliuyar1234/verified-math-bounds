"""Combine the independently checked samples in balanced groups."""
from pathlib import Path
folder=Path(__file__).resolve().parents[1]/'Track175/Interval'
ks=list(range(1,27248,256))
def text(ks):
    s='module\n\npublic import Track175.Interval.Book\n'
    s+=''.join(f'public import Track175.Interval.Samples.S{k:05}\n' for k in ks)
    s+='''
@[expose] public section

namespace Track175.Interval.Grid
open Words Exact
set_option maxHeartbeats 0
set_option maxRecDepth 8192

'''
    def group(xs):
        nonlocal s
        k=xs[0]; n=min(27248,xs[-1]+256)-k; tag=f'{k}n{n}'
        if len(xs)==1:
            s+=f'''private theorem span{tag} : Block {k} {n} (assemble samples{k}) :=
  of_batch verified{k} (by decide +kernel)

'''
            return f'(assemble samples{k})','span'+tag,n
        m=len(xs)//2
        a,ha,na=group(xs[:m]); b,hb,nb=group(xs[m:])
        s+=f'''def word{tag} := {a} + B^{na}*{b}
theorem span{tag} : Block {k} {n} word{tag} := join {ha} {hb}

'''
        return 'word'+tag,'span'+tag,n
    group(ks)
    return s+'end Track175.Interval.Grid\n'
(folder/'BookAll.lean').write_text(text(ks))
