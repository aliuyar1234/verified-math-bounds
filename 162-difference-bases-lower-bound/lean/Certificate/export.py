"""Export the selected witnesses and the binary subdivision, without changing R3."""
from fractions import Fraction as F
from pathlib import Path
import ast
import inspect
import sys
import textwrap

base = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(base))
from maximum_r2 import Maximum, ONE, KUP, THLO, div, divup, mul, lo
from maximum_r3 import JointMaximum
from arc_majorant_r2 import majorants
from pruned_r3 import overlap_caps, pruned_cap
from support_r3 import support_caps

def tag_returns(cls, tags):
    function = ast.parse(textwrap.dedent(inspect.getsource(cls.covers))).body[0]
    terminals = sorted((n for n in ast.walk(function) if isinstance(n, ast.Return)
                        and isinstance(n.value, ast.Constant) and n.value.value is True),
                       key=lambda n: n.lineno)
    if len(terminals) != len(tags):
        raise ValueError(f"{cls.__name__}.covers changed its return sites")
    for node, tag in zip(terminals, tags):
        if tag:
            node.value = ast.parse(tag, mode="eval").body
    bindings = dict(cls.covers.__globals__)
    # Maximum.covers runs on a view. Keep the witness outside that temporary copy.
    bindings["record"] = record
    exec(compile(ast.fix_missing_locations(ast.Module([function], [])), "<witness>", "exec"),bindings)
    cls.covers = bindings["covers"]

def record(*v):
    global hit
    hit = v
    return True

tag_returns(Maximum, ['record("empty")', 'record("mass")', 'record("single",s)'])
tag_returns(JointMaximum, ['record("peak")', 'record("mass")', 'record("local")', None,
                          'record("probe",frac,mult)'])

def tree(T,pl,ph,xl,xh,counts):
    if pl>T.u or ph<T.initial:
        return '.leaf .empty'
    ph = min(ph,T.u)
    pl = max(pl,T.initial)
    xh = min(xh, ONE-div(pl,T.at),divup(T.variance,mul(2*mul(pl,pl),T.r2)))
    if xh<xl:
        return '.leaf .empty'
    counts[0] += 1
    if T.covers(pl,ph,xl,xh):
        counts[1] += 1
        tag,*rest=hit
        if tag=='local': tag='localBound'
        if tag=="single":
            rest=[next(i for i,(s,_,_) in enumerate(T.areas) if s==rest[0])]
        h='.'+tag+(' '+' '.join(str(v) for v in rest) if rest else '')
        return f'(.leaf ({h}))'
    if (ph-pl)*3>xh-xl:
        p=(pl+ph)//2
        a,b=tree(T,pl,p,xl,xh,counts),tree(T,p,ph,xl,xh,counts)
    else:
        x=(xl+xh)//2
        a,b=tree(T,pl,ph,xl,x,counts),tree(T,pl,ph,x,xh,counts)
    return f'(.fork ({a}) ({b}))'

def format_list(v):
    return '['+', '.join('⟨'+', '.join(str(n) for n in t)+'⟩' for t in v)+']'

for kind, c, r, fac in [('Line',F('2.43448275'),F('.011'),2),
                         ('Diameter',F('2.43470'),F('.039'),1)]:
    counts=[0,0]
    rows=[]
    for i in range(50):
        l,u=F(i,50), F(i+1,50)
        polys = majorants(c,u)+overlap_caps(c) if fac==2 else []
        local = pruned_cap(c) if fac==2 else support_caps(c,u)
        T=JointMaximum(c,fac,r,l,u,0,polys,local)
        data = tree(T,T.initial,T.u,0,ONE,counts)
        fields=dict(factor=fac, radius=T.r, mass=T.m, residual=lo(T.b), target=T.target,
                    deficit=T.d, upper=T.u, extra=T.extra_u, curvature=KUP,
                    extraCurve=T.extra_k, angle=THLO, seedLow=T.initial,
                    localCaps=format_list(local), overlap=format_list(polys),
                    slopes=format_list([(s,k) for s,k,v in T.areas]))
        args='\n'.join('  '+k+' := '+str(v) for k,v in fields.items())
        ident=f'{kind.lower()}{i:02}'
        rows.append(f'def {ident} : Inputs where\n{args}\n\ndef {ident}Tree : Tree :=\n  {data}\n')
    out=Path(__file__).resolve().parents[1]/'DiffBases'/'Certificate'
    out.mkdir(exist_ok=True)
    (out/f'{kind}Data.lean').write_text('import DiffBases.Certificate.Replay\n\nnamespace DiffBases.Certificate\n\n'+'\n'.join(rows)+'\nend DiffBases.Certificate\n')
    print(kind,counts,flush=True)
