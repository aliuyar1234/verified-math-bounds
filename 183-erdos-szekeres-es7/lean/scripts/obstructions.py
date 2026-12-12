"""Generate ordinary Lean deductions for the four small order obstructions."""
from pathlib import Path
import sys, inspect, itertools
sys.dont_write_bytecode = True
sys.path.insert(0,sys.argv[1])
import r2_four as four, r2_trailing as trailing
comb=itertools.combinations
out=[]
def emit(s):out.append(s)
def name(a):return 'x'+str(a)
def names(t):return ' '.join(map(name,t))
def side(c):return 'true' if c==1 else 'false'
def tri(t):return 't'+'_'.join(map(str,t))
def turn(t,c):return 'F.turn '+side(c)+' '+names(t)
def pairs(s):return zip(s,s[1:])
def steps(s):return [tuple(s[i:i+3]) for i in range(len(s)-2)]
def bounds(s):
    for i,j in pairs(s):yield le[i,j]
def setup(title,chains,neg,edges):
    global le,mem,signs,proven,src,used
    le={};mem={};signs={};proven={};src={};used=set()
    allv=list(dict.fromkeys(i for s in edges for i in s))
    emit(f'\ntheorem {title} (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S)\n    {{{names(allv)} : ℝ}}')
    for idx,chain in enumerate(chains):
        h='p'+str(idx)
        emit(f'    ({h} : F.Path{len(chain)} true {names(chain)})')
        keys='abdefg'
        for i,k in enumerate(chain):
            mem[k]=h+'.m'+keys[i]
            if i:le[chain[i-1],k]=h+'.l'+keys[i-1:i+1]
        for t in comb(chain,3):
            signs[t]=1; src[t]=(h,chain)
    for i in allv:
        if i not in mem:
            mem[i]='m'+str(i)
            emit(f'    ({mem[i]} : {name(i)} ∈ F.Q)')
    for edge in edges:
        for i,j in pairs(edge):
            if (i,j) not in le:
                key='l'+str(i)+'_'+str(j)
                le[i,j]=key
                emit(f'    ({key} : {name(i)} < {name(j)})')
    for j in allv:
        for i in allv:
            for k in allv:
                if (i,k) not in le and (i,j) in le and (j,k) in le:
                    le[i,k]='('+le[i,j]+'.trans '+le[j,k]+')'
    neg=tuple(neg)
    emit(f'    ({tri(neg)} : {turn(neg,-1)}) : False := by')
    signs[neg]=-1;proven[neg]=tri(neg)
def use(t,c):
    assert signs[t]==c,(t,c)
    used.add(t)
    if t not in proven:
        h,chain=src[t]
        def memp(i):
            p=chain.index(i)
            u='(mem_insert_self _ _)' if p+1<len(chain) else '(mem_singleton_self _)'
            return '(mem_insert_of_mem '*p+u+')'*p
        args=' '.join('_ '+memp(i) for i in t)
        emit(f'  have {tri(t)} := {h}.chain {args} '+' '.join(bounds(t)))
        proven[t]=tri(t)
    return proven[t]
def prove(t,c,why):
    assert t not in signs
    emit(f'  have {tri(t)} : {turn(t,c)} := by')
    emit(f'    rcases turn_cases gp {side(c)} '+' '.join([mem[i] for i in t]+list(bounds(t)))+' with pos | bad')
    emit('    · exact pos')
    emit('    exact ('+why+').elim')
    signs[t]=c;proven[t]=tri(t)
def path(c,s):
    data=[mem[i] for i in s]+list(bounds(s))+[use(t,c) if t in signs else 'bad' for t in steps(s)]
    return f'(show F.Path{len(s)} {side(c)} {names(s)} from ⟨'+','.join(data)+'⟩)'
def clash(c,s,other=None):
    if not other:return 'clash'+str(len(s))+' avoid '+path(c,s)
    if len(s)<len(other):return clash(-c,other,s)
    return 'clash'+str(len(s))+str(len(other))+' avoid '+path(c,s)+' '+path(-c,other)
def forbid(c,s,other=None):
    missing=[(t,c) for t in steps(s) if t not in signs]
    if other:missing.extend((t,-c) for t in steps(other) if t not in signs)
    (t,d),=missing
    prove(t,-d,clash(c,s,other))
def deduce(group,skip,c):
    ts=list(comb(group,3));del ts[skip]
    arg=[use(t,d) if t in signs else 'bad' for t,d in zip(ts,[c,-c,c])]
    ((missing,mc),)=[(t,d) for t,d in zip(ts,[c,-c,c]) if t not in signs]
    pre=['skip_left','join','join','skip_right'][skip]
    suf=['','.2','.1',''][skip]
    inp=' '.join([mem[i] for i in group]+list(bounds(group))+[arg[0],arg[2]])
    why=f'({pre} {inp}){suf}.flip {arg[1]}'
    prove(missing,-mc,why)
def packet(a,b,d,k,c):
    group=(a,b,d,k)
    ts=list(comb(group,3)); targets={}
    for i in range(4):
        seq=ts[:i]+ts[i+1:]
        unknown=[t for t in seq if t not in signs]
        if len(unknown)!=1: continue
        x,y,z=[signs.get(t,-c) for t in seq]
        if x==z and x!=y: targets[unknown[0]]=(i,x)
    assert targets
    for i,x in targets.values():deduce(group,i,x)
def rules(chains,neg,corrupt):
    setup('four_cups' if len(chains)==4 else 'last_gap',chains,neg,[tuple(range(24))])
    return signs,steps,use,forbid,packet
def finish(c,s,other=None):
    result=clash(c,s,other)
    emit('  exact '+result)
emit('''import ES7.PathRules

/-! Generated from the short implication sequences. All geometric side conditions
and every local deduction are checked in these four proof terms. -/
noncomputable section
namespace ES7.Frame
open Finset
variable {S : Finset Point} {F : Frame S}
set_option maxHeartbeats 2000000
''')
four.rules=rules
four.four_cups()
finish(1,(4,5,6,7,8,10),(4,9,10))
four.last_gap()
finish(-1,(6,7,14,15,20,21))
# Replay the short published programs against the term emitter.
src0=inspect.getsource(trailing.three_trailing)
body=src0[src0.index("    forbid(1, 'XABRklm')"):src0.index('    for triple, value in turns(color, final):')]
for early in [False,True]:
    chains=('X1234A','X1234B','4pquvw','Rijklm','Tdefgh','XABRS','XABRT','XABST')
    setup('trailing_early' if early else 'trailing_late',chains,'RST',
        ['X1234pquvwABRSTdefgh','Rijklm','Tk' if early else 'kT'])
    scope=dict(forbid=forbid,packet=deduce,early=early)
    import textwrap
    exec(textwrap.dedent(body),scope)
    finish(scope['color'],scope['final'])
emit('\nend ES7.Frame')
# The early order only needs a subset of the shared hypotheses.
start = next(i for i,s in enumerate(out) if s.startswith('\ntheorem trailing_early'))
for i in range(start,len(out)):
    for key in ['p0','p1','p2','p4','lw_A']:
        out[i]=out[i].replace('('+key+' :','(_'+key+' :')
(Path(__file__).resolve().parents[1]/'ES7/Obstructions.lean').write_text('\n'.join(out)+'\n')
