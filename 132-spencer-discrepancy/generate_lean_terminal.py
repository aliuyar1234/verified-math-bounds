"""Generate chord/tangent certificates for the continuum of terminal row probabilities."""

from argparse import ArgumentParser
from bisect import bisect_right
from fractions import Fraction as Q
from math import lcm
from pathlib import Path
import r2_cert as src
from generate_lean_cells import CHUNK
from generate_lean_moments import rat

ROOT = Path(__file__).resolve().parent / "lean" / "SpencerDiscrepancy" / "TerminalData"
UNIT = 10**10


def floor(x):
    return Q(x*UNIT//1,UNIT)


def ceil(x):
    return -floor(-x)


def log_bounds(x):
    assert x>=1
    k=(x//1).bit_length()-1
    m=x/2**k
    t=(m-1)/(m+1)
    poly=2*sum(t**(2*i+1)/(2*i+1) for i in range(14))
    err=2*t**29/(1-t*t)
    return (floor(k*Q(6931471805599,10**13)+poly),
            ceil(k*Q(6931471805601,10**13)+poly+err),k,m)


def log_proof(x,upper):
    lo,hi,k,m=log_bounds(x)
    if upper:
        return (f"(LogBounds.scaled (x := {rat(x)}) (m := {rat(m)}) {k} (by norm_num) (by norm_num)).2.trans "
                "(by norm_num [LogBounds.poly,LogBounds.err,LogBounds.ratio,Finset.sum_range_succ])")
    return (f"le_trans (by norm_num [LogBounds.poly,LogBounds.ratio,Finset.sum_range_succ]) "
            f"(LogBounds.scaled (x := {rat(x)}) (m := {rat(m)}) {k} (by norm_num) (by norm_num)).1")


def export(name,p,params,D,sample):
    out=ROOT/name
    out.mkdir(parents=True,exist_ok=True)
    s0,s1,eta,caps=params
    q=src.backward_clock(s0,s1)
    R,Rh=src.sqrt_bounds(q,12)
    root1=src.sqrt_bounds(s1-1,12)[0]
    offset=ceil(p.V/root1-D)
    path="Cells."+name
    ns="SpencerDiscrepancy.TerminalData."+name
    total=(len(p.pieces)+CHUNK-1)//CHUNK
    scale=lcm(*(x.denominator for row in p.pieces for x in row),
              *(x.denominator for x in (p.end,p.s,p.B,p.V,p.Z)))
    def zz(x):
        y=x*scale
        assert y.denominator==1
        return str(y.numerator)
    cache={}
    def price(x):
        if x in cache:
            return cache[x][0]
        z=q*x
        if z<=p.a:
            lo,hi,k,m=log_bounds(p.a/z)
            L=floor(R*(p.T+2/p.V+lo/p.V))
            info=("log",lo)
        elif z>p.end:
            r=src.sqrt_bounds(p.end*z,12)[0]
            L=floor((2*p.s*r-p.B)/(Rh*x))
            info=("tail",r)
        else:
            j=bisect_right(p.knots,z)-1
            L=floor(p.quadratic(z)[0]/(Rh*x))
            info=("cell",j)
        cache[x]=(L,info)
        return L
    best=None
    for i,lam in enumerate(src.TEMPERATURES):
        if lam*R < p.V:continue
        for j in range(1,81):
            x=Q(1,2**j)
            if q*x<=p.a and offset+(s0*caps[i]+log_bounds(1/x)[1])/lam<=price(x):
                cand=(j,i,x)
                best=cand if best is None else min(best,cand)
                break
    tiny_j,tiny_i,tiny=best
    leaves=[]
    def walk(l,h):
        m=(l+h)/2
        H=log_bounds(1/m)[1]
        val,i=min((max(offset+(s0*caps[i]+H-1+m/x)/lam-price(x) for x in (l,h)),i)
                  for i,lam in enumerate(src.TEMPERATURES))
        if val<=0:
            leaves.append((l,h,m,H,i))
        else:
            walk(l,m);walk(m,h)
    for j in reversed(range(tiny_j)):
        walk(Q(1,2**(j+1)),Q(1,2**j))
    points=sorted({x for l,h,*_ in leaves for x in (l,h)})
    ix={x:i for i,x in enumerate(points)}
    print(name,len(points),"endpoints",len(leaves),"finite intervals, tail starts at 2^-",tiny_j,flush=True)
    simp=f"Profile.{name}, Profile.S, budget, V, Z, a, U, Profile.slope, curv, value, coord, lastSlope, {path}.params, {path}.Block000.start, {path}.Block{total-1:03}.stop"
    common="open SpencerDiscrepancy.Profile SpencerDiscrepancy.Terminal SpencerDiscrepancy.Cells\n"
    (out/"Parameters.lean").write_text(f"""import SpencerDiscrepancy.Terminal
import SpencerDiscrepancy.LogBounds
import SpencerDiscrepancy.WallData.{name}.Lift
import SpencerDiscrepancy.MomentData.{name}

namespace {ns}

{common}
noncomputable def clock : ℝ := {rat(q)}
noncomputable def residual : ℝ := {rat(s0)}
noncomputable def offset : ℝ := {rat(offset)}
noncomputable abbrev profile := Profile.{name}

theorem rootLo : ({rat(R)} : ℝ) ≤ Real.sqrt clock := by
  apply Real.le_sqrt_of_sq_le
  norm_num [clock]

theorem rootHi : Real.sqrt clock ≤ ({rat(Rh)} : ℝ) := by
  apply (Real.sqrt_le_iff).mpr
  norm_num [clock]

theorem offset_bound : V profile/Real.sqrt ({rat(s1)}-1)-{rat(D)} ≤ offset := by
  have hr : ({rat(root1)} : ℝ) ≤ Real.sqrt ({rat(s1)}-1) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  have hv : V profile = {rat(p.V)} := by norm_num [profile,{simp}]
  rw [hv]
  have h := div_le_div_of_nonneg_left (show 0 ≤ ({rat(p.V)} : ℝ) by norm_num)
    (show (0 : ℝ) < {rat(root1)} by norm_num) hr
  norm_num [offset] at *
  linarith

end {ns}
""")
    GROUP=6
    for start in range(0,len(points),GROUP):
        body=[f"import {ns}.Parameters\n\n/-! Lower regularizer prices at rational probability endpoints. -/\n\nnamespace {ns}\n\n{common}"]
        for j,x in enumerate(points[start:start+GROUP],start):
            L,(mode,datum)=cache[x]
            body.append(f"""theorem cost{j} : ({rat(L)} : ℝ) ≤ regularizer profile (clock*{rat(x)})/(Real.sqrt clock*{rat(x)}) := by""")
            if mode=="log":
                arg=p.a/(q*x)
                body.append(f"""  have hl : ({rat(datum)} : ℝ) ≤ Real.log {rat(arg)} := {log_proof(arg,False)}
  have harg : a profile/(clock*{rat(x)}) = {rat(arg)} := by norm_num [clock,profile,{simp}]
  rw [← harg] at hl
  apply le_trans _ (lower_of_log valid{name} (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,{simp}]) (by norm_num) rootLo hl (by norm_num [profile,{simp}]))
  norm_num [profile,{simp}]""")
            elif mode=="tail":
                body.append(f"""  apply lower_of_tail valid{name} (by norm_num [clock]) (by norm_num)
    (by norm_num [clock,profile,{simp}]) (by norm_num) rootHi (r := {rat(datum)})
  · apply Real.le_sqrt_of_sq_le
    norm_num [clock,profile,{simp}]
  · norm_num [profile,{simp}]""")
            else:
                X,F,P,G,H=p.pieces[datum]
                nX,nF,nP=src.advance(X,F,P,G,H)
                bl,jj=divmod(datum,CHUNK); blk=f"{path}.Block{bl:03}"
                body.append(f"""  let k : Knot := ⟨{zz(X)}, {zz(F)}, {zz(P)}⟩
  let c : Step := ⟨{zz(G)}, ⟨{zz(nX)}, {zz(nF)}, {zz(nP)}⟩⟩
  have hm : InCell k c {blk}.start {blk}.steps := mem_of_lookup (i := {jj}) (by dsimp only [k,c]; decide)
  apply lower_of_value (by norm_num [clock]) (by norm_num) (by norm_num) rootHi
  rw [(at_cell valid{name} (WallData.{name}.lift{bl} hm) (z := clock*{rat(x)})
    (by norm_num [clock,profile,k,c,{simp}]) (by norm_num [clock,profile,k,c,{simp}])).1]
  norm_num [cellValue,clock,profile,k,c,{simp}]""")
            body.append("")
        (out/f"Costs{start//GROUP:02}.lean").write_text("\n".join(body)+f"\nend {ns}\n")
        if sample:return
    goal=f"∃ i : Fin 17, price profile clock offset residual (MomentData.{name}.costs i) (MomentData.{name}.temperatures i) x"
    groups=[]
    for start in range(0,len(leaves),GROUP):
        group=leaves[start:start+GROUP]
        imports=sorted({ix[x]//GROUP for l,h,*_ in group for x in (l,h)})
        body=[*(f"import {ns}.Costs{i:02}" for i in imports),f"\nnamespace {ns}\n\n{common}"]
        for j,(l,h,m,H,i) in enumerate(group,start):
            lam=src.TEMPERATURES[i]; cap=caps[i]
            body.append(f"""theorem leaf{j} : ∀ x ∈ Set.Icc ({rat(l)} : ℝ) {rat(h)}, {goal} := by
  intro x hx
  refine ⟨{i}, ?_⟩
  change price profile clock offset residual {rat(cap)} {rat(lam)} x
  have hlog : Real.log {rat(1/m)} ≤ {rat(H)} := {log_proof(1/m,True)}
  apply interval valid{name} (a := {rat(l)}) (b := {rat(h)}) (m := {rat(m)}) (H := {rat(H)})
    (by norm_num [clock]) (by norm_num) (by norm_num) hx (by norm_num) (by norm_num)
    (by norm_num; exact hlog)
  · apply line_of_price_lower (by norm_num) cost{ix[l]}
    norm_num [line,offset,residual]
  · apply line_of_price_lower (by norm_num) cost{ix[h]}
    norm_num [line,offset,residual]
""")
        mod=f"Leaves{start//GROUP:02}"
        (out/(mod+".lean")).write_text("\n".join(body)+f"\nend {ns}\n")
        groups.append(mod)
    def join(names):
        if len(names)==1:return names[0]
        j=len(names)//2
        return f"(interval_union {join(names[:j])} {join(names[j:])})"
    cap=caps[tiny_i]; lam=src.TEMPERATURES[tiny_i]; H=log_bounds(1/tiny)[1]
    (ROOT/f"{name}.lean").write_text(
        "\n".join(f"import {ns}.{g}" for g in groups)+f"""
import SpencerDiscrepancy.Wall

/-! Terminal price for every positive probability in branch {name}. -/

namespace {ns}

{common}
theorem terminal {{x : ℝ}} (hx : 0 < x) (hx' : x ≤ 1) : {goal} := by
  by_cases h : x ≤ {rat(tiny)}
  · refine ⟨{tiny_i},?_⟩
    change price profile clock offset residual {rat(cap)} {rat(lam)} x
    apply below_tiny valid{name} (by norm_num [clock]) hx h
      (by norm_num [clock,profile,{simp}])
    · have hV : V profile = {rat(p.V)} := by norm_num [profile,{simp}]
      rw [hV,le_div_iff₀ (by norm_num)]
      apply le_trans _ rootLo
      norm_num
    · unfold price
      apply le_trans _ cost{ix[tiny]}
      have hl : Real.log {rat(1/tiny)} ≤ {rat(H)} := {log_proof(1/tiny,True)}
      norm_num [offset,residual] at *
      linarith
  · have hh : ∀ x ∈ Set.Icc ({rat(tiny)} : ℝ) 1, {goal} :=
      {join([f"leaf{i}" for i in range(len(leaves))])}
    exact hh x ⟨le_of_not_ge h,hx'⟩

end {ns}
""")


if __name__=="__main__":
    opts=ArgumentParser()
    opts.add_argument("--sample",action="store_true")
    args=opts.parse_args()
    export("A",src.leading(),src.ROUND_A,src.D_A,args.sample)
    if not args.sample:
        export("B",src.finite(),src.ROUND_B,src.D_B,False)
