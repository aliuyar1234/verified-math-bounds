"""Generate witnesses for the scalar wall comparisons. All arithmetic and cell lookups are replayed in Lean."""

from argparse import ArgumentParser
from bisect import bisect_right
from fractions import Fraction as Q
from math import lcm
from pathlib import Path
import r2_cert as source
from generate_lean_cells import CHUNK
from generate_lean_moments import rat

ROOT = Path(__file__).resolve().parent / "lean" / "SpencerDiscrepancy" / "WallData"


def grid(prof, heat):
    cache = {}
    leaves = []
    def walk(a,b):
        for x in (a,b):
            if x not in cache:
                cache[x] = (prof.dual_upper((heat.c-x)/source.HEAT_ROOT) +
                            prof.dual_upper((heat.c+x)/source.HEAT_ROOT))/source.HEAT_ROOT
        if heat.poly(a) + heat.slope(a)*(b-a) >= cache[b]:
            leaves.append((a,b))
        else:
            m=(a+b)/2
            walk(a,m)
            walk(m,b)
    walk(Q(0),heat.wall)
    return cache,leaves


def lifting(path, total, target):
    names=[f"{path}.Block{j:03}" for j in range(total)]
    def walk(lo,hi):
        if hi-lo==1:
            return names[lo]+".certified","h"
        mid=(lo+hi)//2
        lcert,l=walk(lo,mid)
        rcert,r=walk(mid,hi)
        return f"(Chain.append {lcert} {rcert})", (
            f"(InCell.append_left {l})" if target<mid else f"(InCell.append_right {lcert} {r})")
    return walk(0,total)[1]


def export(branch,p,h,sample):
    out=ROOT/branch
    out.mkdir(parents=True,exist_ok=True)
    ns="SpencerDiscrepancy.WallData."+branch
    path="Cells."+branch
    total=(len(p.pieces)+CHUNK-1)//CHUNK
    scale=lcm(*(q.denominator for row in p.pieces for q in row),
              *(q.denominator for q in [p.end,p.s,p.B,p.V,p.Z]))
    def zz(q):
        v=q*scale
        assert v.denominator==1
        return str(v.numerator)
    cache,leaves=grid(p,h)
    nodes=sorted(cache)
    simp=f"Profile.{branch}, Profile.S, Profile.budget, Profile.V, Profile.Z, Profile.a, Profile.U, Profile.slope, Profile.curv, Profile.value, Profile.coord, Profile.lastSlope, {path}.params, {path}.Block000.start, {path}.Block{total-1:03}.stop"
    common="open SpencerDiscrepancy.Profile SpencerDiscrepancy.Cells\n"
    blocktext=[]
    for i in range(total):
        blk=f"{path}.Block{i:03}"
        blocktext.append(f"theorem lift{i} {{k c}} (h : InCell k c {blk}.start {blk}.steps) :\n"
                         f"    InCell k c Profile.{branch}.start Profile.{branch}.steps :=\n  {lifting(path,total,i)}\n")
    (out/"Lift.lean").write_text(f"import SpencerDiscrepancy.CellLookup\n\n/-! Membership in a local block implies membership in the full profile. -/\n\nnamespace {ns}\n\n{common}\n"
                                  +"\n".join(blocktext)+f"\nend {ns}\n")
    def atom(v,name):
        val=p.dual_upper(v)
        text=f"private theorem {name} : conjugate Profile.{branch} valid{branch} {rat(v)} ≤ {rat(val)} := by\n"
        if v < p.s:
            text+=f"  rw [conjugate_tail valid{branch} (v := {rat(v)}) (by norm_num) (by norm_num [{simp}])]\n  norm_num [{simp}]\n"
        elif v>=p.pieces[0][2]:
            text+=f"  apply (conjugate_log_upper valid{branch} (v := {rat(v)}) (by norm_num [{simp}])).trans\n  norm_num [{simp},Moments.expPoly,Finset.sum_range_succ,Nat.factorial]\n"
        else:
            j=bisect_right(p.neg_slopes,-v)-1
            X,F,P,G,H=p.pieces[j]
            nX,nF,nP=source.advance(X,F,P,G,H)
            bl,jj=divmod(j,CHUNK)
            blk=f"{path}.Block{bl:03}"
            text+=f"""  let k : Knot := ⟨{zz(X)}, {zz(F)}, {zz(P)}⟩
  let c : Step := ⟨{zz(G)}, ⟨{zz(nX)}, {zz(nF)}, {zz(nP)}⟩⟩
  have hm : InCell k c {blk}.start {blk}.steps := mem_of_lookup (i := {jj}) (by
    dsimp only [k,c]
    decide)
  rw [conjugate_cell valid{branch} (lift{bl} hm) (v := {rat(v)}) (by norm_num [k,c,{simp}])
    (by norm_num [k,c,{simp}]) (by norm_num [k,c,{simp}])]
  norm_num [k,c,{simp}]
"""
        return text
    NODE_CHUNK=8
    for start in range(0,len(nodes),NODE_CHUNK):
        group=nodes[start:start+NODE_CHUNK]
        mod=f"Nodes{start//NODE_CHUNK:02}"
        lines=[f"import {ns}.Lift\nimport SpencerDiscrepancy.Wall\nimport SpencerDiscrepancy.DualAtoms\n\n/-! Rational dual bounds at heat-grid endpoints. -/\n\nnamespace {ns}\n\n{common}\n"]
        for j,y in enumerate(group,start):
            lo,hi=(h.c-y)/source.HEAT_ROOT,(h.c+y)/source.HEAT_ROOT
            lines.append(atom(lo,f"left{j}"))
            lines.append(atom(hi,f"right{j}"))
            lines.append(f"""theorem node{j} : wallDual (conjugate Profile.{branch} valid{branch}) (477/200) (9/10) {rat(y)} ≤ {rat(cache[y])} := by
  unfold wallDual
  rw [show ((477/200 : ℝ)-{rat(y)})/(9/10) = {rat(lo)} by norm_num,
    show ((477/200 : ℝ)+{rat(y)})/(9/10) = {rat(hi)} by norm_num]
  linarith only [left{j},right{j}]
""")
        (out/(mod+".lean")).write_text("\n".join(lines)+f"\nend {ns}\n")
        if sample:
            return
    blocks=[]
    for start in range(0,len(leaves),NODE_CHUNK):
        group=leaves[start:start+NODE_CHUNK]
        mod=f"Leaves{start//NODE_CHUNK:02}"
        imports=sorted({nodes.index(x)//NODE_CHUNK for pair in group for x in pair})
        lines=[*(f"import {ns}.Nodes{n:02}" for n in imports),
               f"\n/-! Secant and heat-tangent comparisons throughout the accepted intervals. -/\n\nnamespace {ns}\n\n{common}"]
        for j,(a,b) in enumerate(group,start):
            lines.append(f"""theorem leaf{j} : ∀ x ∈ Set.Icc ({rat(a)} : ℝ) {rat(b)},
    wallDual (conjugate Profile.{branch} valid{branch}) (477/200) (9/10) x ≤ Heat.eval Heat.terms{branch} 0 x := by
  intro x hx
  apply heat_interval valid{branch} _ (Heat.curvature{branch} (by norm_num)) (by norm_num)
    (by norm_num [Heat.wall]) (by norm_num [Heat.wall]) _ _ hx
  · apply node{nodes.index(a)}.trans
    norm_num [Heat.terms{branch},Heat.eval,Heat.evalTerm]
  · apply node{nodes.index(b)}.trans
    norm_num [Heat.terms{branch},Heat.eval,Heat.evalTerm,Heat.dy,Heat.dyTerm]
""")
        (out/(mod+".lean")).write_text("\n".join(lines)+f"\nend {ns}\n")
        blocks.append(mod)
    def join(names):
        if len(names)==1: return names[0]
        m=len(names)//2
        return f"(interval_union {join(names[:m])} {join(names[m:])})"
    proof=join([f"leaf{i}" for i in range(len(leaves))])
    (ROOT/(branch+".lean")).write_text("\n".join(f"import {ns}.{mod}" for mod in blocks)+f"""
    
/-! The signed heat majorant on the entire wall interval. -/

namespace {ns}

{common}
theorem majorant {{x : ℝ}} (hx : |x| ≤ Heat.wall) :
    wallDual (conjugate Profile.{branch} valid{branch}) (477/200) (9/10) x ≤ Heat.eval Heat.terms{branch} 0 x := by
  have h : ∀ y ∈ Set.Icc (0 : ℝ) {rat(h.wall)},
      wallDual (conjugate Profile.{branch} valid{branch}) (477/200) (9/10) y ≤ Heat.eval Heat.terms{branch} 0 y :=
    {proof}
  rcases le_total 0 x with hp | hn
  · exact h x ⟨hp,by simpa [abs_of_nonneg hp,Heat.wall] using hx⟩
  · have hh := h (-x) ⟨neg_nonneg.mpr hn,by simpa [abs_of_nonpos hn,Heat.wall] using hx⟩
    rw [Heat.symmetric{branch}] at hh
    simpa [wallDual,add_comm,sub_eq_add_neg] using hh

end {ns}
""")


if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("--sample",action="store_true")
    args=parser.parse_args()
    export("A",source.leading(),source.EARLY,args.sample)
    if not args.sample:
        export("B",source.finite(),source.MID,False)
