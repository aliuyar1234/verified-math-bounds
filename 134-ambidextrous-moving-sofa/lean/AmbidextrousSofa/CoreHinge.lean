import AmbidextrousSofa.CoreWitness
import AmbidextrousSofa.HingeRows

namespace AmbidextrousSofa.Radix
open Set MeasureTheory Ordered Slices

def coreB (i : Fin 44) := (bVar i).plus (zVar.mult (coreFq i))
def coreC (i : Fin 44) := (cVar i).plus (zVar.mult (coreGq i))
def coreMid (j : Fin 60) := (meshNode j.val+meshNode (j.val+1))/2

def coreCellExpr (i : Fin 44) (j : Fin 60) (A B : ℚ) : Affine :=
  let l := meshNode j.val
  let r := meshNode (j.val+1)
  let t := tq i
  let n := nq i
  let y := Affine.var (meshColumnIndex j.val)
  let left := (Affine.cn (t*coreMid j)).sub (coreB i)
  let right := (Affine.cn (n*(1-coreMid j))).sub (coreC i)
  if r≤A then left.sub y else if B≤l then right.sub y else
    let h := hingeQ l r A
    let slope := (hingeQ l r B-h)/(B-A)
    (left.sub (((Affine.cn h).plus (((coreApexExpr i).sub (.cn A)).mult slope)).mult (t+n))).sub y

theorem coreCellExpr_valid {ps z} (w : CoreWitness ps z) (i : Fin 44) (j : Fin 60) (A B : ℚ) (hAB : A<B)
    (h : (coreApexExpr i).val (coreColumn ps z) ∈ Icc (A:ℝ) (B:ℝ)) :
    (coreCellExpr i j A B).val (coreColumn ps z)≤0 := by
  let t := coreSlope i
  let n := coreCot i
  let bl := coreLeft ps i+z*coreF i
  let cr := coreRight ps i+z*coreG i
  let l := (meshNode j.val:ℝ)
  let r := (meshNode (j.val+1):ℝ)
  let used := ps.map (restrictedPose ps)
  have cut := mesh_test.2.2.1 j
  have lr : l<r := (Rat.cast_lt (K:=ℝ)).mpr cut
  have mid : (coreMid j:ℝ)=(l+r)/2 := by simp [coreMid,l,r]
  have base : mean l r (tent t n bl cr) ≤ meshAverage used j.val :=
    mean_mono lr ((by unfold tent;fun_prop : Continuous (tent t n bl cr)).intervalIntegrable _ _)
      ((center_cont used).intervalIntegrable _ _) (fun x _ => w.tents i x)
  rw [coreApexExpr_val] at h
  have rows := tent_bracket_rows (add_pos (core_ok.positiveLeft i) (core_ok.positiveRight i)) lr
    ((Rat.cast_lt (K:=ℝ)).mpr hAB) h _ base
  have lb : (coreB i).val (coreColumn ps z)=bl := by
    simp only [coreB,bVar,zVar,Affine.eval_plus,Affine.eval_var,Affine.eval_mult,cast_coreFq,core_z,core_B]
    dsimp [bl];ring
  have rc : (coreC i).val (coreColumn ps z)=cr := by
    simp only [coreC,cVar,zVar,Affine.eval_plus,Affine.eval_var,Affine.eval_mult,cast_coreGq,core_z,core_C]
    dsimp [cr];ring
  unfold coreCellExpr
  dsimp only
  split_ifs with ha hb
  · simp only [Affine.eval_sub,Affine.eval_var,Affine.eval_cn,Rat.cast_mul,mid,cast_tq,lb,core_cell ps z j.isLt,sub_nonpos]
    exact rows.1 ((Rat.cast_le (K:=ℝ)).mpr ha)
  · simp only [Affine.eval_sub,Affine.eval_var,Affine.eval_cn,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,mid,
      cast_nq,rc,core_cell ps z j.isLt,sub_nonpos]
    exact rows.2.1 ((Rat.cast_le (K:=ℝ)).mpr hb)
  · simp only [Affine.eval_sub,Affine.eval_var,Affine.eval_cn,Affine.eval_plus,Affine.eval_mult,Rat.cast_mul,Rat.cast_sub,
      Rat.cast_add,Rat.cast_div,cast_tq,cast_nq,mid,coreApexExpr_val,lb,core_cell ps z j.isLt,cast_hinge cut,sub_nonpos]
    exact rows.2.2

end AmbidextrousSofa.Radix
