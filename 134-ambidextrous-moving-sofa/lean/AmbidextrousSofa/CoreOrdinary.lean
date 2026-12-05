import AmbidextrousSofa.CoreBankAreas

namespace AmbidextrousSofa
open Set MeasureTheory intervalIntegral Slices Ordered Radix

def quarterColumn (right : Bool) (i : Nat) := (if right then 139 else 127)+i

theorem core_quarter {i : Nat} (hi : i<12) (ps : List PoseSupport) (z : ℝ) (right : Bool) :
    coreColumn ps z (quarterColumn right i)=quarterMean ps right i := by
  cases right
  · simp [quarterColumn,coreColumn,show ¬127+i<89 by omega,show ¬127+i<107 by omega,
      show ¬127+i<125 by omega,show ¬127+i=125 by omega,show ¬127+i=126 by omega,show 127+i<139 by omega]
  · simp [quarterColumn,coreColumn,show ¬139+i<89 by omega,show ¬139+i<107 by omega,
      show ¬139+i<125 by omega,show ¬139+i=125 by omega,show ¬139+i=126 by omega,
      show ¬139+i<139 by omega,show 139+i<151 by omega]

theorem quarter_lower (ps : List PoseSupport) (right : Bool) (t : ℝ) {i : Nat} (hi : i<12) :
    support (quarterGraph ps right) t-t*((2*(i:ℝ)+1)/96) ≤ quarterMean ps right i := by
  let l := (i:ℝ)/48
  let r := ((i:ℝ)+1)/48
  have hr : l<r := by dsimp [l,r];linarith
  have hR : r ≤1/4 := by
    have h : (i:ℝ)≤11 := by exact_mod_cast (show i≤11 by omega)
    dsimp [r]
    linarith
  have hL : 0≤l := by dsimp [l];positivity
  let B := support (quarterGraph ps right) t
  have h : mean l r (fun x => -t*x+B) ≤ mean l r (quarterProfile ps right) := by
    apply mean_mono hr ((by fun_prop : Continuous (fun x : ℝ => -t*x+B)).intervalIntegrable _ _)
      ((quarter_cont ps right).intervalIntegrable _ _) _
    intro x hx
    have H := support_le (quarterGraph_compact ps right) t (mem_image_of_mem
      (fun x => (x,quarterProfile ps right x)) (show x ∈ Icc 0 (1/4:ℝ) from ⟨hL.trans hx.1,hx.2.trans hR⟩))
    change B≤quarterProfile ps right x+t*x at H
    linarith only [H]
  rw [mean_linear hr] at h
  change B-_≤mean l r _
  refine Eq.trans_le ?_ h
  dsimp [l,r]
  ring

theorem quarter_integral_sum (ps : List PoseSupport) (right : Bool) (n : Nat) :
    (∑ i ∈ Finset.range n,(1/48:ℝ)*quarterMean ps right i)=
      ∫ x in (0:ℝ)..(n:ℝ)/48,quarterProfile ps right x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    let l := (n:ℝ)/48
    let r := ((n:ℝ)+1)/48
    have h : r-l=1/48 := by dsimp [r,l];ring
    have eq : (1/48:ℝ)*quarterMean ps right n=∫ x in l..r,quarterProfile ps right x := by
      change (1/48:ℝ)*((∫ x in l..r,quarterProfile ps right x)/(r-l))=_
      rw [h,← mul_div_assoc,mul_div_cancel_left₀ _ (by norm_num)]
    rw [eq,integral_add_adjacent_intervals ((quarter_cont ps right).intervalIntegrable _ _)
      ((quarter_cont ps right).intervalIntegrable _ _)]
    simp [r]

def quarterExpr (right : Bool) := Affine.sum ((List.range 12).map (fun i => (Affine.var (quarterColumn right i)).mult (1/48)))
def completeMeshExpr := Affine.sum ((List.range 60).map meshExpr)
def lossExpr := (((quarterExpr false).plus (quarterExpr true)).plus completeMeshExpr).mult 2

theorem quarterExpr_val (ps : List PoseSupport) (z : ℝ) (right : Bool) :
    (quarterExpr right).val (coreColumn ps z)=∫ x in (0:ℝ)..1/4,quarterProfile ps right x := by
  have H (n : Nat) (h : n≤12) :
      (Affine.sum ((List.range n).map (fun i => (Affine.var (quarterColumn right i)).mult (1/48)))).val (coreColumn ps z)=
      ∑ i ∈ Finset.range n,(1/48:ℝ)*quarterMean ps right i := by
    rw [Affine.eval_sum,List.map_map]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.sum_append,Finset.sum_range_succ,ih (by omega)]
      simp [core_quarter (by omega : n<12)]
  rw [quarterExpr,H 12 (by decide),quarter_integral_sum]
  norm_num

theorem completeMeshExpr_val (ps : List PoseSupport) (z : ℝ) :
    completeMeshExpr.val (coreColumn ps z)=
      ∫ x in (1/4:ℝ)..3/4,centerProfile (ps.map (restrictedPose ps)) x := by
  let used := ps.map (restrictedPose ps)
  have H (n : Nat) (h : n≤60) : (Affine.sum ((List.range n).map meshExpr)).val (coreColumn ps z)=
      ∑ i ∈ Finset.range n,meshMass used i := by
    rw [Affine.eval_sum,List.map_map]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.sum_append,Finset.sum_range_succ,ih (by omega)]
      simp [meshExpr_val ps z (i:=n) (by omega),used]
  have M := meshIntegral used 0 60 (by decide)
  simp only [zero_add,mesh_test.1,mesh_test.2.1,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at M
  exact (H _ (by decide)).trans M

theorem lossExpr_val (ps : List PoseSupport) (z : ℝ) :
    lossExpr.val (coreColumn ps z)=2*turnEnergy (ps.map (restrictedPose ps)) := by
  simp only [lossExpr,Affine.eval_mult,Affine.eval_plus,Rat.cast_ofNat,quarterExpr_val,completeMeshExpr_val]
  rw [turn_decomposition,restricted_outer]
  rfl

end AmbidextrousSofa
