import AmbidextrousSofa.ActiveAreaRows
import AmbidextrousSofa.CoreColumns
import AmbidextrousSofa.AffineRows

namespace AmbidextrousSofa.Radix
open Set MeasureTheory Ordered Slices

def Affine.sum : List Affine → Affine
  | [] => .cn 0
  | a::as => a.plus (sum as)

theorem Affine.eval_sum (x : Nat → ℝ) (ls : List Affine) :
    (Affine.sum ls).val x=(ls.map (Affine.val x)).sum := by
  induction ls with
  | nil => simp [Affine.sum]
  | cons a ls ih => simp [Affine.sum,ih]

def tangentExpr (k : Fin 6) : Affine :=
  let a := coefficientsAt k
  let z := Affine.var 0
  (Affine.cn a.constant.rational).plus (Affine.sum (List.ofFn (fun i : Fin 44 =>
    (((Affine.var (1+2*i.val)).plus (z.mult (coreFq i))).mult (a.left i).rational).plus
      (((Affine.var (2+2*i.val)).plus (z.mult (coreGq i))).mult (a.right i).rational))))

theorem tangentExpr_val (ps : List PoseSupport) (z : ℝ) (k : Fin 6) :
    (tangentExpr k).val (coreColumn ps z)=coreTangent k ps z := by
  simp only [tangentExpr,Affine.eval_plus,Affine.eval_cn,Affine.eval_sum,List.map_ofFn,List.sum_ofFn,
    Function.comp_apply,Affine.eval_mult,Affine.eval_var,core_B,core_C,core_z,Frac.cast_rational,cast_coreFq,cast_coreGq]
  unfold coreTangent
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

def meshExpr (i : Nat) := (Affine.var (meshColumnIndex i)).mult (meshNode (i+1)-meshNode i)
def wingExpr (k : Fin 6) :=
  (Affine.sum ((List.range (intervalEnds k).1).map meshExpr)).plus
    (Affine.sum ((List.range (60-(intervalEnds k).2)).map (fun i => meshExpr ((intervalEnds k).2+i))))

theorem meshExpr_val (ps : List PoseSupport) (z : ℝ) {i : Nat} (hi : i<60) :
    (meshExpr i).val (coreColumn ps z)=meshMass (ps.map (restrictedPose ps)) i := by
  simp only [meshExpr,Affine.eval_mult,Affine.eval_var,Rat.cast_sub,core_cell ps z hi,meshMass]

private theorem range_eval (start count : Nat) (ps : List PoseSupport) (z : ℝ) (end' : start+count≤60) :
    (Affine.sum ((List.range count).map (fun i => meshExpr (start+i)))).val (coreColumn ps z)=
      ∑ i ∈ Finset.range count,meshMass (ps.map (restrictedPose ps)) (start+i) := by
  rw [Affine.eval_sum,List.map_map]
  induction count with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.sum_append,Finset.sum_range_succ,ih (by omega)]
    simp [meshExpr_val ps z (i:=start+k) (by omega)]

theorem wingExpr_val (ps : List PoseSupport) (z : ℝ) (k : Fin 6) :
    (wingExpr k).val (coreColumn ps z)=outsideCells (ps.map (restrictedPose ps)) k := by
  obtain ⟨_,_,a,b⟩ := mesh_test.2.2.2.1 k
  have hh := range_eval 0 (intervalEnds k).1 ps z (by omega)
  simp only [zero_add] at hh
  rw [wingExpr,Affine.eval_plus,hh,range_eval _ _ ps z (by omega),outsideCells]

def exactCoreArea (k : Fin 6) : Affine :=
  ((((((tangentExpr k).mult 2).plus ((wingExpr k).mult 2)).plus ((Affine.var 176).mult 2)).sub
      (Affine.cn 2)).sub (Affine.var 0)).sub (Affine.var 175)

def areaBankIndex (k : Fin 6) : Nat := ![12866,12117,12348,12877,12663,12385] k

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem core_area_matches : ∀ k : Fin 6, (exactCoreArea k).inRange 177=true ∧
    (IntegerChecks.rows.get (areaBankIndex k)).agrees ((exactCoreArea k).row 1000000 100000000000 false)=true := by
  decide +kernel

/-- All six specific packed rows in the shared bank hold on one and the same measured
core assignment. The true cell averages, scalar V and scalar J occupy the R2 columns. -/
theorem six_bank_rows_from_sofa {S s m e z} (b : CaseBody S s m e z)
    (hm : m.val≤1) (he : e.val≤1) (large : (413/250:ℝ)*z^2 ≤ (volume s).toReal) :
    ∃ side reflected : Bool, ∀ k : Fin 6,
      let ps := List.ofFn (orientedCore s z side reflected)
      (IntegerChecks.rows.get (areaBankIndex k)).holds (fun i : Fin 177 => 1000000*coreColumn ps z i.val) := by
  obtain ⟨side,reflected,area⟩ := physical_core_mesh_rows b hm he large
  let ps := List.ofFn (orientedCore s z side reflected)
  refine ⟨side,reflected,?_⟩
  intro k
  obtain ⟨hr,hh⟩ := core_area_matches k
  rw [Row.eq_of_agrees hh]
  apply Affine.row_holds _ _ false _ (coreColumn ps z) (coreColumn_nonneg b side reflected) hr
  simp only [exactCoreArea,Affine.eval_sub,Affine.eval_plus,Affine.eval_mult,Affine.eval_cn,
    Affine.eval_var,Rat.cast_ofNat,core_z,core_v,core_j,tangentExpr_val,wingExpr_val]
  have ok := area k
  change 2*coreTangent k ps z+2*outsideCells (ps.map (restrictedPose ps)) k+2*coreJ ps-2-z ≤ coreV ps z at ok
  linarith only [ok]

end AmbidextrousSofa.Radix
