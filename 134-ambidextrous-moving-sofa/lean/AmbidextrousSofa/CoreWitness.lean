import AmbidextrousSofa.CoreForms
import AmbidextrousSofa.CoreOrdinary
import AmbidextrousSofa.CoreVariableBox

namespace AmbidextrousSofa.Radix
open Set MeasureTheory Ordered Slices

/-- A single selected and horizontally oriented turn, retaining all observations
used by the core model on these same real columns. -/
structure CoreWitness (ps : List PoseSupport) (z : ℝ) : Prop where
  bounded : ∀ i : Fin 177, (coreBounds i.val).1 ≤ (1000000:ℝ)*coreColumn ps z i.val ∧
    (1000000:ℝ)*coreColumn ps z i.val ≤ (coreBounds i.val).2
  nonnegative : ∀ i, 0≤coreColumn ps z i
  supportRange : ∀ i : Fin 44, coreLeft ps i ∈ Icc 0 z ∧ coreRight ps i ∈ Icc 0 z
  delta : coreRight ps (Fin.last 43) ≤ coreLeft ps 0
  energy : 2*turnEnergy (ps.map (restrictedPose ps)) ≤ z-(413/250)*z^2
  tents : ∀ i x,tent (coreSlope i) (coreCot i) (coreLeft ps i+z*coreF i) (coreRight ps i+z*coreG i) x ≤
    centerProfile (ps.map (restrictedPose ps)) x
  planes : ∀ k : Fin 6, (exactCoreArea k).val (coreColumn ps z)≤0

theorem physical_core_witness {S s m e z} (b : CaseBody S s m e z) (hm : m.val≤1) (he : e.val≤1)
    (large : (413/250:ℝ)*z^2 ≤ (volume s).toReal) :
    ∃ side reflected : Bool, CoreWitness (List.ofFn (orientedCore s z side reflected)) z := by
  obtain ⟨side,reflected,hE,hδ⟩ := selected_core b hm he large
  let ps := List.ofFn (orientedCore s z side reflected)
  refine ⟨side,reflected,core_variable_bounds b hm he side reflected,coreColumn_nonneg b side reflected,
    core_right_left_nonneg b side reflected,?_,hE,tents_valid s z side reflected,?_⟩
  · change support (quarterGraph ps true) (coreCot (Fin.last 43)) ≤ _
    rw [core_bridge_symmetry]
    exact hδ
  · intro k
    have H := core_area_of_chosen side reflected hE k
    simp only [exactCoreArea,Affine.eval_sub,Affine.eval_plus,Affine.eval_mult,Affine.eval_cn,
      Affine.eval_var,Rat.cast_ofNat,core_z,core_v,core_j,tangentExpr_val,wingExpr_val,outsideCells_exact]
    change 2*coreTangent k ps z+2*outsideIntegral (ps.map (restrictedPose ps)) _ _+2*coreJ ps-2-z ≤ coreV ps z at H
    linarith only [H]

end AmbidextrousSofa.Radix
