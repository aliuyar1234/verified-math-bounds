import AmbidextrousSofa.CoreAreas

namespace AmbidextrousSofa
open Set MeasureTheory intervalIntegral Slices Ordered

def meshNode (i : Nat) : ℚ :=
  if i≤18 then 1/4+(41/100-1/4)*(i:ℚ)/18
  else if i≤42 then 41/100+(59/100-41/100)*((i:ℚ)-18)/24
  else 59/100+(3/4-59/100)*((i:ℚ)-42)/18

def intervalEnds (k : Fin 6) : Nat × Nat :=
  ![(18,42),(20,40),(14,46),(13,39),(21,47),(17,43)] k

def columnCell (i : Fin 60) : Fin 60 :=
  if h : i.val<18 then i else if h' : i.val<36 then ⟨i.val+24,by omega⟩ else ⟨i.val-18,by omega⟩

set_option maxHeartbeats 0 in
theorem mesh_test :
    meshNode 0=1/4 ∧ meshNode 60=3/4 ∧
    (∀ i : Fin 60, meshNode i.val<meshNode (i.val+1)) ∧
    (∀ k : Fin 6, meshNode (intervalEnds k).1=(intervalAt k).1 ∧ meshNode (intervalEnds k).2=(intervalAt k).2 ∧
      (intervalEnds k).1≤(intervalEnds k).2 ∧ (intervalEnds k).2≤60) ∧ Function.Bijective columnCell := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · intro a b
    revert a b
    decide +kernel
  · intro a
    revert a
    decide +kernel

noncomputable def meshAverage (ps : List PoseSupport) (i : Nat) :=
  mean (meshNode i) (meshNode (i+1)) (centerProfile ps)

noncomputable def meshMass (ps : List PoseSupport) (i : Nat) :=
  ((meshNode (i+1):ℝ)-meshNode i)*meshAverage ps i

noncomputable def outsideCells (ps : List PoseSupport) (k : Fin 6) :=
  (∑ i ∈ Finset.range (intervalEnds k).1,meshMass ps i)+
    (∑ i ∈ Finset.range (60-(intervalEnds k).2),meshMass ps ((intervalEnds k).2+i))

theorem meshIntegral (ps : List PoseSupport) (s n : Nat) (h : s+n≤60) :
    (∑ i ∈ Finset.range n,meshMass ps (s+i))=∫ x in (meshNode s:ℝ)..(meshNode (s+n):ℝ), centerProfile ps x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih (by omega)]
    have hi : s+n<60 := by omega
    have hh : (meshNode (s+n):ℝ)<(meshNode ((s+n)+1):ℝ) := by exact_mod_cast mesh_test.2.2.1 ⟨s+n,hi⟩
    have eq : meshMass ps (s+n)=∫ x in (meshNode (s+n):ℝ)..(meshNode ((s+n)+1):ℝ), centerProfile ps x := by
      unfold meshMass meshAverage mean
      rw [← mul_div_assoc,mul_div_cancel_left₀ _ (sub_pos.mpr hh).ne']
    rw [eq,integral_add_adjacent_intervals ((center_cont ps).intervalIntegrable _ _)
      ((center_cont ps).intervalIntegrable _ _)]
    rfl

theorem outsideCells_exact (ps : List PoseSupport) (k : Fin 6) :
    outsideCells ps k=outsideIntegral ps (intervalAt k).1 (intervalAt k).2 := by
  obtain ⟨h0,h60,_,ends,_⟩ := mesh_test
  obtain ⟨ha,hb,hab,he⟩ := ends k
  have hh := meshIntegral ps 0 (intervalEnds k).1 (by omega)
  simp only [zero_add,h0,ha,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at hh
  have hk := meshIntegral ps (intervalEnds k).2 (60-(intervalEnds k).2) (by omega)
  rw [Nat.add_sub_of_le he,h60,hb] at hk
  unfold outsideCells outsideIntegral
  rw [hh,hk]
  norm_num

theorem physical_core_mesh_rows {S s m e z T} (b : CaseBody S s m e z)
    (hm : m.val≤1) (he : e.val≤1) (large : T*z^2 ≤ (volume s).toReal) :
    ∃ side reflected : Bool, ∀ k : Fin 6,
      let ps := List.ofFn (orientedCore s z side reflected)
      2*coreTangent k ps z+2*outsideCells (ps.map (restrictedPose ps)) k+
      2*J (coreSlope 0) (coreLeft ps 0) (coreRight ps (Fin.last 43))-2-z ≤
        V (2*D coreSlope coreCot coreF coreG-T) z (edgeGradient coreSlope coreCot (coreLeft ps) (coreRight ps) coreF coreG) := by
  obtain ⟨side,reflected,h⟩ := physical_core_area_rows b hm he large
  exact ⟨side,reflected,fun k => by simpa only [outsideCells_exact] using h k⟩

end AmbidextrousSofa
