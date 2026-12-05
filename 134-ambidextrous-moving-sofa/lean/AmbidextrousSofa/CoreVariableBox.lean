import AmbidextrousSofa.CoreColumns

namespace AmbidextrousSofa
open Set MeasureTheory Slices Ordered

def coreBounds (k : Nat) : Int × Int :=
  if k=0 then (200000,610000) else if k=175 then (0,20000000) else if k=176 then (0,2000000) else (0,610000)

theorem core_quarter_upper {S s m e z} (b : CaseBody S s m e z) (side reflect right : Bool)
    {x : ℝ} (hx : 0≤x) :
    quarterProfile (List.ofFn (orientedCore s z side reflect)) right x ≤ z := by
  apply maximum_le_bound _ _ (by linarith [b.scale.1])
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  have E := (raw_core_offsets b side reflect right i).2
  obtain ⟨hl,hr⟩ := oriented_slopes s z side reflect i
  have hs : 0≤(orientedCore s z side reflect i).slopeOn right := by
    cases right
    · simpa only [PoseSupport.slopeOn,Bool.false_eq_true,ite_false,hl] using (core_ok.positiveLeft i).le
    · simpa only [PoseSupport.slopeOn,ite_true,hr] using (core_ok.positiveRight i).le
  exact sub_le_iff_le_add.mpr (E.trans (le_add_of_nonneg_right (mul_nonneg hs hx)))

theorem core_cell_upper {S s m e z} (b : CaseBody S s m e z) (hm : m.val≤1) (he : e.val≤1)
    (side reflect : Bool) {i : Nat} (hi : i<60) :
    let ps := List.ofFn (orientedCore s z side reflect)
    meshAverage (ps.map (restrictedPose ps)) i ≤ z := by
  let ps := List.ofFn (orientedCore s z side reflect)
  let used := ps.map (restrictedPose ps)
  have cut : ∀ j : Fin 60, (0:ℚ)≤meshNode j.val ∧ meshNode (j.val+1)≤1 := by decide +kernel
  obtain ⟨a,d⟩ := cut ⟨i,hi⟩
  have al : (0:ℝ)≤meshNode i := by exact_mod_cast a
  have du : (meshNode (i+1):ℝ)≤1 := by exact_mod_cast d
  have lr : (meshNode i:ℝ)<meshNode (i+1) := by exact_mod_cast mesh_test.2.2.1 ⟨i,hi⟩
  apply (mean_mono lr ((center_cont used).intervalIntegrable _ _) intervalIntegrable_const _).trans (mean_const lr z).le
  intro x hx
  exact (core_center_range b hm he side reflect ⟨al.trans hx.1,hx.2.trans du⟩).2

theorem core_quarter_mean_upper {S s m e z} (b : CaseBody S s m e z) (side reflect right : Bool) (i : Nat) :
    quarterMean (List.ofFn (orientedCore s z side reflect)) right i ≤ z := by
  let ps := List.ofFn (orientedCore s z side reflect)
  have h : (i:ℝ)/48<((i:ℝ)+1)/48 := by linarith
  apply (mean_mono h ((quarter_cont ps right).intervalIntegrable _ _) intervalIntegrable_const _).trans (mean_const h z).le
  intro x hx
  exact core_quarter_upper b side reflect right (le_trans (by positivity) hx.1)

theorem mild_core_upper {S s m e z} (b : CaseBody S s m e z) (hm : m.val≤1) (he : e.val≤1)
    (side reflect : Bool) {j : Nat} (hj : j<175) :
    coreColumn (List.ofFn (orientedCore s z side reflect)) z j ≤ z := by
  let ps := List.ofFn (orientedCore s z side reflect)
  have ht := core_ok.positiveLeft 0
  have hz : 0≤z := by linarith [b.scale.1]
  change coreColumn ps z j≤z
  unfold coreColumn
  dsimp only
  split_ifs with h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  · exact le_rfl
  · exact (core_right_left_nonneg b side reflect _).1.2
  · exact (core_right_left_nonneg b side reflect _).2.2
  · exact core_cell_upper b hm he side reflect (by omega)
  · exact core_cell_upper b hm he side reflect (by omega)
  · obtain ⟨hl,hh⟩ := (core_right_left_nonneg b side reflect 0).1
    linarith [(prefix_bounds (q:=1/4) (by norm_num) ht hl).2]
  · obtain ⟨hl,hh⟩ := (core_right_left_nonneg b side reflect (Fin.last 43)).2
    linarith [(prefix_bounds (q:=1/4) (by norm_num) ht hl).2]
  · exact core_quarter_mean_upper b side reflect false _
  · exact core_quarter_mean_upper b side reflect true _
  · exact core_cell_upper b hm he side reflect (by omega)

theorem core_variable_bounds {S s m e z} (b : CaseBody S s m e z) (hm : m.val≤1) (he : e.val≤1)
    (side reflect : Bool) (i : Fin 177) :
    let ps := List.ofFn (orientedCore s z side reflect)
    (coreBounds i.val).1 ≤ (1000000:ℝ)*coreColumn ps z i.val ∧
      (1000000:ℝ)*coreColumn ps z i.val ≤ (coreBounds i.val).2 := by
  let ps := List.ofFn (orientedCore s z side reflect)
  dsimp only
  by_cases zero : i.val=0
  · simp only [zero,core_z,coreBounds,ite_true]
    norm_num
    constructor <;> linarith [b.scale.1,b.scale.2]
  by_cases V' : i.val=175
  · simp only [V',core_v,show coreBounds 175=(0,20000000) by decide,Int.cast_zero,Int.cast_ofNat]
    change (0:ℝ)≤1000000*coreV ps z ∧ 1000000*coreV ps z ≤20000000
    constructor <;> linarith [(core_VJ_box b side reflect).1.1,(core_VJ_box b side reflect).1.2]
  by_cases J' : i.val=176
  · simp only [J',core_j,show coreBounds 176=(0,2000000) by decide,Int.cast_zero,Int.cast_ofNat]
    change (0:ℝ)≤1000000*coreJ ps ∧ 1000000*coreJ ps ≤2000000
    constructor <;> linarith [(core_VJ_box b side reflect).2.1,(core_VJ_box b side reflect).2.2]
  have ix : i.val<175 := by omega
  simp only [coreBounds,ite_eq_right zero,ite_eq_right V',ite_eq_right J',Int.cast_zero,Int.cast_ofNat]
  constructor <;> linarith [coreColumn_nonneg b side reflect i.val,mild_core_upper b hm he side reflect ix,b.scale.2]

end AmbidextrousSofa
