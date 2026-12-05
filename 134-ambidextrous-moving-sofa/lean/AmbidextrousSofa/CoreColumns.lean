import AmbidextrousSofa.CoreGradient
import AmbidextrousSofa.CoreMesh

namespace AmbidextrousSofa
open Set MeasureTheory Slices Ordered

def fin44 (i : Nat) : Fin 44 := ⟨i%44,Nat.mod_lt _ (by decide)⟩
noncomputable def coreV (ps : List PoseSupport) (z : ℝ) :=
  V (2*D coreSlope coreCot coreF coreG-413/250) z (edgeGradient coreSlope coreCot (coreLeft ps) (coreRight ps) coreF coreG)
noncomputable def coreJ (ps : List PoseSupport) :=
  J (coreSlope 0) (coreLeft ps 0) (coreRight ps (Fin.last 43))
noncomputable def quarterMean (ps : List PoseSupport) (right : Bool) (i : Nat) :=
  mean ((i:ℝ)/48) (((i:ℝ)+1)/48) (quarterProfile ps right)

noncomputable def coreColumn (ps : List PoseSupport) (z : ℝ) (j : Nat) : ℝ :=
  let used := ps.map (restrictedPose ps)
  if j=0 then z else if j<89 then
    let i := fin44 ((j-1)/2)
    if (j-1)%2=0 then coreLeft ps i else coreRight ps i
  else if j<107 then meshAverage used (j-89)
  else if j<125 then meshAverage used (j-107+42)
  else if j=125 then prefixLoss (1/4) (coreSlope 0) (coreLeft ps 0)
  else if j=126 then prefixLoss (1/4) (coreSlope 0) (coreRight ps (Fin.last 43))
  else if j<139 then quarterMean ps false (j-127)
  else if j<151 then quarterMean ps true (j-139)
  else if j<175 then meshAverage used (j-151+18)
  else if j=175 then coreV ps z else if j=176 then coreJ ps else 0

def meshColumnIndex (i : Nat) := if i<18 then 89+i else if i<42 then 151+(i-18) else 107+(i-42)

@[simp] theorem core_z (ps : List PoseSupport) (z : ℝ) : coreColumn ps z 0=z := rfl
@[simp] theorem core_v (ps : List PoseSupport) (z : ℝ) : coreColumn ps z 175=coreV ps z := rfl
@[simp] theorem core_j (ps : List PoseSupport) (z : ℝ) : coreColumn ps z 176=coreJ ps := rfl

theorem core_B (ps : List PoseSupport) (z : ℝ) (i : Fin 44) : coreColumn ps z (1+2*i.val)=coreLeft ps i := by
  have hh : fin44 i.val=i := by apply Fin.ext;dsimp [fin44];omega
  simp [coreColumn,show 1+2*i.val<89 by omega,hh]

theorem core_C (ps : List PoseSupport) (z : ℝ) (i : Fin 44) : coreColumn ps z (2+2*i.val)=coreRight ps i := by
  have hh : fin44 ((1+2*i.val)/2)=i := by apply Fin.ext;dsimp [fin44];omega
  simp [coreColumn,show 2+2*i.val<89 by omega,hh]

theorem core_cell (ps : List PoseSupport) (z : ℝ) {i : Nat} (hi : i<60) :
    coreColumn ps z (meshColumnIndex i)=meshAverage (ps.map (restrictedPose ps)) i := by
  unfold meshColumnIndex
  split_ifs with h h'
  · simp [coreColumn,show ¬89+i<89 by omega,show 89+i<107 by omega]
  · simp [coreColumn,show ¬151+(i-18)<89 by omega,show ¬151+(i-18)<107 by omega,
      show ¬151+(i-18)<125 by omega,show ¬151+(i-18)=125 by omega,show ¬151+(i-18)=126 by omega,
      show ¬151+(i-18)<139 by omega,show ¬151+(i-18)<151 by omega,show 151+(i-18)<175 by omega,
      show i-18+18=i by omega]
  · simp [coreColumn,show ¬107+(i-42)<89 by omega,show ¬107+(i-42)<107 by omega,show 107+(i-42)<125 by omega,
      show i-42+42=i by omega]

theorem core_VJ_box {S s m e z} (b : CaseBody S s m e z) (side reflect : Bool) :
    let ps := List.ofFn (orientedCore s z side reflect)
    coreV ps z ∈ Icc 0 20 ∧ coreJ ps ∈ Icc 0 2 := by
  let ps := List.ofFn (orientedCore s z side reflect)
  obtain ⟨hk,h20,ht,hsmall⟩ := core_constants
  refine ⟨V_upper hk.le ⟨by linarith [b.scale.1],b.scale.2⟩ (ell_box b side reflect) h20,
    J_bounds (by linarith) (core_right_left_nonneg b side reflect 0).1
      (core_right_left_nonneg b side reflect (Fin.last 43)).2 b.scale.2 hsmall⟩

set_option maxHeartbeats 0 in
theorem coreColumn_nonneg {S s m e z} (b : CaseBody S s m e z)
    (side reflect : Bool) (j : Nat) :
    coreColumn (List.ofFn (orientedCore s z side reflect)) z j ≥ 0 := by
  let ps := List.ofFn (orientedCore s z side reflect)
  have ht := core_constants.2.2.1
  have qpos (right : Bool) (i : Nat) : 0 ≤ quarterMean ps right i := by
    have hh : (i:ℝ)/48<((i:ℝ)+1)/48 := by linarith
    apply (mean_const hh 0).symm.le.trans (mean_mono hh intervalIntegrable_const ((quarter_cont ps right).intervalIntegrable _ _) _)
    intro x _
    exact maximumLoss_nonneg .. 
  have meshpos (i : Nat) (hi : i<60) : 0 ≤ meshAverage (ps.map (restrictedPose ps)) i := by
    have hh : (meshNode i:ℝ)<(meshNode (i+1):ℝ) := by exact_mod_cast mesh_test.2.2.1 ⟨i,hi⟩
    apply (mean_const hh 0).symm.le.trans (mean_mono hh intervalIntegrable_const ((center_cont _).intervalIntegrable _ _) _)
    intro x _
    exact maximumLoss_nonneg .. 
  change 0 ≤ coreColumn ps z j
  unfold coreColumn
  dsimp only
  split_ifs with h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁
  · linarith [b.scale.1]
  · exact (core_right_left_nonneg b side reflect _).1.1
  · exact (core_right_left_nonneg b side reflect _).2.1
  · exact meshpos _ (by omega)
  · exact meshpos _ (by omega)
  · exact (prefix_bounds (by norm_num) (by linarith : 0<coreSlope 0) (core_right_left_nonneg b side reflect 0).1.1).1
  · exact (prefix_bounds (by norm_num) (by linarith : 0<coreSlope 0) (core_right_left_nonneg b side reflect (Fin.last 43)).2.1).1
  · exact qpos false _
  · exact qpos true _
  · exact meshpos _ (by omega)
  · exact (core_VJ_box b side reflect).1.1
  · exact (core_VJ_box b side reflect).2.1
  · exact le_rfl

end AmbidextrousSofa
