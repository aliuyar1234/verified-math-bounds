import AmbidextrousSofa.Columns

namespace AmbidextrousSofa
open Set MeasureTheory Slices Schedule Radix

def supportIndex (grid : Grid) (j : Nat) (right : Bool) :=
  1+2*grid.cells+2*j+(if right then 1 else 0)

def deficitIndex (grid : Grid) (i : Nat) (side : Bool) := if side then 1+grid.cells+i else 1+i

theorem column_support {S s m e z} (b : CaseBody S s m e z) (g : Grid) {j : Nat}
    (hj : j<(meshAngles g m e).length) (right : Bool) :
    column b g (supportIndex g j right)=poseColumn s z ((meshAngles g m e).getD j 0) right := by
  let base := 1+2*g.cells
  let d := if right then 1 else 0
  have hd : d≤1 := by cases right <;> decide
  have hn : (supportIndex g j right)-(1+2*g.cells)=2*j+d := by dsimp [supportIndex,d];omega
  have h₀ : supportIndex g j right≠0 := by dsimp [supportIndex];omega
  have h₁ : ¬ supportIndex g j right≤g.cells := by dsimp [supportIndex];omega
  have h₂ : ¬ supportIndex g j right≤2*g.cells := by dsimp [supportIndex];omega
  have h₃ : 2*j+d < 2*(meshAngles g m e).length := by omega
  have hl : (2*j+d)/2=j := by omega
  have hr : decide ((2*j+d)%2=1)=right := by cases right <;> simp [d]
  simp only [column,ite_eq_right h₀,ite_eq_right h₁,ite_eq_right h₂,hn,ite_eq_left h₃,hl,hr]

theorem column_deficit {S s m e z} (b : CaseBody S s m e z) (g : Grid) {i : Nat} (hi : i<g.cells)
    (side : Bool) : column b g (deficitIndex g i side)=lossMean s z (gridLeft g.cells i) (gridRight g.cells i) side := by
  cases side with
  | false => exact (column_low b g i hi).trans (mean_eq_cell (Nat.zero_lt_of_lt hi) _ _).symm
  | true => exact (column_high b g i hi).trans (mean_eq_cell (Nat.zero_lt_of_lt hi) _ _).symm

theorem column_deficit_sum {S s m e z} (b : CaseBody S s m e z) (g : Grid) {i : Nat} (hi : i<g.cells) :
    column b g (deficitIndex g i false)+column b g (deficitIndex g i true) ≤ column b g 0 := by
  obtain ⟨hl,hr,hu⟩ := grid_bounds hi
  rw [column_zero,column_deficit b g hi,column_deficit b g hi]
  exact ((finitePoseBody b.toFinitePoses).mean_bounds hr hl hu).2.2

theorem mesh_pose_used (g : Grid) (m e : Fin 8) {a : Nat} (ha : a ∈ meshAngles g m e) :
    angleUsed m e (48≤a) (firstAngle a) := by
  unfold meshAngles at ha
  have mem (i) (hi : i ∈ g.angleIds) : i<48 := List.mem_range.mp (List.mem_filter.mp hi).1
  rcases List.mem_append.mp ha with h | h
  · obtain ⟨hz,hb⟩ := List.mem_filter.mp h
    have hu := mem a hz
    have hb' : a<48-(cut m).val := of_decide_eq_true hb
    simp [angleUsed,hu.not_ge,firstAngle,Nat.mod_eq_of_lt hu,Fin.le_def,Fin.rev]
    omega
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    obtain ⟨hz,hp⟩ := List.mem_filter.mp hi
    have hu := mem i hz
    obtain ⟨h₁,h₂⟩ : (cut m).val ≤ i ∧ i < 48-(cut e).val := by simpa using hp
    have hm : (48+i)%48=i := by omega
    simp [angleUsed,firstAngle,hm,Fin.le_def,Fin.rev]
    omega

theorem column_outer {S s m e z} (b : CaseBody S s m e z) (g : Grid) {i j : Nat}
    (hi : i<g.cells) (hj : j<(meshAngles g m e).length) :
    let a := (meshAngles g m e).getD j 0
    let k := firstAngle a
    let mid := (gridLeft g.cells i+gridRight g.cells i)/2
    let loss := column b g (deficitIndex g i (48≤a))
    column b g (supportIndex g j false)/(co k:ℝ)-loss ≤ (si k:ℝ)/co k*mid ∧
    column b g (supportIndex g j true)/(si k:ℝ)-loss ≤ (co k:ℝ)/si k*(1-mid) := by
  dsimp only
  let a := (meshAngles g m e).getD j 0
  have ha : a ∈ meshAngles g m e := by dsimp [a];rw [List.getD_eq_getElem _ _ hj];exact List.getElem_mem hj
  let k := firstAngle a
  let side := decide (48≤a)
  have hc : 0<(co k:ℝ) := by exact_mod_cast (table k).1
  have hs : 0<(si k:ℝ) := by exact_mod_cast (table k).2.2.1
  obtain ⟨hl,h,hr⟩ := grid_bounds hi
  let body := finitePoseBody b.toFinitePoses
  have hh := (framed_body body side).outer_rows hc hs (pose_used b (mesh_pose_used g m e ha)) h hl hr
  rw [(frame_means body side h.le hl hr).1] at hh
  rw [column_support b g hj,column_support b g hj,column_deficit b g hi]
  exact hh

end AmbidextrousSofa
