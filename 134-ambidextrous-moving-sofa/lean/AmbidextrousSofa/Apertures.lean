import AmbidextrousSofa.TurnSeparation

import AmbidextrousSofa.ColumnRows
import AmbidextrousSofa.AverageTent

namespace AmbidextrousSofa
open Set MeasureTheory Slices Schedule Radix Ordered

noncomputable def aperture (s : Set Plane) (z : ℝ) (a : Nat) : ℝ :=
  let k := firstAngle a
  let c := (co k:ℝ)
  let t := (si k:ℝ)
  c^2+(t-c)*z+t*poseColumn s z a false-c*poseColumn s z a true

theorem poseApex {c sn : ℝ} (hc : 0<c) (hs : 0<sn) (unit : c^2+sn^2=1)
    (P Q z : ℝ) :
    apex (sn/c) (c/sn) (P/c+z*(1/c-1)) (Q/sn+z*(1/sn-1)) =
      c^2+(sn-c)*z+sn*P-c*Q := by
  have he : sn/c+c/sn=1/(sn*c) := by
    field_simp
    linarith only [unit]
  unfold apex
  rw [he]
  field_simp
  ring

theorem aperture_initial {s z} (b : Slices.SliceBody s z) (hz : z ∈ Icc (1/5:ℝ) (61/100)) (a : Nat) :
    let k := firstAngle a
    let c := (co k:ℝ)
    let sn := (si k:ℝ)
    aperture s z a ∈ Icc (c^2+min ((sn-c-c*sn)/5) ((61/100)*(sn-c-c*sn)))
      (c^2+max ((sn-c+c*sn)/5) ((61/100)*(sn-c+c*sn))) := by
  dsimp only
  let k := firstAngle a
  have hc : 0<(co k:ℝ) := by exact_mod_cast (table k).1
  have hs : 0<(si k:ℝ) := by exact_mod_cast (table k).2.2.1
  obtain ⟨hl,hr⟩ := (framed_body b (48≤a)).wall_bounds hc hs
  exact initial_aperture hc hs hz hl hr

theorem column_inner_mean {S s m e z} (b : CaseBody S s m e z) (g : Grid) {i j : Nat}
    (hi : i<g.cells) (hj : j<(meshAngles g m e).length) :
    let a := (meshAngles g m e).getD j 0
    let k := firstAngle a
    let c := (co k:ℝ)
    let sn := (si k:ℝ)
    let P := column b g (supportIndex g j false)
    let Q := column b g (supportIndex g j true)
    mean (gridLeft g.cells i) (gridRight g.cells i)
      (tent (sn/c) (c/sn) (P/c+z*(1/c-1)) (Q/sn+z*(1/sn-1))) ≤
      column b g (deficitIndex g i (!(decide (48≤a)))) := by
  dsimp only
  let a := (meshAngles g m e).getD j 0
  let k := firstAngle a
  let side := decide (48≤a)
  have ha : a ∈ meshAngles g m e := by dsimp [a];rw [List.getD_eq_getElem _ _ hj];exact List.getElem_mem hj
  let body := finitePoseBody b.toFinitePoses
  let f := framed_body body side
  have hc : 0<(co k:ℝ) := by exact_mod_cast (table k).1
  have hs : 0<(si k:ℝ) := by exact_mod_cast (table k).2.2.1
  obtain ⟨hl,hr,hu⟩ := grid_bounds hi
  rw [column_support b g hj,column_support b g hj,column_deficit b g hi,← (frame_means body side hr.le hl hu).2]
  apply mean_mono hr ((by unfold tent;fun_prop : Continuous (tent _ _ _ _)).intervalIntegrable _ _)
    (inside_integrable f.integrable_extrema.2 hr.le hl hu)
  intro x hx
  have hey := (extrema_mem f.compact (f.proj.symm ▸ (show x ∈ Icc 0 1 from ⟨hl.trans hx.1,hx.2.trans hu⟩))).2
  exact (PoseSupport.fromWalls_valid f.compact f.nonempty hc hs (pose_used b (mesh_pose_used g m e ha)) _ hey).2.2

theorem column_aperture {S s m e z} (b : CaseBody S s m e z) (g : Grid) {j : Nat} (hj : j<(meshAngles g m e).length) :
    let a := (meshAngles g m e).getD j 0
    let k := firstAngle a
    let c := (co k:ℝ)
    let sn := (si k:ℝ)
    apex (sn/c) (c/sn) (column b g (supportIndex g j false)/c+z*(1/c-1))
      (column b g (supportIndex g j true)/sn+z*(1/sn-1))=aperture s z a := by
  dsimp only
  let k := firstAngle ((meshAngles g m e).getD j 0)
  have hc : 0<(co k:ℝ) := by exact_mod_cast (table k).1
  have hs : 0<(si k:ℝ) := by exact_mod_cast (table k).2.2.1
  have unit : (co k:ℝ)^2+(si k:ℝ)^2=1 := by exact_mod_cast (table k).2.2.2.1
  rw [column_support b g hj,column_support b g hj,poseApex hc hs unit]
  rfl

end AmbidextrousSofa
