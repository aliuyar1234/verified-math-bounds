import AmbidextrousSofa.BodyGrid
import AmbidextrousSofa.PhysicalStrips
import AmbidextrousSofa.PhysicalHinge
import AmbidextrousSofa.PhysicalSupports

namespace AmbidextrousSofa
open Set MeasureTheory unitInterval Schedule Slices

def previous (k : Fin 8) : Fin 8 := ⟨k.val-1,by omega⟩
theorem previous_lt {k : Fin 8} (h : 0<k.val) : previous k<k := by change k.val-1<k.val;omega

structure CaseBody (S s : Set Plane) (m e : Fin 8) (z : ℝ) : Prop extends FinitePoses S s m e z where
  middle : 0<m.val → CellStrip s z (slopeAt (previous m)) (slopeAt m) (inverseCosAt m)
  exit : 0<e.val → CellStrip s z (-(slopeAt e)) (-(slopeAt (previous e))) (inverseCosAt e)

theorem Motion.to_case_body {S : Set Plane} (compact : IsCompact S) (connected : IsConnected S)
    {g : ℝ} {a : Motion} (move : AdmitsMotion S g a)
    (large : ENNReal.ofReal screeningThreshold ≤ volume S) :
    ∃ (m e : Fin 8) (s : Set Plane) (z : ℝ), excludedPair (m,e)=false ∧ CaseBody S s m e z := by
  obtain ⟨m,e,s,z,he,⟨o,u,v,rfl,hc⟩,hp⟩ := a.to_finite_poses_witness compact connected move large
  have b := finitePoseBody hp
  have hz : 0≤z := by linarith [hp.scale.1]
  have hz' : z≤1 := by linarith [hp.scale.2]
  exact ⟨m,e,_,z,he,hp,fun hm => middle_cell_strip o b hz hz' hc _ (previous_lt hm),
    fun he => exit_cell_strip o b hz hz' move hc _ (previous_lt he)⟩

theorem strip_averages {s z} (b : SliceBody s z) {B k thickness l r : ℝ} (h : l<r) (hl : 0≤l) (hr : r≤1)
    (walls : ∀ p ∈ s, B+k*p.1 ≤ p.2 ∧ p.2 ≤ B+k*p.1+z*thickness) :
    B+k*((l+r)/2) ≤ mean l r (bottom s) ∧
    -B-k*((l+r)/2)+(1-thickness)*z ≤ mean l r (top s z) := by
  obtain ⟨hi,hj⟩ := b.integrable_extrema
  have h₁ := inside_integrable hi h.le hl hr
  have h₂ := inside_integrable hj h.le hl hr
  have extm (x) (hx : x ∈ Icc l r) := extrema_mem b.compact
    (b.proj.symm ▸ (show x ∈ Icc 0 1 from ⟨hl.trans hx.1,hx.2.trans hr⟩))
  have a : mean l r (fun x => k*x+B) ≤ mean l r (bottom s) := by
    apply mean_mono h ((by fun_prop : Continuous (fun x : ℝ => k*x+B)).intervalIntegrable _ _) h₁
    intro x hx
    simpa [add_comm,bottom] using (walls _ (extm x hx).1).1
  have d : mean l r (fun x => (-k)*x+((1-thickness)*z-B)) ≤ mean l r (top s z) := by
    apply mean_mono h ((by fun_prop : Continuous (fun x : ℝ => (-k)*x+((1-thickness)*z-B))).intervalIntegrable _ _) h₂
    intro x hx
    have hh := (walls _ (extm x hx).2).2
    change upper s x ≤ B+k*x+z*thickness at hh
    unfold top
    linarith only [hh]
  rw [mean_linear h] at a d
  constructor <;> linarith only [a,d]

end AmbidextrousSofa
