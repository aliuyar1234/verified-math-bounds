import AmbidextrousSofa.PhysicalCells

namespace AmbidextrousSofa.Slices
open Set MeasureTheory intervalIntegral

theorem SliceBody.inner_row {s z} (b : SliceBody s z) {c sn l r : ℝ}
    (hc : 0<c) (hs : 0<sn) (unit : c^2+sn^2=1) (pose : UpwardPose s c sn z)
    (h : l<r) (hl : 0≤l) (hr : r≤1) :
    let P := leftWall s c sn
    let Q := rightWall s c sn
    let a := c^2+(sn-c)*z+sn*P-c*Q
    (1-1/c)*z-P/c+sn/c*((l+r)/2)-hingeMean l r a/(sn*c) ≤ mean l r (top s z) := by
  dsimp only
  let P := leftWall s c sn
  let Q := rightWall s c sn
  let a := c^2+(sn-c)*z+sn*P-c*Q
  let f := fun x : ℝ => (sn/c)*x+((1-1/c)*z-P/c)
  let g := fun x : ℝ => -(1/(sn*c))*(max 0 (x-a))
  have fi : Continuous f := by dsimp [f];fun_prop
  have gi : Continuous g := by dsimp [g];fun_prop
  have hint := inside_integrable b.integrable_extrema.2 h.le hl hr
  have hh : mean l r (fun x => f x+g x) ≤ mean l r (top s z) := by
    apply mean_mono h ((fi.intervalIntegrable l r).add (gi.intervalIntegrable l r)) hint
    intro x hx
    have hu := (normalized_walls b.compact b.nonempty hc hs pose (extrema_mem b.compact
      (b.proj.symm ▸ (show x ∈ Icc 0 1 from ⟨hl.trans hx.1,hx.2.trans hr⟩))).2).2
    change upper s x ≤ max ((P+z-sn*x)/c) ((Q+z-c*(1-x))/sn) at hu
    rw [upper_wall_hinge hc hs unit] at hu
    have he : f x+g x = z-((P+z-sn*x)/c+max 0 (x-a)/(sn*c)) := by dsimp [f,g];ring
    rw [he]
    exact sub_le_sub_left hu z
  rw [mean_add (fi.intervalIntegrable l r) (gi.intervalIntegrable l r)] at hh
  have he : mean l r f=sn/c*((l+r)/2)+((1-1/c)*z-P/c) := mean_linear h _ _
  have ge : mean l r g= -(1/(sn*c))*hingeMean l r a := mean_scale .. 
  rw [he,ge] at hh
  change _+_-hingeMean l r a/(sn*c) ≤ _
  exact (by ring : _ = _).le.trans hh

theorem SliceBody.secant_row {s z} (b : SliceBody s z) {c sn l r A B : ℝ}
    (hc : 0<c) (hs : 0<sn) (unit : c^2+sn^2=1) (pose : UpwardPose s c sn z)
    (h : l<r) (hl : 0≤l) (hr : r≤1) (hAB : A<B)
    (ha : c^2+(sn-c)*z+sn*leftWall s c sn-c*rightWall s c sn ∈ Icc A B) :
    let P := leftWall s c sn
    let Q := rightWall s c sn
    let a := c^2+(sn-c)*z+sn*P-c*Q
    let slope := (hingeMean l r B-hingeMean l r A)/(B-A)
    (1-1/c)*z-P/c+sn/c*((l+r)/2)-
      (hingeMean l r A+slope*(a-A))/(sn*c) ≤ mean l r (top s z) := by
  dsimp only
  have he := b.inner_row hc hs unit pose h hl hr
  exact (sub_le_sub_left (div_le_div_of_nonneg_right (hingeMean_secant h hAB ha)
    (mul_nonneg hs.le hc.le)) _).trans he

end AmbidextrousSofa.Slices
