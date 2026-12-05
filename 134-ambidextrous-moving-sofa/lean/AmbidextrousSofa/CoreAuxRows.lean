import AmbidextrousSofa.Auxiliary

namespace AmbidextrousSofa
open Set

noncomputable def excessSlope (q l u : ℝ) :=
  if l<u then ((max 0 (u-q))^2-(max 0 (l-q))^2)/(u-l) else 0
noncomputable def excessLine (q l u x : ℝ) :=
  (max 0 (l-q))^2+excessSlope q l u*(x-l)

theorem excessLine_upper {q l u x : ℝ} (h : x ∈ Icc l u) :
    (max 0 (x-q))^2 ≤ excessLine q l u x := by
  rcases lt_or_eq_of_le (h.1.trans h.2) with hl | rfl
  · have hh := excess_square_secant (q:=q) h.1 h.2 hl
    unfold excessLine excessSlope
    rw [ite_eq_left hl]
    refine hh.trans_eq ?_
    field_simp [sub_ne_zero.mpr hl.ne']
    ring
  · have e := le_antisymm h.2 h.1
    simp [e,excessLine,excessSlope]

theorem J_secant_delta {t B C l u : ℝ} (ht : 0<t) (h : B-C ∈ Icc l u) :
    1+prefixLoss (1/4) t B+prefixLoss (1/4) t C+l*u/(4*t)
      -(l+u)*(B-C)/(4*t) ≤ J t B C := by
  have hh := div_le_div_of_nonneg_right (square_secant h.1 h.2) (by positivity : 0≤4*t)
  rw [sub_div] at hh
  unfold J
  linarith only [hh]

theorem J_excess_plane {t B C lB uB lC uC : ℝ} (ht : 0<t)
    (b : B ∈ Icc lB uB) (c : C ∈ Icc lC uC) (w : ℝ) :
    1+(2*w*(B+C)-w^2)/(4*t)-
      (excessLine (t/4) lB uB B+excessLine (t/4) lC uC C)/(2*t) ≤ J t B C := by
  have hB := excessLine_upper (q:=t/4) b
  have hC := excessLine_upper (q:=t/4) c
  have ha := div_le_div_of_nonneg_right (add_le_add hB hC) (by positivity : 0≤2*t)
  have htang := div_le_div_of_nonneg_right (square_tangent w (B+C)) (by positivity : 0≤4*t)
  have h := prefix_excess_identity (1/4) t B C
  rw [show (1/4:ℝ)*t=t/4 by ring] at h
  unfold J
  linarith only [h,ha,htang]

end AmbidextrousSofa
