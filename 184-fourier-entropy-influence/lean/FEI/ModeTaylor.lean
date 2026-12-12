module

public import FEI.Mode
public import FEI.ModeUpper
public import Mathlib.Analysis.Convex.Deriv

/-! The two-point envelope at a ratio of at least one.
A cubic bound for the logarithm controls the second derivative of G
on the entire open segment. Subtract the corresponding polynomial of
degree five and use concavity, including the endpoints by continuity. -/
@[expose] public section
noncomputable section
namespace FEI
open Real Set

private theorem log_cubic {z : ℝ} (hz : -1 < z) :
    log (1+z) ≤ z - z^2/2 + z^3/3 := by
  let f (x : ℝ) := x - x^2/2 + x^3/3 - log (1+x)
  have hd (x : ℝ) (hx : -1 < x) : HasDerivAt f (x^3/(1+x)) x := by
    have dt := hasDerivAt_id' x
    have hp : 0 < 1+x := by linarith
    have he := ((dt.sub ((dt.pow 2).div_const 2)).add ((dt.pow 3).div_const 3)).sub
      ((dt.const_add 1).log hp.ne')
    convert he using 1
    norm_num
    field_simp
    ring
  have he : f 0 = 0 := by simp [f]
  suffices hh : f 0 ≤ f z by rw [he] at hh; exact sub_nonneg.mp hh
  rcases le_total z 0 with h|h
  · have H : AntitoneOn f (Icc z 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun x hx => (hd x (hz.trans_le hx.1)).continuousAt.continuousWithinAt
      · rw [interior_Icc]
        exact fun x hx => (hd x (hz.trans hx.1)).differentiableAt.differentiableWithinAt
      rw [interior_Icc]
      intro x hx
      rw [(hd x (hz.trans hx.1)).deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (by linarith [hx.1])
      rw [show (3:ℕ) = 2+1 by rfl,pow_succ]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx.2.le
    exact H ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
  · have H : MonotoneOn f (Icc 0 z) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun x hx => (hd x (by linarith [hx.1])).continuousAt.continuousWithinAt
      · rw [interior_Icc]
        exact fun x hx => (hd x (by linarith [hx.1])).differentiableAt.differentiableWithinAt
      rw [interior_Icc]
      intro x hx
      have hp := hx.1
      rw [(hd x (by linarith)).deriv]
      positivity
    exact H ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h

private theorem mode_poly {y a A B C D : ℝ} (ha : |a| < 1) (hy : 1 ≤ y)
    (hh : ∀ t : ℝ, -1 < t → t < 1 →
      G'' (y+t) ≤ 2*A + 6*B*t + 12*C*t^2 + 20*D*t^3) :
    mode a y ≤ A + B*a + C*(1+a^2) + D*(a+a^3) := by
  let f (t : ℝ) := G (y+t) - (A*t^2 + B*t^3 + C*t^4 + D*t^5)
  let g (t : ℝ) := G' (y+t) - (2*A*t + 3*B*t^2 + 4*C*t^3 + 5*D*t^4)
  let h (t : ℝ) := G'' (y+t) - (2*A + 6*B*t + 12*C*t^2 + 20*D*t^3)
  have hc : Continuous f := by
    have := continuous_G
    unfold f
    fun_prop
  have hd (t : ℝ) (ht : -1 < t) : HasDerivAt f (g t) t := by
    have dt := hasDerivAt_id' t
    have hg := (G_deriv (by linarith : y+t ≠ 0)).comp t (dt.const_add y)
    have H := hg.sub (((((dt.pow 2).const_mul A).add ((dt.pow 3).const_mul B)).add
      ((dt.pow 4).const_mul C)).add ((dt.pow 5).const_mul D))
    convert H using 1
    · rfl
    unfold g
    norm_num
    ring
  have hd' (t : ℝ) (ht : -1 < t) : HasDerivAt g (h t) t := by
    have dt := hasDerivAt_id' t
    have hg := (G'_deriv (by linarith : y+t ≠ 0)).comp t (dt.const_add y)
    have H := hg.sub ((((dt.const_mul (2*A)).add ((dt.pow 2).const_mul (3*B))).add
      ((dt.pow 3).const_mul (4*C))).add ((dt.pow 4).const_mul (5*D)))
    convert H using 1
    · rfl
    unfold h
    norm_num
    ring
  have H : ConcaveOn ℝ (Icc (-1) 1) f := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (f' := g) (f'' := h)
      (convex_Icc _ _) hc.continuousOn
    · rw [interior_Icc]
      exact fun t ht => (hd t ht.1).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun t ht => (hd' t ht.1).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun t ht => sub_nonpos.mpr (hh t ht.1 ht.2)
  obtain ⟨hl,hu⟩ := abs_lt.mp ha
  have he := H.2 (show (1:ℝ) ∈ Icc (-1) 1 by constructor <;> norm_num)
    (show (-1:ℝ) ∈ Icc (-1) 1 by constructor <;> norm_num)
    (show 0 ≤ (1+a)/2 by linarith) (show 0 ≤ (1-a)/2 by linarith) (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    show (1+a)/2*1+(1-a)/2*(-1) = a by ring] at he
  unfold f at he
  rw [← sub_eq_add_neg] at he
  have hp : 0 < 2*(1-a^2) := by nlinarith
  rw [mode,div_le_iff₀ hp]
  linarith only [he]

theorem mode_upper {a y : ℝ} (ha : |a| < 1) (hy : 1 ≤ y) :
    mode a y ≤ modeUpper a y := by
  have hp : 0 < y := by linarith
  apply le_trans (mode_poly (A := 3+2*log y) (B := 2/(3*y)) (C := -1/(6*y^2))
    (D := 1/(15*y^3)) ha hy ?_)
  · unfold modeUpper
    exact le_of_eq (by ring)
  intro t ht _
  have hx : 0 < y+t := by linarith
  have H := log_cubic (show -1 < t/y from (lt_div_iff₀ hp).mpr (by linarith))
  rw [show 1+t/y = (y+t)/y by field_simp,log_div hx.ne' hp.ne'] at H
  rw [G'',log_pow]
  push_cast
  simp only [div_eq_mul_inv,mul_inv,← inv_pow] at H ⊢
  linarith only [H]

end FEI
