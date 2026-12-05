import Grothendieck.Density
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntegral

open MeasureTheory Set Metric Filter
open scoped Topology

namespace Grothendieck

/-- Differentiate a bounded measurable observable against a two-parameter Gaussian weight. -/
theorem gaussianLaplace_differentiableOn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s t : Ω → ℝ) (hs : Measurable s) (ht : Measurable t)
    (hs0 : ∀ p, 0 ≤ s p) (ht0 : ∀ p, 0 ≤ t p)
    (hi : ∀ δ : ℝ, 0 < δ → Integrable (fun p => Real.exp (-δ*(s p+t p))) μ)
    (f : Ω → ℂ) (hf : Measurable f) (hf1 : ∀ p, ‖f p‖ ≤ 1)
    {U : Set ℂ} (hU : IsOpen U) (A a b : ℂ → ℂ)
    (hA : DifferentiableOn ℂ A U) (ha : DifferentiableOn ℂ a U) (hb : DifferentiableOn ℂ b U)
    (ha0 : ∀ z ∈ U, 0 < (a z).re) (hb0 : ∀ z ∈ U, 0 < (b z).re) :
    DifferentiableOn ℂ (fun z => ∫ p, f p * (A z * Complex.exp
      (-(a z)*(s p : ℂ) - (b z)*(t p : ℂ))) ∂μ) U := by
  intro x hx
  let δ := min (a x).re (b x).re / 2
  have hd : 0 < δ := by dsimp [δ]; positivity [ha0 x hx, hb0 x hx]
  have hda : δ < (a x).re := by
    dsimp [δ]; linarith [min_le_left (a x).re (b x).re, ha0 x hx]
  have hdb : δ < (b x).re := by
    dsimp [δ]; linarith [min_le_right (a x).re (b x).re, hb0 x hx]
  have cm (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U) : ContinuousAt g x :=
    (hg x hx).continuousWithinAt.continuousAt (hU.mem_nhds hx)
  let C := ‖A x‖+1
  let V := {z | z ∈ U ∧ δ < (a z).re ∧ δ < (b z).re ∧ ‖A z‖ < C}
  have hV : V ∈ 𝓝 x := by
    filter_upwards [hU.mem_nhds hx,
      (Complex.continuous_re.continuousAt.comp (cm a ha)).eventually_const_lt hda,
      (Complex.continuous_re.continuousAt.comp (cm b hb)).eventually_const_lt hdb,
      (cm A hA).norm.eventually_lt_const (show ‖A x‖ < C by dsimp [C]; linarith)] with z hz h₁ h₂ h₃
    exact ⟨hz,h₁,h₂,h₃⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  let d := r/3
  have hdpos : 0 < d := by dsimp [d]; positivity
  let B p := C*Real.exp (-δ*(s p+t p))
  have hBi : Integrable B μ := (hi δ hd).const_mul C
  let F z p := f p * (A z * Complex.exp (-(a z)*(s p : ℂ) - (b z)*(t p : ℂ)))
  let D z p := f p * (deriv A z * Complex.exp (-(a z)*(s p : ℂ) - (b z)*(t p : ℂ)) +
    A z * (Complex.exp (-(a z)*(s p : ℂ) - (b z)*(t p : ℂ)) *
    (-(deriv a z)*(s p : ℂ) - (deriv b z)*(t p : ℂ))))
  have hder z (hz : z ∈ U) (p : Ω) : HasDerivAt (fun y => F y p) (D z p) z := by
    have dd (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U) := ((hg z hz).differentiableAt
      (hU.mem_nhds hz)).hasDerivAt
    have de := (((dd a ha).neg.mul_const (s p : ℂ)).sub ((dd b hb).mul_const (t p : ℂ))).cexp
    convert! (((dd A hA).mul de).const_mul (f p)) using 1
  have hbd z (hz : z ∈ ball x r) (p : Ω) : ‖F z p‖ ≤ B p := by
    obtain ⟨_,h₁,h₂,h₃⟩ := hball hz
    dsimp only [F,B]
    rw [norm_mul, norm_mul, Complex.norm_exp]
    simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    have he : -(a z).re*s p - (b z).re*t p ≤ -δ*(s p+t p) := by
      nlinarith [mul_le_mul_of_nonneg_right h₁.le (hs0 p), mul_le_mul_of_nonneg_right h₂.le (ht0 p)]
    calc
      _ ≤ 1 * (‖A z‖ * Real.exp (-(a z).re*s p - (b z).re*t p)) :=
        mul_le_mul_of_nonneg_right (hf1 p) (by positivity)
      _ ≤ _ := by
        rw [one_mul]
        exact mul_le_mul h₃.le (Real.exp_le_exp.mpr he) (Real.exp_nonneg _) (by dsimp [C]; positivity)
  have small : ball x d ⊆ ball x r := Metric.ball_subset_ball (by dsimp [d]; linarith)
  have localBall (z) (hz : z ∈ ball x d) : closedBall z d ⊆ ball x r := by
    intro w hw
    rw [mem_ball] at hz ⊢
    rw [mem_closedBall] at hw
    dsimp [d] at hz hw
    linarith [dist_triangle w z x]
  have hFmeas z : Measurable (F z) := by dsimp [F]; fun_prop
  have hDmeas z : Measurable (D z) := by dsimp [D]; fun_prop
  have hFx : Integrable (F x) μ :=
    hBi.mono' (hFmeas x).aestronglyMeasurable (ae_of_all _ (hbd x (mem_ball_self hr)))
  have hbder : ∀ᵐ p ∂μ, ∀ z ∈ ball x d, ‖D z p‖ ≤ B p/d := by
    apply ae_of_all
    intro p z hz
    rw [← (hder z (hball (small hz)).1 p).deriv]
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hdpos
    · exact DifferentiableOn.diffContOnCl_ball (fun u hu => (hder u hu p).differentiableAt.differentiableWithinAt)
        ((localBall z hz).trans (fun u hu => (hball hu).1))
    · intro u hu
      exact hbd u (localBall z hz (sphere_subset_closedBall hu)) p
  have hfinal := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F)
    (F' := D) (bound := fun p => B p/d) (Metric.ball_mem_nhds x hdpos)
    (Eventually.of_forall (fun z => (hFmeas z).aestronglyMeasurable)) hFx
    (hDmeas x).aestronglyMeasurable hbder (hBi.div_const d)
    (ae_of_all _ (fun p z hz => hder z (hball (small hz)).1 p))
  exact hfinal.2.differentiableAt.differentiableWithinAt

/-- The diagonal density integrated against an arbitrary bounded measurable observable is
holomorphic on the entire open strip of admissible real parts. -/
theorem diagonalDensity_analytic (f : (ℝ×ℝ) × (ℝ×ℝ) → ℂ) (hf : Measurable f)
    (hf1 : ∀ p, ‖f p‖ ≤ 1) :
    AnalyticOnNhd ℂ (fun z => ∫ p, f p * diagonalDensity z p) {z : ℂ | |z.re| < 1} := by
  let U := {z : ℂ | |z.re| < 1}
  have hU : IsOpen U := isOpen_lt Complex.continuous_re.abs continuous_const
  have nz {z : ℂ} (hz : z ∈ U) : 1+z ≠ 0 ∧ 1-z ≠ 0 := by
    obtain ⟨hl,hu⟩ := abs_lt.mp (show |z.re| < 1 from hz)
    constructor <;> intro he <;> have := congrArg Complex.re he <;> simp at this <;> linarith
  have d1 : DifferentiableOn ℂ (fun z : ℂ => (1+z)⁻¹) U := by
    intro z hz
    exact ((differentiableAt_const (1 : ℂ)).add differentiableAt_id).inv (nz hz).1 |>.differentiableWithinAt
  have d2 : DifferentiableOn ℂ (fun z : ℂ => (1-z)⁻¹) U := by
    intro z hz
    exact ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).inv (nz hz).2 |>.differentiableWithinAt
  have d0 : DifferentiableOn ℂ (fun z : ℂ => ((Real.pi : ℂ)^2*(1-z^2))⁻¹) U := by
    intro z hz
    have hn : (Real.pi : ℂ)^2*(1-z^2) ≠ 0 := by
      rw [show 1-z^2 = (1+z)*(1-z) by ring]
      exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast Real.pi_ne_zero)) (mul_ne_zero (nz hz).1 (nz hz).2)
    fun_prop (disch := assumption)
  have spa : ∀ z ∈ U, 0 < ((1+z)⁻¹).re := by
    intro z hz
    rw [Complex.inv_re]
    apply div_pos _ (Complex.normSq_pos.mpr (nz hz).1)
    simp; linarith [(abs_lt.mp (show |z.re| < 1 from hz)).1]
  have spb : ∀ z ∈ U, 0 < ((1-z)⁻¹).re := by
    intro z hz
    rw [Complex.inv_re]
    apply div_pos _ (Complex.normSq_pos.mpr (nz hz).2)
    simp; linarith [(abs_lt.mp (show |z.re| < 1 from hz)).2]
  simp_rw [diagonalDensity_exp]
  apply DifferentiableOn.analyticOnNhd _ hU
  exact gaussianLaplace_differentiableOn volume _ _ (by unfold planarSq; fun_prop)
    (by unfold planarSq; fun_prop) (fun _ => by unfold planarSq; positivity)
    (fun _ => by unfold planarSq; positivity) (fun _ hd => integrable_planarPair hd)
    f hf hf1 hU _ _ _ d0 d1 d2 spa spb

end Grothendieck
