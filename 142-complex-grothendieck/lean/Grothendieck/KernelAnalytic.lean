import Grothendieck.IntegralTaylor
import Grothendieck.RealLaw
import Grothendieck.Holomorphic
import Mathlib.Analysis.Calculus.Deriv.Slope

open MeasureTheory Set Metric Filter
open scoped Topology

namespace Grothendieck

private theorem analytic_integral_of_local_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {U : Set ℂ} (hU : IsOpen U) (F : ℂ → Ω → ℂ) (hm : ∀ z, Measurable (F z))
    (hd : ∀ z ∈ U, ∀ p, DifferentiableAt ℂ (fun w => F w p) z)
    (hb : ∀ x ∈ U, ∃ B : Ω → ℝ, Integrable B μ ∧ ∀ᶠ z in 𝓝 x, ∀ p, ‖F z p‖ ≤ B p) :
    AnalyticOnNhd ℂ (fun z => ∫ p, F z p ∂μ) U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  intro x hx
  obtain ⟨B,hB,h⟩ := hb x hx
  have hn : ∀ᶠ z in 𝓝 x, z ∈ U ∧ ∀ p, ‖F z p‖ ≤ B p :=
    (show ∀ᶠ z in 𝓝 x, z ∈ U from hU.mem_nhds hx).and h
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hn
  let d := r/3
  have hdpos : 0 < d := by dsimp [d]; positivity
  have small : ball x d ⊆ ball x r := Metric.ball_subset_ball (by dsimp [d]; linarith)
  have localBall (z) (hz : z ∈ ball x d) : closedBall z d ⊆ ball x r := by
    intro w hw
    rw [mem_ball] at hz ⊢
    rw [mem_closedBall] at hw
    dsimp [d] at hz hw ⊢
    linarith [dist_triangle w z x]
  let D z p := deriv (fun w => F w p) z
  have hD : Measurable (D x) := by
    apply measurable_of_tendsto_metrizable' (𝓝[≠] x)
      (f := fun z p => slope (fun w => F w p) x z)
    · intro z
      simp only [slope_def_field]
      exact ((hm z).sub (hm x)).div_const _
    · apply tendsto_pi_nhds.mpr
      intro p
      exact hasDerivAt_iff_tendsto_slope.mp (hd x hx p).hasDerivAt
  have hbound : ∀ᵐ p ∂μ, ∀ z ∈ ball x d, ‖D z p‖ ≤ B p/d := by
    apply ae_of_all
    intro p z hz
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hdpos
    · exact DifferentiableOn.diffContOnCl_ball
        (fun w hw => (hd w hw p).differentiableWithinAt)
        ((localBall z hz).trans (fun w hw => (hball hw).1))
    · intro w hw
      exact (hball (localBall z hz (sphere_subset_closedBall hw))).2 p
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := D) (bound := fun p => B p/d)
    (Metric.ball_mem_nhds x hdpos) (Eventually.of_forall (fun z => (hm z).aestronglyMeasurable))
    (hB.mono' (hm x).aestronglyMeasurable (ae_of_all _ (hball (mem_ball_self hr)).2))
    hD.aestronglyMeasurable hbound (hB.div_const d)
    (ae_of_all _ (fun p z hz => (hd z (hball (small hz)).1 p).hasDerivAt))
  exact hi.2.differentiableAt.differentiableWithinAt

private theorem strip_denominators {w : ℂ} (hw : |w.re| < 1) :
    1+w ≠ 0 ∧ 1-w ≠ 0 ∧ (1 : ℂ)-w^2 ≠ 0 := by
  have h : 1+w ≠ 0 ∧ 1-w ≠ 0 := by
    constructor <;> intro he <;> have hh := congrArg Complex.re he <;> simp at hh <;>
      linarith [(abs_lt.mp hw).1,(abs_lt.mp hw).2]
  exact ⟨h.1,h.2,by rw [show (1 : ℂ)-w^2=(1+w)*(1-w) by ring]; exact mul_ne_zero h.1 h.2⟩

private theorem density_differentiable {w : ℂ} (hw : |w.re| < 1) (p : GaussianDiagonal) :
    DifferentiableAt ℂ (fun y => diagonalDensity y p) w := by
  obtain ⟨h₁,h₂,h₃⟩ := strip_denominators hw
  have h₄ : (Real.pi : ℂ)^2*(1-w^2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast Real.pi_ne_zero)) h₃
  simp only [diagonalDensity_exp]
  fun_prop (disch := assumption)

private theorem local_density_bound {X : ℂ → ℂ} {x : ℂ} (hX : ContinuousAt X x)
    (hx : |(X x).re| < 1) : ∃ B : GaussianDiagonal → ℝ, Integrable B ∧
      ∀ᶠ z in 𝓝 x, ∀ p, ‖diagonalDensity (X z) p‖ ≤ B p := by
  let a z := (1+X z)⁻¹
  let b z := (1-X z)⁻¹
  let c z := ((Real.pi : ℂ)^2*(1-(X z)^2))⁻¹
  obtain ⟨h₁,h₂,h₃⟩ := strip_denominators hx
  have h₄ : (Real.pi : ℂ)^2*(1-(X x)^2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast Real.pi_ne_zero)) h₃
  have ca : ContinuousAt a x := by dsimp [a]; fun_prop (disch := assumption)
  have cb : ContinuousAt b x := by dsimp [b]; fun_prop (disch := assumption)
  have cc : ContinuousAt c x := by dsimp [c]; fun_prop (disch := assumption)
  have ha : 0 < (a x).re := by
    rw [show (a x).re = (1+X x).re/(1+X x).normSq from Complex.inv_re _]
    apply div_pos _ (Complex.normSq_pos.mpr h₁)
    simp; linarith [(abs_lt.mp hx).1]
  have hb : 0 < (b x).re := by
    rw [show (b x).re = (1-X x).re/(1-X x).normSq from Complex.inv_re _]
    apply div_pos _ (Complex.normSq_pos.mpr h₂)
    simp; linarith [(abs_lt.mp hx).2]
  let δ := min (a x).re (b x).re/2
  have δpos : 0 < δ := by dsimp [δ]; positivity
  have da : δ < (a x).re := by dsimp [δ]; linarith [min_le_left (a x).re (b x).re]
  have db : δ < (b x).re := by dsimp [δ]; linarith [min_le_right (a x).re (b x).re]
  let C := ‖c x‖+1
  refine ⟨fun p => C*Real.exp (-δ*(planarSq p.1+planarSq p.2)),
    (integrable_planarPair δpos).const_mul C,?_⟩
  filter_upwards [(Complex.continuous_re.continuousAt.comp ca).eventually_const_lt da,
    (Complex.continuous_re.continuousAt.comp cb).eventually_const_lt db,
    cc.norm.eventually_lt_const (show ‖c x‖ < C by dsimp [C]; linarith)] with z hza hzb hzc p
  rw [diagonalDensity_exp, norm_mul, Complex.norm_exp]
  change ‖c z‖ * Real.exp ((-(a z)*(planarSq p.1 : ℂ) - (b z)*(planarSq p.2 : ℂ)).re) ≤ _
  apply mul_le_mul hzc.le _ (Real.exp_nonneg _) (by dsimp [C]; positivity)
  apply Real.exp_le_exp.mpr
  simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  have hpos (q) : 0 ≤ planarSq q := by unfold planarSq; positivity
  change δ < (a z).re at hza
  change δ < (b z).re at hzb
  nlinarith [mul_le_mul_of_nonneg_right hza.le (hpos p.1),mul_le_mul_of_nonneg_right hzb.le (hpos p.2)]

/-- A pair of entire covariance maps gives an analytic extension of the physical
rounding response wherever both covariance real parts lie strictly between -1 and 1. -/
theorem densityKernel_analytic {F : ℂ × ℂ → ℂ} (hF : Measurable F) (hn : ∀ p, ‖F p‖ ≤ 1)
    {X Y : ℂ → ℂ} (hX : Differentiable ℂ X) (hY : Differentiable ℂ Y) :
    AnalyticOnNhd ℂ (fun z => densityKernel F (X z) (Y z))
      {z | |(X z).re| < 1 ∧ |(Y z).re| < 1} := by
  have hf : Measurable (diagonalResponse F) := by unfold diagonalResponse; fun_prop
  unfold densityKernel
  apply analytic_integral_of_local_bound
  · exact (isOpen_lt (Complex.continuous_re.comp hX.continuous).abs continuous_const).inter
      (isOpen_lt (Complex.continuous_re.comp hY.continuous).abs continuous_const)
  · intro z
    simp only [diagonalDensity_exp]
    unfold planarSq
    fun_prop
  · intro z hz p
    exact (((density_differentiable hz.1 _).comp z (hX z)).mul
      ((density_differentiable hz.2 _).comp z (hY z))).const_mul (diagonalResponse F p)
  · intro x hx
    obtain ⟨B,hB,hbd⟩ := local_density_bound (hX x).continuousAt hx.1
    obtain ⟨C,hC,hcd⟩ := local_density_bound (hY x).continuousAt hx.2
    refine ⟨fun p => B p.1*C p.2,?_,?_⟩
    · rw [Measure.volume_eq_prod]; exact hB.mul_prod hC
    filter_upwards [hbd,hcd] with z h₁ h₂ p
    have hc : ‖diagonalResponse F p‖ ≤ 1 := by
      unfold diagonalResponse
      rw [norm_mul, norm_star]
      exact (mul_le_mul (hn _) (hn _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    simp only [norm_mul]
    exact (mul_le_of_le_one_left (by positivity) hc).trans
      (mul_le_mul (h₁ _) (h₂ _) (norm_nonneg _) ((norm_nonneg _).trans (h₁ _)))

/-- The Taylor coefficients for the actual two-input density are integrals of
pointwise density coefficients. The observable only needs to be measurable. -/
theorem densityKernel_taylorCoefficient {F : ℂ × ℂ → ℂ} (hF : Measurable F)
    (h1 : ∀ p, ‖F p‖ ≤ 1) {X Y : ℂ → ℂ} (hX : Differentiable ℂ X)
    (hY : Differentiable ℂ Y) (hx : |(X 0).re| < 1) (hy : |(Y 0).re| < 1) (n : ℕ) :
    taylorCoefficient (fun z => densityKernel F (X z) (Y z)) n =
      ∫ p : GaussianDiagonal × GaussianDiagonal, diagonalResponse F p *
        taylorCoefficient (fun z => diagonalDensity (X z) p.1 * diagonalDensity (Y z) p.2) n := by
  let U := {z : ℂ | |(X z).re| < 1 ∧ |(Y z).re| < 1}
  have hU : IsOpen U := (isOpen_lt (Complex.continuous_re.comp hX.continuous).abs continuous_const).inter
    (isOpen_lt (Complex.continuous_re.comp hY.continuous).abs continuous_const)
  obtain ⟨B,hB,hb⟩ := local_density_bound hX.continuous.continuousAt hx
  obtain ⟨C,hC,hc⟩ := local_density_bound hY.continuous.continuousAt hy
  have hu : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ U := hU.mem_nhds ⟨hx,hy⟩
  have hall := hu.and (hb.and hc)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hall
  have hr' : 0 < r/2 := by positivity
  have inside : closedBall (0 : ℂ) (r/2) ⊆ ball 0 r := Metric.closedBall_subset_ball (by linarith)
  let G (z : ℂ) (p : GaussianDiagonal × GaussianDiagonal) :=
    diagonalResponse F p * (diagonalDensity (X z) p.1 * diagonalDensity (Y z) p.2)
  have he (p : GaussianDiagonal × GaussianDiagonal) : taylorCoefficient (fun z => G z p) n =
      diagonalResponse F p * taylorCoefficient
        (fun z => diagonalDensity (X z) p.1 * diagonalDensity (Y z) p.2) n := by
    unfold G taylorCoefficient
    rw [iteratedDeriv_const_mul_field]
    ring
  simp_rw [← he]
  apply taylorCoefficient_integral volume G _ hr' _ _ (fun p => B p.1*C p.2)
  · rw [Measure.volume_eq_prod]; exact hB.mul_prod hC
  · intro z hz p
    have hh := hball (inside (sphere_subset_closedBall hz))
    have hj : ‖diagonalResponse F p‖ ≤ 1 := by
      unfold diagonalResponse
      rw [norm_mul,norm_star]
      exact (mul_le_mul (h1 _) (h1 _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    simp only [G,norm_mul]
    exact (mul_le_of_le_one_left (by positivity) hj).trans
      (mul_le_mul (hh.2.1 _) (hh.2.2 _) (norm_nonneg _) ((norm_nonneg _).trans (hh.2.1 _)))
  · have hmX := hX.continuous.measurable
    have hmY := hY.continuous.measurable
    have hmF : Measurable (diagonalResponse F) := by unfold diagonalResponse; fun_prop
    change Measurable (fun q : ℂ × (GaussianDiagonal × GaussianDiagonal) =>
      diagonalResponse F q.2 * (diagonalDensity (X q.1) q.2.1 * diagonalDensity (Y q.1) q.2.2))
    simp only [diagonalDensity_exp]
    unfold planarSq
    fun_prop
  · intro p z hz
    obtain ⟨hx',hy'⟩ := (hball (inside hz)).1
    exact ((((density_differentiable hx' _).comp z (hX z)).mul
      ((density_differentiable hy' _).comp z (hY z))).const_mul (diagonalResponse F p)).differentiableWithinAt
  · exact (densityKernel_analytic hF h1 hX hY).differentiableOn.mono
      fun _ hz => (hball (inside hz)).1

end Grothendieck
