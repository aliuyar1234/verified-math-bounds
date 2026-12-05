import Grothendieck.PureSeries

open Filter Metric Set Polynomial MeasureTheory
open scoped Topology Real Polynomial

namespace Grothendieck.Pure

theorem scalarCoefficient_nonneg (n : ℕ) : 0≤scalarCoefficient n := by
  unfold scalarCoefficient
  split
  · positivity
  · exact le_rfl

private noncomputable def phaseKernel (z : ℂ) := densityKernel (fun p => Cell.unitPhase p.1) z z

private theorem phaseKernel_taylor (n : ℕ) :
    taylorCoefficient phaseKernel n=(Real.pi:ℂ)*(scalarCoefficient n:ℂ) := by
  change taylorCoefficient (fun z => densityKernel (fun p => Cell.unitPhase p.1) z z) n=_
  have he := helper_taylor (X:ℂ[X]) X (by simp) (by simp) n
  simp only [eval_X,coeff_X_pow] at he
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (by omega))] at he
  · simpa only [ite_true,one_mul] using he
  · intro j _ hj
    simp [Ne.symm hj]

private theorem phaseKernel_series {r : ℝ} (hr : 0≤r) (hr' : r<1) :
    HasSum (fun n => (Real.pi*(scalarCoefficient n:ℝ))*r^n) (phaseKernel r).re := by
  have ha : AnalyticOnNhd ℂ phaseKernel (ball 0 1) := by
    apply (densityKernel_analytic (F:=fun p => Cell.unitPhase p.1) (Cell.unitPhase_measurable.comp measurable_fst)
      (fun p => (Cell.unitPhase_norm p.1).le) (X:=id) (Y:=id) differentiable_id differentiable_id).mono
    intro z hz
    have hh := (Complex.abs_re_le_norm z).trans_lt (show ‖z‖<1 by simpa using hz)
    exact ⟨hh,hh⟩
  have hh := Complex.hasSum_taylorSeries_on_ball ha.differentiableOn (z:=(r:ℂ))
    (show (r:ℂ)∈ball (0:ℂ) 1 by simpa [abs_of_nonneg hr] using hr')
  have hs : HasSum (fun n => taylorCoefficient phaseKernel n*(r:ℂ)^n) (phaseKernel r) := by
    convert! hh using 1
    funext j
    simp [taylorCoefficient,smul_eq_mul]
    ring
  simp_rw [phaseKernel_taylor] at hs
  convert! Complex.reCLM.hasSum hs using 1
  funext j
  simp [← Complex.ofReal_ratCast,← Complex.ofReal_mul,← Complex.ofReal_pow]

private theorem phaseKernel_real_bound {r : ℝ} (hr : 0≤r) (hr' : r<1) : (phaseKernel r).re≤1 := by
  have hs : |((r:ℂ)).re|<1 := by simpa [abs_of_nonneg hr] using hr'
  have hh := densityKernel_norm_le (fun p => (Cell.unitPhase_norm p.1).le) hs hs
  have hpos : 0<1-r^2 := by nlinarith
  apply (Complex.re_le_norm _).trans
  change ‖densityKernel (fun p => Cell.unitPhase p.1) _ _‖≤_
  apply hh.trans
  rw [← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hpos,Complex.ofReal_re,div_self hpos.ne',one_mul]

/-- Every finite set of scalar phase coefficients has total mass at most one.
The estimate follows by approaching the endpoint from inside the analytic disk. -/
theorem finite_mass (s : Finset ℕ) : ∑ n∈s, Real.pi*(scalarCoefficient n:ℝ) ≤ 1 := by
  let f (r : ℝ) := ∑ n∈s, Real.pi*(scalarCoefficient n:ℝ)*r^n
  have hf : Continuous f := by unfold f; fun_prop
  have ht := (hf.continuousAt (x:=1)).continuousWithinAt (s:=Iio (1:ℝ))
  have h : f 1≤1 := by
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0:ℝ)<1))] with r hr hpos
    have h₀ : 0<r := hpos
    have hs := phaseKernel_series h₀.le hr
    apply le_trans _ (phaseKernel_real_bound h₀.le hr)
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum s (fun n _ => by
      have hh : (0:ℝ)≤scalarCoefficient n := by exact_mod_cast scalarCoefficient_nonneg n
      positivity)
  simpa only [f,one_pow,mul_one] using h

end Grothendieck.Pure
