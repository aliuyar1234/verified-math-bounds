module

public import Track175.Moments
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

/-! The two nonnegative linear tests in the density certificate. -/
noncomputable section
namespace Track175

open Set Real Filter MeasureTheory Metric
open scoped RealInnerProductSpace ComplexConjugate

def shifted (A : Set Torus) (u : Torus) := (fun x => x + u) ⁻¹' A

theorem measure_shifted (A : Set Torus) (u : Torus) :
    haar.real (shifted A u) = haar.real A := by
  rw [shifted, measureReal_def, measure_preimage_add_right, measureReal_def]

theorem measurable_shifted {A : Set Torus} (hA : MeasurableSet A) (u : Torus) :
    MeasurableSet (shifted A u) := (measurable_id.add measurable_const) hA

theorem correlation_eq {A : Set Torus} (hA : MeasurableSet A) (p : ℝ) (v : Space) :
    correlation p A v = haar.real (A ∩ shifted A (wrap p v)) / density A := by
  let u := wrap p v
  have he : (fun x => conj (bit A x) * bit A (x + u)) = bit (A ∩ shifted A u) := by
    funext x
    by_cases h : x ∈ A <;> by_cases ht : x + u ∈ A <;> simp [bit, shifted, h, ht]
  have hi : (∫ x, conj (bit A x) * bit A (x + u) ∂haar) =
      (haar.real (A ∩ shifted A u) : ℂ) := by
    rw [he, bit, integral_indicator (hA.inter (measurable_shifted hA u)), Pi.one_def,
      setIntegral_const]
    simp
  have h := autocorrelation hA (wrap p v)
  unfold u at hi
  rw [hi] at h
  have hh := Complex.hasSum_re h
  rw [← Complex.ofReal_div, Complex.ofReal_re] at hh
  simp only [character_exp, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hh
  exact hh.tsum_eq

theorem overlap_ineq {A : Set Torus} (hA : MeasurableSet A) (u : Torus) :
    2 * haar.real (A ∩ shifted A u) ≤ haar.real A + haar.real (A ∩ shifted A (u + u)) := by
  let B := shifted A u
  let C := shifted A (u + u)
  have he : B ∩ C = shifted (A ∩ B) u := by ext x; simp [B, C, shifted, add_assoc]
  have hi := measureReal_union_add_inter (μ := haar) (s := A ∩ B)
    ((measurable_shifted hA u).inter (measurable_shifted hA (u + u)))
  change haar.real ((A ∩ B) ∪ (B ∩ C)) + haar.real ((A ∩ B) ∩ (B ∩ C)) =
    haar.real (A ∩ B) + haar.real (B ∩ C) at hi
  have hu : (A ∩ B) ∪ (B ∩ C) ⊆ B := union_subset inter_subset_right inter_subset_left
  have ht : (A ∩ B) ∩ (B ∩ C) ⊆ A ∩ C :=
    fun _ h => ⟨h.1.1, h.2.2⟩
  have hh := add_le_add (measureReal_mono (μ := haar) hu) (measureReal_mono (μ := haar) ht)
  rw [hi, he, measure_shifted, ← two_mul, show haar.real B = haar.real A from measure_shifted A u]
    at hh
  exact hh

theorem wrap_half (p : ℝ) (v : Space) : wrap (p/2) v = wrap p v + wrap p v := by
  rw [← wrap_add]
  funext i
  simp only [wrap, PiLp.add_apply]
  congr 1
  ring

theorem radius_half (p : ℝ) (n : Mode) : radius (p/2) n = 2 * radius p n := by
  have he : waveVector (p/2) n = (2 : ℝ) • waveVector p n := by
    ext i
    simp [waveVector]
    ring
  simp [radius, he, norm_smul]

theorem line_pointwise {A : Set Torus} (hA : MeasurableSet A) (hd : 0 < density A)
    (p : ℝ) (v : Space) :
    0 ≤ 1 - 2 * correlation p A v + correlation (p/2) A v := by
  rw [correlation_eq hA, correlation_eq hA, wrap_half]
  have hi := overlap_ineq hA (wrap p v)
  change 2 * _ ≤ density A + _ at hi
  field_simp
  linarith

theorem correlation_continuous {A : Set Torus} (hA : MeasurableSet A) (hd : 0 < density A)
    (p : ℝ) : Continuous (correlation p A) := by
  refine continuous_tsum ?_ (weight_sum hA hd).summable ?_
  · intro i
    fun_prop
  · intro i x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg _ _)]
    exact mul_le_of_le_one_right (weight_nonneg _ _) (abs_cos_le_one _)

theorem ball_deriv_nonneg {f : Space → ℝ} (hc : Continuous f) (hn : ∀ x, 0 ≤ f x)
    {r y : ℝ} (h : HasDerivAt (fun s => ∫ x in ball (0 : Space) s, f x) y r) : 0 ≤ y := by
  have hm : Monotone (fun s => ∫ x in ball (0 : Space) s, f x) := by
    intro a b hab
    apply setIntegral_mono_set
    · exact (hc.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Space) b)).mono_set ball_subset_closedBall
    · exact Eventually.of_forall hn
    · exact Eventually.of_forall fun _ hx => ball_subset_ball hab hx
  rw [← h.deriv]
  exact hm.deriv_nonneg

def radial (p : ℝ) (A : Set Torus) (r : ℝ) :=
  ∑' n, weight A n * sinc (radius p n * r)

theorem radial_nonneg {A : Set Torus} (hA : MeasurableSet A) (hd : 0 < density A)
    (p : ℝ) {r : ℝ} (hr : 0 < r) (hr' : r < 2) : 0 ≤ radial p A r := by
  have hh := ball_deriv_nonneg (correlation_continuous hA hd p)
    (fun x => by rw [correlation_eq hA]; exact div_nonneg ENNReal.toReal_nonneg hd.le)
    (correlation_ball_deriv hA hd p hr hr')
  exact nonneg_of_mul_nonneg_left hh (by positivity)

theorem line_nonneg {A : Set Torus} (hA : MeasurableSet A) (hd : 0 < density A)
    (p : ℝ) {r : ℝ} (hr : 0 < r) (hr' : r < 2) :
    0 ≤ 1 - 2 * radial p A r + radial p A (2*r) := by
  have he : radial (p/2) A r = radial p A (2*r) := by
    apply tsum_congr
    intro n
    rw [radius_half]
    ring_nf
  let f := fun v => 1 - 2 * correlation p A v + correlation (p/2) A v
  have hc : Continuous f :=
    (continuous_const.sub (continuous_const.mul (correlation_continuous hA hd p))).add
      (correlation_continuous hA hd (p/2))
  have hl := ((ballWave_deriv 0 hr).sub ((correlation_ball_deriv hA hd p hr hr').const_mul 2)).add
    (correlation_ball_deriv hA hd (p/2) hr hr')
  have hf : (fun s => ∫ x in ball (0 : Space) s, f x) =
      fun s => ballWave 0 s - 2 * (∫ x in ball (0 : Space) s, correlation p A x) +
        ∫ x in ball (0 : Space) s, correlation (p/2) A x := by
    funext s
    have hi (q : ℝ) : IntegrableOn (correlation q A) (ball (0 : Space) s) :=
      ((correlation_continuous hA hd q).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Space) s)).mono_set ball_subset_closedBall
    have h1 : IntegrableOn (fun _ : Space => (1 : ℝ)) (ball (0 : Space) s) :=
      integrableOn_const measure_ball_lt_top.ne
    unfold f
    have hh : IntegrableOn (fun x => 1 - 2 * correlation p A x) (ball (0 : Space) s) :=
      h1.sub ((hi p).const_mul 2)
    rw [integral_add hh (hi (p/2)), integral_sub h1
      ((hi p).const_mul 2), integral_const_mul]
    simp [ballWave]
  have hn := ball_deriv_nonneg hc (line_pointwise hA hd p)
    (hl.congr_of_eventuallyEq (Eventually.of_forall (congrFun hf)))
  simp only [norm_zero, zero_mul, sinc_zero, mul_one] at hn
  rw [← he]
  apply nonneg_of_mul_nonneg_left _ (show 0 < 4 * π * r^2 by positivity)
  unfold radial
  linarith

end Track175
