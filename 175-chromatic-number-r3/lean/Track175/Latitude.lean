module

public import Track175.RotationMean
public import Track175.Projection
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

@[expose] public section

/-! A coordinate of a uniformly rotated unit vector is uniform on [-1,1].
The cosine transform was obtained from ball slices. Reflection gives the
sine transform, so uniqueness applies to the actual Haar law. -/
noncomputable section
namespace Track175.Rotation
open MeasureTheory Set Real
open scoped RealInnerProductSpace ENNReal
set_option maxHeartbeats 1500000

def coord (x y : Space) (g : Group3) := ⟪x,action g y⟫

theorem coord_cont (x y : Space) : Continuous (coord x y) :=
  continuous_const.inner (orbit y)

theorem sin_zero (x y : Space) (t : ℝ) :
    (∫ g, sin (t * coord x y g) ∂law) = 0 := by
  have he := radial_mean (fun z => sin (t * ⟪x,z⟫)) (norm_neg y)
  simp only [mean,map_neg,inner_neg_right,mul_neg,sin_neg,integral_neg] at he
  unfold coord
  linarith

theorem cos_coord {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (t : ℝ) :
    (∫ g, cos (t * coord x y g) ∂law) = sinc t := by
  have he := wave_average (t • x) y
  rw [norm_smul,hx,hy,Real.norm_eq_abs,mul_one,mul_one] at he
  have hh : sinc |t| = sinc t := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,sinc_neg]
  simp only [real_inner_smul_left,hh] at he
  exact he

theorem sin_interval (t : ℝ) : (∫ x in (-1:ℝ)..1, sin (t*x)) = 0 := by
  have he := intervalIntegral.integral_comp_neg (fun x => sin (t*x)) (a := -1) (b := 1)
  simp only [neg_neg,mul_neg,sin_neg,intervalIntegral.integral_neg] at he
  linarith

theorem exp_int (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (↑(t*x) * Complex.I)) μ := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards with x
  exact (Complex.norm_exp_ofReal_mul_I _).le

theorem transform (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    (charFun μ t).re = ∫ x, cos (t*x) ∂μ ∧
    (charFun μ t).im = ∫ x, sin (t*x) ∂μ := by
  rw [charFun_apply_real]
  simp only [← Complex.ofReal_mul]
  constructor
  · have hh := integral_re (exp_int μ t)
    simpa only [show (@RCLike.re ℂ _) = Complex.re from rfl, Complex.exp_ofReal_mul_I_re] using hh.symm
  · have hh := integral_im (exp_int μ t)
    simpa only [show (@RCLike.im ℂ _) = Complex.im from rfl, Complex.exp_ofReal_mul_I_im] using hh.symm

def uniform : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • volume.restrict (Ioc (-1 : ℝ) 1)

instance : IsFiniteMeasure uniform := by
  constructor
  rw [uniform, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, Real.volume_Ioc]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by norm_num)) ENNReal.ofReal_lt_top

theorem uniform_int (f : ℝ → ℝ) :
    (∫ x, f x ∂uniform) = (∫ x in (-1:ℝ)..1, f x)/2 := by
  rw [uniform,integral_smul_measure,intervalIntegral.integral_of_le (by norm_num)]
  simp [smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem coord_law {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    law.map (coord x y) = uniform := by
  apply Measure.ext_of_charFun
  funext t
  apply Complex.ext
  · rw [(transform _ _).1,(transform _ _).1,
      integral_map (coord_cont x y).aemeasurable (by fun_prop),cos_coord hx hy,
      uniform_int,cos_average _ zero_lt_one]
    ring_nf
  · rw [(transform _ _).2,(transform _ _).2,
      integral_map (coord_cont x y).aemeasurable (by fun_prop),sin_zero,uniform_int,sin_interval,
      zero_div]

theorem latitude {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ g, f (coord x y g) ∂law) = (∫ u in (-1 : ℝ)..1, f u)/2 := by
  rw [← integral_map (coord_cont x y).aemeasurable hf.aestronglyMeasurable,
    coord_law hx hy,uniform_int]

theorem bessel_average {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (t : ℝ) (l : ℕ) :
    (∫ g, Bessel.integrand t l (coord x y g) ∂law) = Bessel.j l t := by
  rw [latitude hx hy (Bessel.integrand_cont t l),← Bessel.moment,Bessel.projection]
  ring

end Track175.Rotation
