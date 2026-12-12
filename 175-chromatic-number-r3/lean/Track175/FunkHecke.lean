module

public import Track175.Convolution

@[expose] public section

/-! Real Funk-Hecke formula for the probability sphere. -/
noncomputable section
namespace Track175.Rotation
open Legendre MeasureTheory Set Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000

theorem Span.above {f : ℝ → ℝ} {m n : ℕ} (hf : Span m f) (hm : m < n) :
    coeff f n = 0 := by
  induction hf with
  | leg k hk => rw [coeff_leg,ite_eq_right (by omega)]
  | @add a b ha hb h₁ h₂ =>
    have hi : Integrable (fun g => P (height g) n * a (height g)) law :=
      int_law (((continuous_P _).comp height_cont).mul ha.comp)
    have hj : Integrable (fun g => P (height g) n * b (height g)) law :=
      int_law (((continuous_P _).comp height_cont).mul hb.comp)
    simp only [coeff,mul_add,integral_add hi hj] at *
    rw [h₁,h₂,add_zero]
  | @scale c a ha ih =>
    rw [coeff] at ih
    simp only [coeff,mul_left_comm (P _ n) c,integral_const_mul,mul_left_comm _ c,ih,mul_zero]
  | @eqv a b _ he ih =>
    unfold coeff at *
    simp_rw [fun g => he _ (height_bound g)] at ih
    exact ih

theorem conv_height (f h : ℝ → ℝ) (g : Group3) :
    conv f h (height g) = corr f h axis (north g) :=
  conv_eq f h norm_axis (north_unit _)

theorem exchange (f h : ℝ → ℝ) {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    corr f h x y = corr h f x y := by
  rw [corr_comm]
  exact corr_congr _ _ (hy.trans hx.symm) (hx.trans hy.symm) (real_inner_comm _ _)

theorem conv_coeff {f : ℝ → ℝ} (hf : Continuous f) (m k : ℕ) :
    coeff (conv f (leg m)) k = (2*k+1:ℝ) *
      ∫ g, f (height g) * conv (leg k) (leg m) (height g) ∂law := by
  have hh : Continuous (Function.uncurry (fun u g =>
      P (height u) k * (f (height g) * leg m ⟪north u,north g⟫))) :=
    ((continuous_P k).comp (height_cont.comp continuous_fst)).mul
      ((hf.comp (height_cont.comp continuous_snd)).mul
        ((leg_cont m).comp ((north_cont.comp continuous_fst).inner
          (north_cont.comp continuous_snd))))
  rw [coeff]
  simp_rw [conv_height]
  change (2*k+1:ℝ) * (∫ u, P (height u) k *
    (∫ g, f (height g) * leg m ⟪north u,north g⟫ ∂law) ∂law) = _
  congr 1
  calc
    _ = ∫ g, ∫ u, P (height u) k * (f (height g) * leg m ⟪north u,north g⟫) ∂law ∂law := by
      rw [← swap_cont hh]
      simp_rw [integral_const_mul]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with g
      rw [corr,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with u
      rw [real_inner_comm (north u) (north g),mul_left_comm]
      rfl

theorem distinct {m n : ℕ} (h : m < n) {t : ℝ} (ht : |t| ≤ 1) :
    conv (leg n) (leg m) t = 0 := by
  rw [← (conv_span (leg_cont n) m).reproduce ht]
  apply Finset.sum_eq_zero
  intro k _
  have hz := (conv_span (leg_cont k) m).above h
  rw [coeff] at hz
  have hh := (mul_eq_zero.mp hz).resolve_left (by positivity)
  have hh' : (∫ g, leg n (height g) * conv (leg k) (leg m) (height g) ∂law) = 0 := hh
  rw [conv_coeff (leg_cont n) m k,hh',mul_zero,zero_mul]

theorem lower_zero {f : ℝ → ℝ} (hf : Continuous f) {m n : ℕ} (h : m < n) :
    coeff (conv f (leg n)) m = 0 := by
  rw [conv_coeff hf]
  have hz (g : Group3) : conv (leg m) (leg n) (height g) = 0 := by
    rw [conv_height,exchange _ _ norm_axis (north_unit _),← conv_height,distinct h (height_bound _)]
  simp only [hz,mul_zero,integral_zero]

theorem eigenspace {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    conv f (leg n) t = coeff (conv f (leg n)) n * P t n := by
  rw [← (conv_span hf n).reproduce ht, Finset.sum_range_succ]
  rw [Finset.sum_eq_zero (s := Finset.range n) (fun k hk =>
    by rw [lower_zero hf (Finset.mem_range.mp hk), zero_mul]),zero_add]

theorem funk_hecke {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) {x y : Space}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    corr f (leg n) x y =
      (∫ g, P (height g) n * f (height g) ∂law) * P ⟪x,y⟫ n := by
  have he : conv f (leg n) 1 = coeff (conv f (leg n)) n := by
    rw [eigenspace hf n (by norm_num : |(1:ℝ)| ≤ 1),endpoint (by norm_num),one_pow,mul_one]
  rw [← conv_eq _ _ hx hy,eigenspace hf n (unit_dot hx hy),← he]
  have ha := conv_eq f (leg n) norm_axis norm_axis
  rw [real_inner_self_eq_norm_sq,norm_axis,one_pow] at ha
  rw [ha,corr]
  simp only [leg,height,coord,north,mul_comm (f _)]

end Track175.Rotation
