import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

open Complex Set Metric Filter Topology

namespace Bloch

private noncomputable def halfPlaneMap (x : ℝ) (z : ℂ) : ℂ := x * ((1 + z) / (1 - z))

private theorem one_sub_ne {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 - z ≠ 0 := by
  intro h
  have := mem_ball_zero_iff.mp hz
  simp [← sub_eq_zero.mp h] at this

private theorem halfPlaneMap_re_pos {x : ℝ} (hx : 0 < x) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : 0 < (halfPlaneMap x z).re := by
  have hn := mem_ball_zero_iff.mp hz
  have den := Complex.normSq_pos.mpr (one_sub_ne hz)
  have hn₂ : Complex.normSq z < 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  simp only [halfPlaneMap, Complex.re_ofReal_mul, Complex.div_re, Complex.add_re,
    Complex.one_re, Complex.add_im, Complex.one_im, Complex.sub_re, Complex.sub_im,
    zero_add, zero_sub]
  apply mul_pos hx
  rw [← add_div]
  apply div_pos _ den
  rw [Complex.normSq_apply] at hn₂
  nlinarith

/-- Sharp Harnack inequality on the positive real ray of the right half-plane. -/
theorem harnack_ray {H : ℂ → ℂ}
    (hd : DifferentiableOn ℂ H {z | 0 < z.re})
    (hp : ∀ z : ℂ, 0 < z.re → 0 < (H z).re)
    {x t : ℝ} (hx : 0 < x) (hxt : x ≤ t) :
    (H t).re ≤ t / x * (H x).re := by
  let d := (t - x) / (t + x)
  have hden : 0 < t + x := by linarith
  have hd0 : 0 ≤ d := div_nonneg (sub_nonneg.mpr hxt) hden.le
  have hd1 : d < 1 := (div_lt_one₀ hden).mpr (by linarith)
  have hdn : ‖(d : ℂ)‖ = d := by simp [abs_of_nonneg hd0]
  have hdrel : d * (t + x) = t - x := div_mul_cancel₀ _ hden.ne'
  have hone : 0 < 1 - d := sub_pos.mpr hd1
  have hdt : halfPlaneMap x d = (t : ℂ) := by
    have hr : x * ((1 + d) / (1 - d)) = t := by
      rw [← mul_div_assoc, div_eq_iff hone.ne']
      linear_combination hdrel
    unfold halfPlaneMap
    exact_mod_cast hr
  let F (z : ℂ) := H x - H (halfPlaneMap x z)
  have f0 : F 0 = 0 := by simp [F, halfPlaneMap]
  have fd : DifferentiableOn ℂ F (ball 0 1) := by
    apply DifferentiableOn.const_sub
    apply hd.comp
    · intro z hz
      unfold halfPlaneMap
      fun_prop (disch := exact one_sub_ne hz)
    · exact fun _ hz => halfPlaneMap_re_pos hx hz
  have fm : MapsTo F (ball 0 1) {z | z.re ≤ (H x).re} := by
    intro z hz
    change (H x - H (halfPlaneMap x z)).re ≤ (H x).re
    rw [sub_re]
    linarith [hp _ (halfPlaneMap_re_pos hx hz)]
  have he := Complex.borelCaratheodory_zero (hp (x : ℂ) hx) fd fm zero_lt_one
    (mem_ball_zero_iff.mpr (hdn ▸ hd1)) f0
  change ‖H x - H (halfPlaneMap x d)‖ ≤ _ at he
  rw [hdt, hdn] at he
  have hr := Complex.re_le_norm (H t - H x)
  rw [norm_sub_rev, sub_re] at hr
  have iden : (H x).re + 2 * (H x).re * d / (1 - d) = t / x * (H x).re := by
    field_simp [hone.ne', hx.ne']
    linear_combination (H x).re * hdrel
  linarith

/-- Boundary version of Harnack for a differentiable real restriction at the origin. -/
theorem harnack_boundary {H : ℂ → ℂ} {a : ℝ}
    (hd : DifferentiableOn ℂ H {z | 0 < z.re})
    (hp : ∀ z : ℂ, 0 < z.re → 0 < (H z).re) (h0 : (H 0).re = 0)
    (hder : HasDerivAt (fun x : ℝ => (H x).re) a 0)
    {t : ℝ} (ht : 0 < t) : (H t).re ≤ t * a := by
  have hs : Tendsto (fun x : ℝ => (H x).re / x) (𝓝[>] 0) (𝓝 a) := by
    simpa [div_eq_inv_mul, h0, smul_eq_mul] using hder.tendsto_slope_zero_right
  apply ge_of_tendsto (hs.const_mul t)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with x hx hxt
  exact (harnack_ray hd hp hx (le_of_lt hxt)).trans_eq (by ring)

end Bloch
