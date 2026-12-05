import Bloch.Logarithm
import Bloch.HalfPlane

open Complex Set Metric

namespace Bloch

/-- The lower distortion density used throughout the radial integrals. -/
noncomputable def density (r : ℝ) : ℝ := Real.exp (-2 * r / (1-r)) / (1-r)^2

private theorem norm_one_add_sq (z : ℂ) : ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, zero_add]
  ring

/-- The Liu–Minda inequality on every ray, for the normalized Bloch class. -/
theorem liu_minda {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (ball 0 1)) (h0 : deriv f 0 = 1)
    (hn : ∀ z ∈ ball (0 : ℂ) 1, deriv f z ≠ 0)
    (hb : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ 1)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    density r ≤ ‖deriv f (ξ * (r : ℂ))‖ := by
  obtain ⟨g, gd, g0, ge, gb⟩ := exists_normalized_log hd h0 hn hb
  by_cases hr0 : r = 0
  · simp [hr0, density, h0]
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  let A (z : ℂ) := 1 + z
  let Z (z : ℂ) := ξ * z / A z
  let H (z : ℂ) := 2 * Complex.log (A z) - g (Z z)
  have Apos {z : ℂ} (hz : 0 ≤ z.re) : 0 < (A z).re := by simp [A]; linarith
  have Ane {z : ℂ} (hz : 0 ≤ z.re) : A z ≠ 0 := by
    intro he
    simpa [he] using Apos hz
  have Zmem {z : ℂ} (hz : 0 ≤ z.re) : Z z ∈ ball (0 : ℂ) 1 := by
    simp only [Z]
    rw [mem_ball_zero_iff, norm_div, norm_mul, hξ, one_mul, div_lt_one₀ (norm_pos_iff.mpr (Ane hz))]
    have h := norm_one_add_sq z
    change ‖z‖ < ‖1 + z‖
    nlinarith [norm_nonneg z, norm_nonneg (1 + z)]
  have Ad (z : ℂ) : HasDerivAt A 1 z := by simpa [A] using (hasDerivAt_id z).const_add (1 : ℂ)
  have Zd {z : ℂ} (hz : 0 ≤ z.re) :
      HasDerivAt Z ((ξ * A z - ξ * z * 1) / (A z)^2) z := by
    simpa [Z, Pi.div_def] using! (((hasDerivAt_id z).const_mul ξ).div (Ad z) (Ane hz))
  have Hd (z : ℂ) (hz : 0 ≤ z.re) :=
    (((Complex.hasDerivAt_log (Or.inl (Apos hz))).comp z (Ad z)).const_mul 2).sub
      (((gd.differentiableAt (isOpen_ball.mem_nhds (Zmem hz))).hasDerivAt).comp z (Zd hz))
  have hp (z : ℂ) (hz : 0 < z.re) : 0 < (H z).re := by
    have hg := gb _ (Zmem hz.le)
    have hNorm := norm_one_add_sq z
    have ha : 0 < ‖A z‖ := norm_pos_iff.mpr (Ane hz.le)
    have hz' := mem_ball_zero_iff.mp (Zmem hz.le)
    have hpos : 0 < 1 - ‖Z z‖^2 := by nlinarith [norm_nonneg (Z z)]
    have hi : ‖A z‖^2 * (1 - ‖Z z‖^2) = 1 + 2 * z.re := by
      simp only [Z, norm_div, norm_mul, hξ, one_mul, div_pow]
      field_simp
      dsimp [A] at *
      nlinarith
    have hh : 0 < 2 * Real.log ‖A z‖ + Real.log (1 - ‖Z z‖^2) := by
      rw [show 2 * Real.log ‖A z‖ = Real.log (‖A z‖ ^ 2) by rw [Real.log_pow]; norm_num, ← Real.log_mul (by positivity) hpos.ne', hi]
      exact Real.log_pos (by linarith)
    simp only [H, sub_re, Complex.mul_re, show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num, zero_mul,
      sub_zero, Complex.log_re]
    linarith
  have hHd0 : HasDerivAt H 2 (0 : ℂ) := by
    simpa [H, Z, A, Pi.sub_def, Function.comp_def, log_deriv_zero gd g0 gb] using! Hd 0 (by simp)
  let t := r / (1 - r)
  have ht : 0 < t := div_pos hrp (by linarith)
  have hbound := harnack_boundary (H := H) (fun z hz => (Hd z hz.le).differentiableAt.differentiableWithinAt)
    hp (by simp [H, A, Z, g0]) (by simpa using hHd0.real_of_complex) ht
  have hn1 : 0 < 1-r := by linarith
  have ht1 : 1 + t = (1-r)⁻¹ := by dsimp [t]; field_simp; ring
  have hquot : t / (1+t) = r := by rw [ht1]; simp [t, hn1.ne']
  have Zt : Z (t : ℂ) = ξ * (r : ℂ) := by
    simp only [Z]
    rw [mul_div_assoc]
    congr 1
    dsimp [A]
    exact_mod_cast hquot
  have At : ‖A (t : ℂ)‖ = (1-r)⁻¹ := by
    rw [← ht1]
    change ‖1 + (t : ℂ)‖ = _
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  change (2 * Complex.log (A (t : ℂ)) - g (Z (t : ℂ))).re ≤ t * 2 at hbound
  simp only [sub_re, Complex.mul_re, show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num, zero_mul, sub_zero,
    Complex.log_re, At, Real.log_inv, Zt] at hbound
  have hB : -2 * r / (1-r) - 2 * Real.log (1-r) ≤ (g (ξ * (r : ℂ))).re := by
    dsimp [t] at hbound
    rw [show -2 * r / (1-r) = -(r / (1-r) * 2) by ring]
    linarith
  have hex := Real.exp_le_exp.mpr hB
  rw [Real.exp_sub, two_mul, Real.exp_add, Real.exp_log hn1, ← Complex.norm_exp,
    ge _ (Zt ▸ Zmem (show 0 ≤ (t : ℂ).re from ht.le))] at hex
  simpa only [density, sq] using hex

end Bloch
