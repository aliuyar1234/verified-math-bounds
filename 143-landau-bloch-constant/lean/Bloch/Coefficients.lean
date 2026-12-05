import Bloch.Moments
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Set Metric Complex
open scoped ComplexConjugate

namespace Bloch

/-- Carathéodory's sharp coefficient inequality from the two-frequency
principal minor of the same matrix that supplies the higher-order moment rows. -/
theorem coefficient_bound {g : ℂ → ℂ}
    (hd : DifferentiableOn ℂ g (closedBall 0 1))
    (hpos : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ (g z).re) {n : ℕ} (hn : 0 < n) :
    ‖coefficient g n‖ ≤ 2 * (g 0).re := by
  let c := coefficient g n
  have two_modes (v : ℂ) : 0 ≤ ((v * conj v) * g 0 + v * c + g 0).re := by
    let w (i : ℕ) : ℂ := if i=0 then v else 1
    have H := moment_positive hd hpos ({0,n} : Finset ℕ) w
    have hc0 : coefficient g 0 = g 0 := by simp [coefficient]
    simpa [w, c, Finset.sum_insert, hn.ne', hn.ne, momentEntry, Nat.not_le.mpr hn, hc0,
      add_assoc] using H
  have hg0 : 0 ≤ (g 0).re := by simpa using two_modes 0
  have hh : 0 ≤ 2 * (g 0).re := by linarith
  by_cases hc : c = 0
  · simpa only [← show c = coefficient g n from rfl, hc, norm_zero] using hh
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let v : ℂ := -conj c / (‖c‖ : ℝ)
  have hv : ‖v‖ = 1 := by simp [v, hcpos.ne']
  have hvv : v * conj v = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]; norm_num
  have hvC : v*c = -((‖c‖ : ℝ) : ℂ) := by
    dsimp [v]
    rw [div_mul_eq_mul_div, neg_mul, mul_comm (conj c) c, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    field_simp
  have H := two_modes v
  rw [hvv, one_mul, hvC] at H
  simp only [add_re, neg_re, ofReal_re] at H
  change ‖c‖ ≤ _
  linarith

/-- Scaling and rotating the disk multiplies its degree-n coefficient by aⁿ. -/
theorem coefficient_rescaled {g : ℂ → ℂ}
    (hd : DifferentiableOn ℂ g (ball 0 1)) {a : ℂ} (ha : ‖a‖ ≤ 1) (n : ℕ) :
    coefficient (fun z => g (a*z)) n = a^n * coefficient g n := by
  let D := ball (0 : ℂ) 1
  have sm : MapsTo (fun z : ℂ => a*z) D D := by
    intro z hz
    rw [mem_ball_zero_iff, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt (mem_ball_zero_iff.mp hz)
  have hz0 : (0 : ℂ) ∈ D := mem_ball_self zero_lt_one
  have eu : UniqueDiffOn ℂ D := isOpen_ball.uniqueDiffOn
  have gda := (hd.comp (by fun_prop) sm).analyticAt (isOpen_ball.mem_nhds hz0)
  have ga := hd.analyticAt (isOpen_ball.mem_nhds hz0)
  change AnalyticAt ℂ (fun z => g (a*z)) 0 at gda
  have e := iteratedDerivWithin_comp_const_smul (n := n) hz0 eu
    ((hd.analyticOnNhd isOpen_ball).contDiffOn eu) a sm
  simp only [mul_zero, iteratedDerivWithin_eq_iteratedDeriv eu ga.contDiffAt hz0,
    iteratedDerivWithin_eq_iteratedDeriv eu gda.contDiffAt hz0, smul_eq_mul] at e
  unfold coefficient
  rw [e]
  ring

/-- Radius-dependent Fourier coefficient estimate for the actual Taylor
series of the normalized logarithm. -/
theorem logarithmic_coefficient_bound {g : ℂ → ℂ}
    (hd : DifferentiableOn ℂ g (ball 0 1)) (h0 : g 0 = 0)
    (hb : ∀ z ∈ ball (0 : ℂ) 1, (g z).re ≤ -Real.log (1-‖z‖^2))
    {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) {n : ℕ} (hn : 0 < n) :
    ‖coefficient g n‖ * s^n ≤ 2 * (-Real.log (1-s^2)) := by
  let D := ball (0 : ℂ) 1
  let q := -Real.log (1-s^2)
  let G (z : ℂ) := g (s*z)
  let F (z : ℂ) := (q : ℂ) - G z
  have sm : MapsTo (fun z : ℂ => (s : ℂ) * z) (closedBall 0 1) D := by
    intro z hz
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
    exact (mul_le_of_le_one_right hs (mem_closedBall_zero_iff.mp hz)).trans_lt hs1
  have Gd : DifferentiableOn ℂ G (closedBall 0 1) := hd.comp (by fun_prop) sm
  have H := coefficient_bound (n := n) (Gd.const_sub (q : ℂ)) (fun z hz => by
    have e : ‖z‖ = 1 := by simpa [mem_sphere, dist_eq_norm] using hz
    have h := hb _ (sm (sphere_subset_closedBall hz))
    simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hs, e, mul_one] at h
    exact sub_nonneg.mpr h) hn
  have equ := coefficient_rescaled hd (a := (s : ℂ)) (by simpa [abs_of_nonneg hs] using hs1.le) n
  unfold coefficient at equ
  change ‖coefficient F n‖ ≤ 2*(F 0).re at H
  simp only [coefficient, F, iteratedDeriv_const_sub hn, iteratedDeriv_neg, G, mul_zero,
    h0, sub_zero, ofReal_re, neg_div, norm_neg, equ, norm_mul, norm_pow, norm_real,
    Real.norm_eq_abs, abs_of_nonneg hs] at H
  simpa only [coefficient, mul_comm, q] using H

/-- Uniform cap used by every R2 degree-80 and degree-100 row. -/
theorem coefficient_cap_100 {g : ℂ → ℂ}
    (hd : DifferentiableOn ℂ g (ball 0 1)) (h0 : g 0 = 0)
    (hb : ∀ z ∈ ball (0 : ℂ) 1, (g z).re ≤ -Real.log (1-‖z‖^2))
    {n : ℕ} (hn : 0 < n) (hn100 : n ≤ 100) : ‖coefficient g n‖ < 16 := by
  let s : ℝ := 199/200
  have hs : 0 < s := by norm_num [s]
  have hs1 : s < 1 := by norm_num [s]
  have H := logarithmic_coefficient_bound hd h0 hb hs.le hs1 hn
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 47/10) 10
  have hq : -Real.log (1-s^2) < 47/10 := by
    rw [← Real.exp_lt_exp, Real.exp_neg, Real.exp_log (by norm_num [s])]
    apply lt_of_lt_of_le _ he
    norm_num [s, Finset.sum_range_succ, Nat.factorial]
  have hpow : s^100 ≤ s^n := pow_le_pow_of_le_one hs.le hs1.le hn100
  have hnum : 47/5 < 16 * s^100 := by norm_num [s]
  by_contra! h
  have lower : 16 * s^100 ≤ 2 * (-Real.log (1-s^2)) :=
    (mul_le_mul h hpow (pow_nonneg hs.le _) (norm_nonneg _)).trans H
  exact (not_lt_of_ge lower) ((show 2 * (-Real.log (1-s^2)) < 47/5 by linarith only [hq]).trans hnum)

end Bloch
