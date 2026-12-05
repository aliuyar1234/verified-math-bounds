import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

open Filter

namespace Grothendieck

/-- A weighted square-sum bound on the Taylor coefficients pays the infinite absolute tail. -/
theorem hardy_tail {c : ℕ → ℂ} {R H : ℝ} (hR : 1 < R) (N : ℕ)
    (hH : ∀ s : Finset ℕ, ∑ j ∈ s, (‖c j‖*R^j)^2 ≤ H) :
    Summable (fun k : ℕ => ‖c (k+N)‖) ∧
    ∑' k : ℕ, ‖c (k+N)‖ ≤ Real.sqrt (H * ((R⁻¹^N)^2/(1-(R⁻¹)^2))) := by
  have hpos : 0 < R := by linarith
  have hinv : R⁻¹ < 1 := (inv_lt_one₀ hpos).mpr hR
  have hq : (R⁻¹)^2 < 1 := by nlinarith [inv_pos.mpr hpos]
  have hH0 : 0 ≤ H := by simpa using hH ∅
  let G := (R⁻¹^N)^2 / (1-(R⁻¹)^2)
  have hg : HasSum (fun k : ℕ => (R⁻¹^(k+N))^2) G := by
    convert! (hasSum_geometric_of_lt_one (sq_nonneg R⁻¹) hq).mul_right ((R⁻¹^N)^2) using 1
    · funext k
      simp only [pow_add, mul_pow, ← pow_mul, Nat.mul_comm k 2]
    · dsimp [G]; ring
  have bound (s : Finset ℕ) : ∑ k ∈ s, ‖c (k+N)‖ ≤ Real.sqrt (H*G) := by
    let shift : ℕ ↪ ℕ := ⟨fun k => k+N, fun _ _ => Nat.add_right_cancel⟩
    have h1 : ∑ k ∈ s, (‖c (k+N)‖*R^(k+N))^2 ≤ H := by
      have hs (k : ℕ) : shift k = k+N := rfl
      simpa only [Finset.sum_map, hs] using hH (s.map shift)
    have h2 : ∑ k ∈ s, (R⁻¹^(k+N))^2 ≤ G := by
      rw [← hg.tsum_eq]
      exact hg.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)
    have hCS := Real.sum_mul_le_sqrt_mul_sqrt s (fun k => ‖c (k+N)‖*R^(k+N))
      (fun k => R⁻¹^(k+N))
    simp only [mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hpos.ne'), mul_one] at hCS
    rw [Real.sqrt_mul hH0]
    exact hCS.trans (mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt (by simpa only [inv_pow] using h2))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hs := summable_of_sum_le (fun k => norm_nonneg (c (k+N))) bound
  exact ⟨hs, le_of_tendsto hs.hasSum (Eventually.of_forall bound)⟩

/-- Parseval supplies the coefficient energy from the mean squared boundary value. -/
theorem hardy_tail_of_fourier {T : ℝ} [Fact (0 < T)]
    (f : MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := T)))
    {c : ℕ → ℂ} {R H : ℝ} (hR : 1 < R) (N : ℕ)
    (hc : ∀ j : ℕ, fourierCoeff f (j : ℤ) = c j * (R : ℂ)^j)
    (hH : (∫ t, ‖f t‖^2 ∂AddCircle.haarAddCircle) ≤ H) :
    Summable (fun k : ℕ => ‖c (k+N)‖) ∧
    ∑' k : ℕ, ‖c (k+N)‖ ≤ Real.sqrt (H * ((R⁻¹^N)^2/(1-(R⁻¹)^2))) := by
  apply hardy_tail hR N
  intro s
  let e : ℕ ↪ ℤ := ⟨Int.ofNat, Int.ofNat_injective⟩
  have he (k : ℕ) : e k = (k : ℤ) := rfl
  have hp := hasSum_sq_fourierCoeff f
  have h := hp.summable.sum_le_tsum (s.map e) (fun _ _ => sq_nonneg _)
  rw [hp.tsum_eq] at h
  have h0 : 0 ≤ R := by linarith
  simpa only [Finset.sum_map, he, hc, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg h0] using h.trans hH

end Grothendieck
