import Dobrowolski.Spherical.Upstream.Transport

namespace Dobrowolski.Spherical

open SpherePacking Real Finset

/-- All harmonic layers up to L fit in the number of ambient monomials
of degree at most L. -/
theorem truncated_dimension {D : ℕ} (hD : 2 ≤ D) (L : ℕ) :
    truncatedHarmonicDimension D 0 L ≤ (D+L).choose L := by
  apply (truncatedHarmonicDimension_le_successor hD 0 L).trans
  cases L with
  | zero => simp
  | succ k =>
    rw [Gegenbauer.harmonicDimension_succ]
    have h₁ : D+1+k-1=D+k := by omega
    rw [h₁,show D+(k+1)=D+k+1 by omega,Nat.choose_succ_succ']
    have hh := Nat.choose_le_choose k (show D+1+k-2 ≤ D+k by omega)
    omega

/-- One term of the binomial expansion bounds the number of monomials.
The free integer v sets the slope of the entropy estimate. -/
theorem binomial_log_bound (D L v : ℕ) (hv : 0 < v) :
    log ((D+L).choose L:ℝ) ≤
      ((D:ℝ)+L)*log ((v:ℝ)+1) - D*log v := by
  have hc : 0 < (D+L).choose D := Nat.choose_pos (by omega)
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have h := Finset.single_le_sum (s := range (D+L+1))
    (f := fun i => (v:ℝ)^i * 1^(D+L-i) * ((D+L).choose i:ℝ))
    (fun i _ => by positivity) (show D ∈ range (D+L+1) by simp)
  rw [← add_pow] at h
  simp only [one_pow,mul_one] at h
  have hh := log_le_log (mul_pos (pow_pos hv' _) (by exact_mod_cast hc)) h
  rw [log_mul (pow_pos hv' _).ne' (by exact_mod_cast hc.ne'),log_pow,log_pow] at hh
  have he : (D+L).choose L = (D+L).choose D := by
    simpa only [Nat.add_sub_cancel_left] using Nat.choose_symm (show D ≤ D+L by omega)
  rw [he]
  push_cast at hh
  linarith only [hh]

/-- A positive gap from the top eigenvalue yields a cardinality
bound with an explicit finite-dimensional binomial factor. -/
theorem cardinal_spectral {D L : ℕ} (hD : 3 ≤ D) (hL : 0 < L)
    {s gap : ℝ} (hs : 0 ≤ s) (hsone : s < 1) (hg : 0 < gap)
    (heta : s+gap ≤ Jacobi.topEigenvalue D 0 L) (C : SphericalCode D s) :
    (C.points.card:ℝ) ≤ ((D+L).choose L:ℝ)/gap := by
  have hh := sphericalCode_bound_of_actual_harmonic_channels hD hL hsone.le (by linarith) C
  simp only [Gegenbauer.fibreDimension,Gegenbauer.harmonicDimension_zero,Nat.cast_one,div_one] at hh
  have hdim : (truncatedHarmonicDimension D 0 L:ℝ) ≤ (D+L).choose L :=
    by exact_mod_cast truncated_dimension (by omega : 2≤D) L
  have hgap : gap ≤ Jacobi.topEigenvalue D 0 L-s := by linarith
  have hquot : (1-s)/(Jacobi.topEigenvalue D 0 L-s) ≤ 1/gap :=
    div_le_div₀ (by norm_num) (by linarith) hg hgap
  calc _ ≤ _ := hh
       _ ≤ (1/gap)*((D+L).choose L:ℝ) := mul_le_mul hquot hdim (by positivity) (by positivity)
       _ = _ := by ring

end Dobrowolski.Spherical
