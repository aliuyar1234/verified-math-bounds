import Bloch.Coefficients

open Set Metric Complex
open scoped ComplexConjugate

namespace Bloch

/-- Upper triangular moment matrix, written explicitly in the original coefficients. -/
noncomputable def logRowEntry (g : ℂ → ℂ) (s : ℝ) (ξ : ℂ) (j k : ℕ) : ℂ :=
  if j = k then ((-Real.log (1-s^2) : ℝ) : ℂ)
  else if j < k then -(((s : ℂ)*ξ)^(k-j) * coefficient g (k-j)) else 0

/-- The weighted moment row in the coefficients of g. The finite support and
complex weights include all phase offsets and both taper degrees. -/
theorem explicit_logarithmic_row {g : ℂ → ℂ}
    (hd : DifferentiableOn ℂ g (ball 0 1)) (h0 : g 0 = 0)
    (hb : ∀ z ∈ ball (0 : ℂ) 1, (g z).re ≤ -Real.log (1-‖z‖^2))
    {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) {ξ : ℂ} (hξ : ‖ξ‖ = 1)
    (S : Finset ℕ) (w : ℕ → ℂ) :
    0 ≤ (∑ j ∈ S, ∑ k ∈ S, (w j * conj (w k)) * logRowEntry g s ξ j k).re := by
  let a := (s : ℂ)*ξ
  let q := ((-Real.log (1-s^2) : ℝ) : ℂ)
  have ha : ‖a‖ ≤ 1 := by simpa [a, hξ, abs_of_nonneg hs] using hs1.le
  have entry (j k : ℕ) : momentEntry (fun z => q - g (a*z)) j k = logRowEntry g s ξ j k := by
    rcases lt_trichotomy j k with h | rfl | h
    · have hpos : 0 < k-j := Nat.sub_pos_of_lt h
      simp only [momentEntry, logRowEntry, ite_eq_left h.le, ite_eq_right h.ne, ite_eq_left h]
      have e := coefficient_rescaled hd ha (k-j)
      unfold coefficient at *
      rw [iteratedDeriv_const_sub hpos, iteratedDeriv_neg, neg_div, e]
    · simp [momentEntry, logRowEntry, coefficient, h0, q]
    · simp [momentEntry, logRowEntry, h.not_ge, h.ne', h.not_gt]
  have H := logarithmic_moment_row hd hb hs hs1 hξ S w
  change 0 ≤ (∑ j ∈ S, ∑ k ∈ S, (w j * conj (w k)) * momentEntry (fun z => q-g (a*z)) j k).re at H
  simpa only [entry] using H

end Bloch
