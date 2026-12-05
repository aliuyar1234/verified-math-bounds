import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import DiffBases.Coverage
import DiffBases.TrialFrequency
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace DiffBases
open Real Finset

private theorem pair_cos_nonneg (A : Finset ℤ) (t : ℝ) :
    0 ≤ ∑ p ∈ A ×ˢ A, cos (t * ((p.1 - p.2 : ℤ) : ℝ)) := by
  rw [Finset.sum_product]
  simp only [Int.cast_sub, mul_sub, cos_sub, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  nlinarith [sq_nonneg (∑ a ∈ A, cos (t*a)), sq_nonneg (∑ a ∈ A, sin (t*a))]

theorem finite_fourier_bound {n : ℕ} {A : Finset ℤ} (hn : 1 ≤ n) (hc : Covers n A)
    (t : ℝ) :
    (2 * n + 1 : ℝ) - ∑ i ∈ range (2*n+1), cos (t * (i : ℝ) - t * n)
      ≤ (A.card : ℝ)^2 := by
  let key (i : ℕ) : ℤ := i - n
  let w (k : ℤ) := 1 - cos (t * (k : ℝ))
  have h := sum_over_represented (range (2*n+1)) A key
    (by intro i _ j _ hij; dsimp [key] at hij; omega)
    (fun i hi ↦ hc.signed hn _ (by dsimp [key]; omega)
      (by have := Finset.mem_range.mp hi; dsimp [key]; omega))
    w (fun k ↦ sub_nonneg.mpr (cos_le_one _))
  simp only [w, key, Int.cast_sub, Int.cast_natCast, mul_sub, sum_sub_distrib,
    sum_const, card_range, card_product, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_mul, Nat.cast_ofNat, mul_one] at h
  have hp := pair_cos_nonneg A t
  simp only [Int.cast_sub, mul_sub] at hp
  nlinarith

theorem finite_leech_sine {n : ℕ} {A : Finset ℤ} (hn : 1 ≤ n) (hc : Covers n A)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < (2*n+1 : ℝ) * π) (hs : sin θ ≤ 0) :
    (2 * n + 1 : ℝ) * (1 - sin θ / θ) ≤ (A.card : ℝ)^2 := by
  let N := (2*n+1 : ℝ)
  let u := θ / N
  have hN : 0 < N := by dsimp [N]; positivity
  have hu : 0 < u := div_pos hθ hN
  have huπ : u < π := (div_lt_iff₀ hN).mpr (by simpa [N, mul_comm] using hθ')
  have hp := sin_pos_of_pos_of_lt_pi hu huπ
  have hNu : N * u = θ := by dsimp [u]; field_simp
  have h := Real.sin_mul_sum_cos (2*n+1) (2*u) (-(2*u*n))
  have hsum : sin u * ∑ i ∈ range (2*n+1), cos (2*u*(i : ℝ) - 2*u*n) = sin θ := by
    convert h using 1
    · simp [sub_eq_add_neg]
    · push_cast
      rw [show (2 * (n : ℝ) + 1) * (2*u) / 2 = θ by dsimp [N] at hNu; linarith,
        show ((2 * (n : ℝ) + 1) - 1) * (2*u) / 2 + -(2*u*n) = 0 by ring,
        cos_zero, mul_one]
  have hsumle : ∑ i ∈ range (2*n+1), cos (2*u*(i : ℝ) - 2*u*n) ≤ sin θ / u := by
    apply (le_div_iff₀ hu).mpr
    have hneg : ∑ i ∈ range (2*n+1), cos (2*u*(i : ℝ) - 2*u*n) ≤ 0 :=
      nonpos_of_mul_nonpos_right (hsum.trans_le hs) hp
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg (sub_nonneg.mpr (sin_lt hu).le)]
  have hbound := finite_fourier_bound hn hc (2*u)
  change N - _ ≤ _ at hbound
  calc N * (1 - sin θ / θ) = N - sin θ / u := by dsimp [u]; field_simp
       _ ≤ _ := by linarith


theorem leech_trial_angle :
    ∃ θ : ℝ, 0 < θ ∧ θ < 3*π ∧ sin θ < 0 ∧
        (2434467256421/1000000000000 : ℝ) < 2*(1-sin θ / θ) := by
  refine ⟨trialFrequency,trialFrequency_pos,?_,?_,?_⟩
  · unfold trialFrequency; linarith [pi_gt_d2]
  · have h := (div_le_iff₀ trialFrequency_pos).mp trial_sinc_upper
    unfold trialFrequency at h ⊢; linarith
  · linarith [trial_sinc_upper]

theorem finite_leech_lower_bound {n : ℕ} {A : Finset ℤ} (hn : 1 ≤ n) (hc : Covers n A) :
    (2434467256421 : ℝ) * ((n : ℝ) + 1/2) < 1000000000000 * (A.card : ℝ)^2 := by
  obtain ⟨θ, h0, hπ, hs, hval⟩ := leech_trial_angle
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have haux := mul_nonneg (sub_nonneg.mpr hn') Real.pi_pos.le
  have h := finite_leech_sine hn hc h0 (hπ.trans_le (by nlinarith)) hs.le
  nlinarith [mul_pos (show 0 < (n : ℝ)+1/2 by positivity) (sub_pos.mpr hval)]

theorem difference_basis_lower_bound_upto {n : ℕ} {A : Finset ℤ}
    (hn : 1 ≤ n) (hu : n ≤ 78563) (hc : Covers n A) :
    (9737931 : ℝ)*n < 4000000*(A.card : ℝ)^2 := by
  have h := finite_leech_lower_bound hn hc
  have hu' : (n : ℝ) ≤ 78563 := by exact_mod_cast hu
  linarith

theorem restricted_ruler_lower_bound_upto {n : ℕ} {A : Finset ℤ}
    (hn : 1 ≤ n) (hu : n ≤ 5229) (hc : Covers n A) :
    (24347 : ℝ)*n < 10000*(A.card : ℝ)^2 := by
  have h := finite_leech_lower_bound hn hc
  have hu' : (n : ℝ) ≤ 5229 := by exact_mod_cast hu
  linarith

end DiffBases
