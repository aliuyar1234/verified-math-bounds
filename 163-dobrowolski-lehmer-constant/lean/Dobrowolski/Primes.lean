import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Dobrowolski

open Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_sum vonMangoldt_nonneg)

def factorialWeight (n : ℕ) : ℤ :=
  (n : ℤ) - (n / 2 : ℕ) - (n / 3 : ℕ) - (n / 5 : ℕ) + (n / 30 : ℕ)

private theorem weight_period (n : ℕ) : factorialWeight (n+30) = factorialWeight n := by
  unfold factorialWeight
  omega

theorem factorialWeight_zero_or_one (n : ℕ) : factorialWeight n = 0 ∨ factorialWeight n = 1 := by
  have small : ∀ i : Fin 30, factorialWeight i = 0 ∨ factorialWeight i = 1 := by decide +kernel
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 30
    · exact small ⟨n,hn⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hn)
      rw [Nat.add_comm, weight_period]
      exact ih k (by omega)

private theorem weight_small {n : ℕ} (hn : 0 < n) (hu : n < 6) : factorialWeight n = 1 := by
  unfold factorialWeight
  omega

private noncomputable def divisorSum (N n : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 N, (↑(n / j) : ℝ) * vonMangoldt j

private theorem divisorSum_factorial (N n : ℕ) (hn : n ≤ N) :
    divisorSum N n = log (n.factorial : ℝ) := by
  induction n with
  | zero => simp [divisorSum]
  | succ n ih =>
    have hdiv : ((Ioc 0 N).filter (· ∣ n+1)) = (n+1).divisors := by
      ext k
      simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
      constructor
      · exact fun h => ⟨h.2, by omega⟩
      · rintro ⟨h,_⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), (Nat.le_of_dvd (by omega) h).trans hn⟩, h⟩
    have hstep : divisorSum N (n+1) = divisorSum N n +
        ∑ j ∈ Ioc 0 N, (if j ∣ n+1 then vonMangoldt j else 0) := by
      unfold divisorSum
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      by_cases hj : j ∣ n+1
      · simp [Nat.succ_div_of_dvd hj, hj, add_mul]
      · simp [Nat.succ_div_of_not_dvd hj, hj]
    rw [hstep, ← sum_filter, hdiv, vonMangoldt_sum, ih (by omega), Nat.factorial_succ,
      Nat.cast_mul, log_mul (by positivity) (by positivity), add_comm]

noncomputable def factorialCombination (n : ℕ) : ℝ :=
  log (n.factorial : ℝ) - log ((n/2).factorial : ℝ) - log ((n/3).factorial : ℝ) -
    log ((n/5).factorial : ℝ) + log ((n/30).factorial : ℝ)

theorem factorialCombination_weights (n : ℕ) :
    factorialCombination n = ∑ j ∈ Ioc 0 n, (factorialWeight (n/j) : ℝ) * vonMangoldt j := by
  unfold factorialCombination
  rw [← divisorSum_factorial n n le_rfl, ← divisorSum_factorial n (n/2) (Nat.div_le_self _ _),
    ← divisorSum_factorial n (n/3) (Nat.div_le_self _ _),
    ← divisorSum_factorial n (n/5) (Nat.div_le_self _ _),
    ← divisorSum_factorial n (n/30) (Nat.div_le_self _ _)]
  unfold divisorSum
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [factorialWeight, Int.cast_add, Int.cast_sub, Int.cast_natCast, Nat.div_div_eq_div_mul]
  simp only [Nat.mul_comm j]
  ring

theorem factorialCombination_sandwich (n : ℕ) :
    Chebyshev.psi n - Chebyshev.psi (n/6 : ℕ) ≤ factorialCombination n ∧
    factorialCombination n ≤ Chebyshev.psi n := by
  rw [factorialCombination_weights]
  simp only [Chebyshev.psi, Nat.floor_natCast]
  have hsub : Ioc 0 (n/6) ⊆ Ioc 0 n := Ioc_subset_Ioc_right (Nat.div_le_self _ _)
  have heq : ∑ j ∈ Ioc 0 n \ Ioc 0 (n/6), vonMangoldt j =
      (∑ j ∈ Ioc 0 n, vonMangoldt j) - ∑ j ∈ Ioc 0 (n/6), vonMangoldt j := by
    linarith only [sum_sdiff hsub (f := fun j => vonMangoldt j)]
  rw [← heq]
  constructor
  · calc _ = ∑ j ∈ Ioc 0 n \ Ioc 0 (n/6), (factorialWeight (n/j) : ℝ)*vonMangoldt j := by
               apply sum_congr rfl
               intro j hj
               obtain ⟨hj', hj''⟩ := mem_sdiff.mp hj
               obtain ⟨hj0,hjn⟩ := mem_Ioc.mp hj'
               have hl : n/6 < j := by by_contra! h; exact hj'' (mem_Ioc.mpr ⟨hj0,h⟩)
               have h1 : 0 < n/j := Nat.div_pos hjn hj0
               have h6 : n/j < 6 := (Nat.div_lt_iff_lt_mul hj0).mpr (by
                 have := (Nat.div_lt_iff_lt_mul (by decide : 0 < 6)).mp hl
                 simpa [Nat.mul_comm] using this)
               simp [weight_small h1 h6]
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun j _ _ => by
                    rcases factorialWeight_zero_or_one (n/j) with h | h <;> simp [h])
  · apply sum_le_sum
    intro j _
    rcases factorialWeight_zero_or_one (n/j) with h | h <;> simp [h]

end Dobrowolski
