import SpencerDiscrepancy.FiniteSigns

/-! A direct signing bound for dimensions at most 23. -/

open scoped BigOperators

namespace SpencerDiscrepancy

theorem exists_le_weighted_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    (p F : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    ∃ i, F i ≤ ∑ j, p j * F j := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ F Finset.univ_nonempty
  refine ⟨i, ?_⟩
  calc F i = ∑ j, p j * F i := by rw [← Finset.sum_mul, hs, one_mul]
       _ ≤ _ := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hi j (by simp)) (hp j)

/-- A finite exponential-moment proof covering the small dimensions of the two branches. -/
theorem small_dimensions (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 23) (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) :
    ∃ e : Fin n → ℝ, (∀ j, e j = 1 ∨ e j = -1) ∧
      ∀ i, |∑ j, A i j * e j| ≤ (14 / 5 : ℝ) * Real.sqrt n := by
  classical
  let t : ℝ := (14 / 5) / Real.sqrt n
  let y (e : Fin n → Bool) (i : Fin n) : ℝ := ∑ j, A i j * sign (e j)
  let C (e : Fin n → Bool) (i : Fin n) : ℝ := Real.exp (t * y e i) + Real.exp (-(t * y e i))
  let p : (Fin n → Bool) → ℝ := prob (fun _ ↦ 0)
  have hp (e) : 0 ≤ p e := prob_nonneg (by simp) e
  have hrow (i) : ∑ e, p e * C e i ≤ 2 * Real.exp (n * t ^ 2 / 2) := by
    simp only [C, mul_add, Finset.sum_add_distrib]
    have h₁ := uniform_mgf (A i) (hA i) t
    have h₂ := uniform_mgf (A i) (hA i) (-t)
    change (∑ e, p e * Real.exp (t * y e i)) +
      (∑ e, p e * Real.exp (-(t * y e i))) ≤ _
    simpa only [neg_mul, neg_sq, two_mul] using add_le_add h₁ h₂
  obtain ⟨e, he⟩ := exists_le_weighted_sum p (fun e ↦ ∑ i, C e i) hp (sum_prob _)
  have hbudget : ∑ i, C e i ≤ n * (2 * Real.exp (n * t ^ 2 / 2)) := by
    apply he.trans
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hrow i)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hroot := Real.sqrt_pos.mpr hnR
  have hroot2 := Real.sq_sqrt hnR.le
  have ht : 0 < t := by dsimp [t]; positivity
  have htemp : (n : ℝ) * t ^ 2 / 2 = 98 / 25 := by
    dsimp [t]
    field_simp
    nlinarith
  have htarget : t * ((14 / 5 : ℝ) * Real.sqrt n) = 98 / 25 + 98 / 25 := by
    dsimp [t]
    field_simp
    ring
  have hnum : (46 : ℝ) ≤ Real.exp (98 / 25) := by
    have H := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 98 / 25 by norm_num) 8
    apply le_trans _ H
    norm_num [Finset.sum_range_succ, Nat.factorial]
  refine ⟨fun j ↦ sign (e j), fun j ↦ by cases h : e j <;> simp [sign, h], fun i ↦ ?_⟩
  change |y e i| ≤ _
  apply le_of_mul_le_mul_left (a := t) _ ht
  apply Real.exp_le_exp.mp
  calc Real.exp (t * |y e i|) ≤ C e i := by
         rcases le_total 0 (y e i) with h | h
         · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
         · rw [abs_of_nonpos h, mul_neg]; exact le_add_of_nonneg_left (Real.exp_pos _).le
       _ ≤ ∑ j, C e j := Finset.single_le_sum (f := C e)
         (fun j _ ↦ add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Finset.mem_univ _)
       _ ≤ _ := hbudget
       _ ≤ Real.exp (t * ((14 / 5 : ℝ) * Real.sqrt n)) := by
         rw [htemp, htarget, Real.exp_add]
         have hn'R : (n : ℝ) ≤ 23 := by exact_mod_cast hn'
         rw [← mul_assoc]
         exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

end SpencerDiscrepancy
