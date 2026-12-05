import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

open MeasureTheory Set
namespace MinimumOverlap
noncomputable section

/-- Each label occupies one cell of width one divided by the partition size. -/
def cell (n : ℕ) (a : ℤ) : Set ℝ := Ioc (((a : ℝ) - 1) / n) (a / n)

/-- Give the cells labelled by the finite set value one and all other points zero. -/
def step (n : ℕ) (A : Finset ℤ) (x : ℝ) : ℝ := if ⌈(n : ℝ) * x⌉ ∈ A then 1 else 0

theorem mem_cell {n : ℕ} (hn : 0 < n) (a : ℤ) (x : ℝ) :
    x ∈ cell n a ↔ ⌈(n : ℝ) * x⌉ = a := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [Int.ceil_eq_iff]
  change (_ / _ < _ ∧ _ ≤ _ / _) ↔ _
  rw [div_lt_iff₀ hn', le_div_iff₀ hn', mul_comm x]

theorem step_sum {n : ℕ} (hn : 0 < n) (A : Finset ℤ) (x : ℝ) :
    step n A x = ∑ a ∈ A, (cell n a).indicator (1 : ℝ → ℝ) x := by
  classical
  simpa only [step, Set.indicator, mem_cell hn, Pi.one_apply] using
    (Finset.sum_ite_eq A ⌈(n : ℝ) * x⌉ (fun _ => (1 : ℝ))).symm

theorem step_measurable (n : ℕ) (A : Finset ℤ) : Measurable (step n A) := by
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (Int.measurable_ceil.comp (measurable_const.mul measurable_id)) A.measurableSet

theorem step_bounds (n : ℕ) (A : Finset ℤ) (x : ℝ) : 0 ≤ step n A x ∧ step n A x ≤ 1 := by
  unfold step
  split <;> norm_num

theorem cell_integrable (n : ℕ) (a : ℤ) :
    Integrable ((cell n a).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const (by simp [cell])).integrable_indicator measurableSet_Ioc

theorem integral_step {n : ℕ} (hn : 0 < n) (A : Finset ℤ) :
    (∫ x, step n A x) = (A.card : ℝ) / n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  simp_rw [step_sum hn]
  rw [integral_finsetSum _ (fun i _ => cell_integrable n i)]
  have len (i : ℤ) : (∫ x, (cell n i).indicator (1 : ℝ → ℝ) x) = 1 / n := by
    rw [cell, integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc_of_le]
    · ring
    · exact div_le_div_of_nonneg_right (by linarith) hn'.le
  simp_rw [len]
  simp [div_eq_mul_inv]

theorem index_mem {n : ℕ} (hn : 0 < n) (x : ℝ) :
    ⌈(n : ℝ) * x⌉ ∈ Finset.Icc 1 (2 * (n : ℤ)) ↔ x ∈ Ioc 0 2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [Finset.mem_Icc, Int.one_le_ceil_iff, Int.ceil_le]
  push_cast
  change _ ↔ 0 < x ∧ x ≤ 2
  rw [mul_pos_iff_of_pos_left hn', mul_comm (2 : ℝ), mul_le_mul_iff_right₀ hn']

theorem support_step {n : ℕ} (hn : 0 < n) {A : Finset ℤ}
    (hA : A ⊆ Finset.Icc 1 (2 * (n : ℤ))) :
    Function.support (step n A) ⊆ Icc 0 2 := by
  intro x hx
  by_contra ho
  have hidx : ⌈(n : ℝ) * x⌉ ∉ A :=
    fun h => ho (Ioc_subset_Icc_self ((index_mem hn x).mp (hA h)))
  exact hx (by simp [step, hidx])

theorem step_complement {n : ℕ} (hn : 0 < n) (A : Finset ℤ) (x : ℝ) :
    (Ioc (0 : ℝ) 2).indicator (fun y => 1 - step n A y) x =
    step n (Finset.Icc 1 (2 * (n : ℤ)) \ A) x := by
  classical
  simp only [Set.indicator, step, Finset.mem_sdiff, index_mem hn]
  split_ifs <;> simp_all

private def intersectCell (n : ℕ) (a b : ℤ) (t : ℝ) : Set ℝ :=
  Ioc (max (((a : ℝ) - 1) / n) (((b : ℝ) - 1) / n - t))
      (min ((a : ℝ) / n) ((b : ℝ) / n - t))

private theorem cell_mul (n : ℕ) (a b : ℤ) (x t : ℝ) :
    (cell n a).indicator (1 : ℝ → ℝ) x * (cell n b).indicator (1 : ℝ → ℝ) (x+t)
      = (intersectCell n a b t).indicator (1 : ℝ → ℝ) x := by
  have h : x ∈ intersectCell n a b t ↔ x ∈ cell n a ∧ x+t ∈ cell n b := by
    simp only [intersectCell, cell, mem_Ioc, max_lt_iff, le_min_iff,
      sub_lt_iff_lt_add, le_sub_iff_add_le]
    tauto
  simp only [Set.indicator, Pi.one_apply, h]
  split_ifs <;> simp_all

private theorem intersect_len {n : ℕ} (hn : 0 < n) (a b : ℤ) (t : ℝ) :
    volume.real (intersectCell n a b t) =
      max 0 (1 - |((b - a : ℤ) : ℝ) - n*t|) / n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let d : ℝ := ((b : ℝ) - a) / n - t
  have e1 : (b : ℝ) / n - t = a/n + d := by dsimp [d]; ring
  have e2 : ((b : ℝ)-1) / n - t = (a-1)/n + d := by dsimp [d]; ring
  have e3 : (a : ℝ)/n - (a-1)/n = 1/n := by ring
  have e4 : ((b - a : ℤ) : ℝ) - n*t = n*d := by
    dsimp [d]; push_cast; field_simp
  rw [intersectCell, Real.volume_real_Ioc, e1, e2, e4, abs_mul, abs_of_pos hn',
    ← max_div_div_right hn'.le, zero_div, max_comm (0 : ℝ)]
  congr 1
  by_cases hd : 0 ≤ d
  · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg hd]
    field_simp
    ring
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]
    field_simp
    ring

theorem step_correlation {n : ℕ} (hn : 0 < n) (A B : Finset ℤ) (t : ℝ) :
    (∫ x, step n A x * step n B (x+t)) =
    (∑ p ∈ A ×ˢ B, max 0 (1 - |((p.2-p.1 : ℤ) : ℝ) - n*t|)) / n := by
  classical
  have he (x : ℝ) : step n A x * step n B (x+t) =
      ∑ p ∈ A ×ˢ B, (intersectCell n p.1 p.2 t).indicator (1 : ℝ → ℝ) x := by
    rw [step_sum hn, step_sum hn, Finset.sum_mul, Finset.sum_product]
    simp_rw [Finset.mul_sum, cell_mul]
  simp_rw [he]
  have hi (p : ℤ × ℤ) : Integrable ((intersectCell n p.1 p.2 t).indicator (1 : ℝ → ℝ)) :=
    (integrableOn_const (by simp [intersectCell])).integrable_indicator measurableSet_Ioc
  rw [integral_finsetSum _ (fun p _ => hi p), Finset.sum_div]
  exact Finset.sum_congr rfl fun p _ =>
    (integral_indicator_one measurableSet_Ioc).trans (intersect_len hn p.1 p.2 t)

end
end MinimumOverlap
