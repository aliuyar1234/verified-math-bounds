import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import DiffBases.Coverage
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Finset

namespace DiffBases

private noncomputable def intervalOne (l u : ℝ) : ℝ → ℝ :=
  (Ico l u).indicator (fun _ ↦ 1)

private theorem intervalOne_integrable (l u : ℝ) : Integrable (intervalOne l u) :=
  (integrableOn_const (measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico

private theorem intervalOne_integral (l u : ℝ) :
    ∫ x, intervalOne l u x = max (u-l) 0 := by
  simp [intervalOne, integral_indicator measurableSet_Ico]

private theorem intervalOne_mul (l u l' u' t x : ℝ) :
    intervalOne l u x * intervalOne l' u' (x+t) =
      intervalOne (max l (l'-t)) (min u (u'-t)) x := by
  simp only [intervalOne, indicator, Set.mem_Ico, max_le_iff, lt_min_iff,
    sub_le_iff_le_add, lt_sub_iff_add_lt]
  split_ifs <;> norm_num <;> tauto

private noncomputable def box (w : ℝ) (a : ℤ) : ℝ → ℝ :=
  intervalOne (a*w) (a*w+w)

private theorem box_pair (w : ℝ) (p : ℤ × ℤ) (t x : ℝ) :
    box w p.2 x * box w p.1 (x+t) =
      intervalOne (max (p.2*w) (p.1*w-t)) (min (p.2*w+w) (p.1*w+w-t)) x :=
  intervalOne_mul .. 

private theorem box_pair_integrable (w : ℝ) (p : ℤ × ℤ) (t : ℝ) :
    Integrable (fun x ↦ box w p.2 x * box w p.1 (x+t)) := by
  simp_rw [box_pair]
  exact intervalOne_integrable ..

private theorem box_pair_integral (w : ℝ) (p : ℤ × ℤ) (t : ℝ) :
    ∫ x, box w p.2 x * box w p.1 (x+t) =
      max (w - |t - ((p.1 - p.2 : ℤ) : ℝ) * w|) 0 := by
  simp_rw [box_pair]
  rw [intervalOne_integral, Int.cast_sub]
  congr 1
  by_cases h : t ≤ (p.1 - p.2 : ℝ) * w
  · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), min_eq_left (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), min_eq_right (by linarith)]
    ring

private noncomputable def boxes (A : Finset ℤ) (w x : ℝ) := ∑ a ∈ A, box w a x

private theorem boxes_product (A : Finset ℤ) (w t x : ℝ) :
    boxes A w x * boxes A w (x+t) =
      ∑ p ∈ A ×ˢ A, box w p.2 x * box w p.1 (x+t) := by
  rw [sum_product, boxes, boxes]
  simp only [← Finset.sum_mul, ← Finset.mul_sum]

private theorem boxes_correlation (A : Finset ℤ) (w t : ℝ) :
    ∫ x, boxes A w x * boxes A w (x+t) =
      ∑ p ∈ A ×ˢ A, max (w - |t - ((p.1 - p.2 : ℤ) : ℝ) * w|) 0 := by
  simp_rw [boxes_product]
  rw [integral_finsetSum _ (fun p _ ↦ box_pair_integrable w p t)]
  simp_rw [box_pair_integral]

private theorem boxes_floor {n : ℕ} {A : Finset ℤ} (hn : 1 ≤ n) (hc : Covers n A)
    (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
    1 / (n : ℝ) ≤ ∫ x, boxes A (1/n) x * boxes A (1/n) (x+t) := by
  let N := (n : ℝ)
  let k := min ⌊t * N⌋ ((n : ℤ) - 1)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < n by omega)
  have hleft : -(n : ℤ) ≤ k := by
    refine le_min ?_ (by omega)
    apply Int.le_floor.mpr
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.1) hN.le]
  have hright : k+1 ≤ (n : ℤ) := by dsimp [k]; omega
  have hk : (k : ℝ) ≤ t*N := by
    apply le_trans _ (Int.floor_le (t*N))
    exact Int.cast_le.mpr (min_le_left _ _)
  have hk' : t*N ≤ (k : ℝ)+1 := by
    dsimp [k]; push_cast
    rw [← min_add_add_right]
    refine le_min (Int.lt_floor_add_one _).le ?_
    dsimp [N]; nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) hN.le]
  let K (j : ℤ) := max (1/N - |t - j * (1/N)|) 0
  have htwo := sum_over_represented ({k,k+1} : Finset ℤ) A id (Set.injOn_id _)
    (by intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> apply hc.signed hn <;> dsimp <;> omega)
    K (fun _ ↦ le_max_right _ _)
  have hne : k ≠ k+1 := by omega
  simp only [sum_insert (by simp [hne] : k ∉ ({k+1} : Finset ℤ)), sum_singleton, id] at htwo
  rw [boxes_correlation]
  change 1/N ≤ _
  refine le_trans ?_ htwo
  dsimp [K]
  have h1 : (k : ℝ) * (1/N) ≤ t := by
    rw [mul_one_div]; exact (div_le_iff₀ hN).mpr hk
  have h2 : t ≤ ((k+1 : ℤ) : ℝ) * (1/N) := by
    rw [mul_one_div, le_div_iff₀ hN]; exact_mod_cast hk'
  rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonpos (sub_nonpos.mpr h2)]
  push_cast
  linarith [le_max_left (1/N - (t - k*(1/N))) 0,
    le_max_left (1/N - -(t - ((k : ℝ)+1)*(1/N))) 0]

theorem thickened_basis_with_support {n : ℕ} {A : Finset ℤ} (hn : 1 ≤ n) (hc : Covers n A) :
    ∃ f : ℝ → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∫ x, f x = 1) ∧ Integrable f ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, n / (A.card : ℝ)^2 ≤ ∫ x, f x * f (x+t)) ∧
      ((∀ a ∈ A, 0 ≤ a ∧ a ≤ n) → Function.support f ⊆ Set.Icc 0 (1+1/(n:ℝ))) := by
  let w := 1 / (n : ℝ)
  let c := (n : ℝ) / A.card
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hA : 0 < (A.card : ℝ) := by exact_mod_cast (hc.nonempty hn).card_pos
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hbi : Integrable (boxes A w) :=
    integrable_finsetSum A fun a _ ↦ intervalOne_integrable _ _
  refine ⟨fun x ↦ c * boxes A w x, measurable_const.mul ?_, ?_, ?_, hbi.const_mul _, ?_, ?_⟩
  · apply Finset.measurable_fun_sum
    intro a _
    exact measurable_const.indicator measurableSet_Ico
  · intro x
    apply mul_nonneg (by dsimp [c]; positivity)
    exact sum_nonneg fun a _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x
  · rw [integral_const_mul]
    unfold boxes box
    rw [integral_finsetSum _ (fun a _ ↦ intervalOne_integrable _ _)]
    simp only [intervalOne_integral, add_sub_cancel_left, max_eq_left hw,
      sum_const, nsmul_eq_mul]
    dsimp [c, w]
    field_simp
  · intro t ht
    have e (x : ℝ) : c * boxes A w x * (c * boxes A w (x+t)) =
        c^2 * (boxes A w x * boxes A w (x+t)) := by ring
    simp_rw [e, integral_const_mul]
    calc (n : ℝ) / (A.card : ℝ)^2 = c^2 * w := by dsimp [c,w]; field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left (boxes_floor hn hc t ht) (sq_nonneg _)

  · intro hsub x hx
    by_contra hout
    change c*boxes A w x ≠ 0 at hx
    apply hx
    suffices boxes A w x = 0 by rw [this,mul_zero]
    apply Finset.sum_eq_zero
    intro a ha
    obtain ⟨hl,hu⟩ := hsub a ha
    have hl' : 0 ≤ (a : ℝ) := by exact_mod_cast hl
    have hu' : (a : ℝ) ≤ n := by exact_mod_cast hu
    apply Set.indicator_of_notMem
    intro hmem
    apply hout
    obtain ⟨hleft,hright⟩ := hmem
    have hlim : (n : ℝ)*w = 1 := by dsimp [w]; field_simp
    refine ⟨(mul_nonneg hl' hw).trans hleft, ?_⟩
    change x ≤ 1+w
    linarith [mul_le_mul_of_nonneg_right hu' hw]

theorem thickened_basis {n : ℕ} {A : Finset ℤ} (hn : 1 ≤ n) (hc : Covers n A) :
    ∃ f : ℝ → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∫ x, f x = 1) ∧ Integrable f ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, n / (A.card : ℝ)^2 ≤ ∫ x, f x * f (x+t) := by
  obtain ⟨f,hm,h0,hi,hf,hfloor,_⟩ := thickened_basis_with_support hn hc
  exact ⟨f,hm,h0,hi,hf,hfloor⟩

end DiffBases
