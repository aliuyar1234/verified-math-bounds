module

public import Track175.Augment

@[expose] public section

noncomputable section
namespace Track175.ScalarBook
open Occupation Elimination Words Gram Rotation MeasureTheory Real Filter Bessel Topology
set_option maxHeartbeats 850000

variable {A : Set Torus} {p : ℝ}

theorem range_list {α : Type} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,List.range_succ,List.map_append,List.sum_append,ih]; simp

def backgroundCost (p : ℝ) (A : Set Torus) :=
  -808473530 - ∑ i ∈ Finset.range 18, 2*(rowAt background i 20:ℝ)*F p A (radiusAt i)

def backgroundExact (p : ℝ) (A : Set Torus) :=
  (∑ i ∈ Finset.range 19, 2*(rowAt background i 20:ℝ)*(1 - F p A (radiusAt i))) +
    (rowAt background 20 20:ℝ)*(1/density A - 1)

theorem background_le (hA : MeasurableSet A) (hd : 1234/10000 < density A)
    (hg : HasGap p A) : backgroundExact p A ≤ backgroundCost p A := by
  let f (i : ℕ) := rowAt background i 20
  have hh : 0 ≤ f 20 ∧ 1234*(2*(∑ i ∈ Finset.range 19, f i)-f 20) +
      10000*f 20 ≤ 1234 * (-808473530) := by
    have hu : ∑ i ∈ Finset.range 19, f i = ((List.range 19).map f).sum := by
      exact range_list f 19
    rw [hu]
    exact background_charge
  have hr : 1234*(2*(∑ i ∈ Finset.range 19, (f i:ℝ))-(f 20:ℝ)) +
      10000*(f 20:ℝ) ≤ 1234 * (-808473530) := by exact_mod_cast hh.2
  have h0 : (0:ℝ) ≤ f 20 := by exact_mod_cast hh.1
  have hp : 0 < density A := by linarith
  have hu : 1/density A ≤ 10000/1234 := by rw [div_le_div_iff₀ hp (by norm_num)]; linarith
  have ha := mul_le_mul_of_nonneg_left hu h0
  have he : F p A (radiusAt 18) = 0 := by
    rw [show radiusAt 18 = 1000 from by decide +kernel,at_unit hA hp hg]
  rw [backgroundExact,backgroundCost]
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,← Finset.mul_sum]
  have hs : (∑ i ∈ Finset.range 19, 2*(rowAt background i 20:ℝ)*F p A (radiusAt i)) =
      ∑ i ∈ Finset.range 18, 2*(rowAt background i 20:ℝ)*F p A (radiusAt i) := by
    rw [Finset.sum_range_succ,he,mul_zero,add_zero]
  rw [hs]
  unfold f at hr ha
  linarith only [hr,ha]

theorem background_trace (hA : MeasurableSet A) (hd : 0 < density A) (hg : HasGap p A) :
    ∀ᶠ u in 𝓝[≠] (1:ℝ), trace 21 background (ambient p A 0 u) =
      trace 20 (degreeMatrix 0) (ambient p A 0 u) + backgroundExact p A := by
  filter_upwards [vac_deriv hA hd hg] with u hu
  have ht : trace 20 background (ambient p A 0 u) =
      trace 20 (degreeMatrix 0) (ambient p A 0 u) := by
    apply trace_congr
    intro i j hi hj
    have he := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp background_matches i
      (List.mem_range.mpr hi)) j (List.mem_range.mpr hj))
    rw [he]
  have he : (∑ i ∈ Finset.range 19, 2*(rowAt background i 20:ℝ)*ambient p A 0 u i 20) =
      (∑ i ∈ Finset.range 19, 2*(rowAt background i 20:ℝ)*(1 - F p A (radiusAt i))) := by
    exact Finset.sum_congr rfl fun i hi => by rw [vac_cross hA hd p u (Finset.mem_range.mp hi)]
  rw [trace_border 20 _ (show Sym (ambient p A 0 u) from gram_sym _ _ _),ht,
    Finset.sum_range_succ,he,hu,mul_zero,add_zero,vac_last hA hd,add_assoc,backgroundExact]

theorem vacancy_bound (hA : MeasurableSet A) (hd : 1234/10000 < density A)
    (hg : HasGap p A) (l : ℕ) (hl : l < 135) :
    0 ≤ trace 19 (degreeMatrix l) (vac p A l) + derivativeCost p A l +
      (if l = 0 then backgroundCost p A else 0) := by
  have hp : 0 < density A := by linarith
  have hh := derivative_trace hA hp hg l
  by_cases h : l = 0
  · subst l
    rw [ite_eq_left rfl]
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (hh.add_const _)
    filter_upwards [background_trace hA hp hg] with u hu
    have he : 0 ≤ trace 21 background (ambient p A 0 u) :=
      gram_trace (vacancy_good hA p) (extend_field hA p 0 u) bg_ok.1 bg_ok.2
    exact (he.trans_eq hu).trans (add_le_add_right (background_le hA hd hg) _)
  · rw [ite_eq_right h,add_zero]
    apply ge_of_tendsto hh
    filter_upwards with u
    have ht := degree_shape l
    rw [ite_eq_left hl] at ht
    exact gram_trace (vacancy_good hA p) (extend_field hA p l u) ht (degree_psd hl)

end Track175.ScalarBook
