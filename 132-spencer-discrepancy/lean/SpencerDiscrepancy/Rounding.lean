import SpencerDiscrepancy.SmallDimensions

/-! Conditional exponential moments on finite fibers and the final rounding inequality. -/

namespace SpencerDiscrepancy

open Finset

/-- An MGF bound bounds the total row increment on any positive-mass event. -/
theorem fiber_increment {Ω : Type*} [Fintype Ω] (s : Finset Ω) (p Δ : Ω → ℝ)
    (hp : ∀ e, 0 ≤ p e) {mass t c : ℝ} (hm : ∑ e ∈ s, p e = mass)
    (hmpos : 0 < mass) (ht : 0 < t)
    (hmgf : ∑ e, p e * Real.exp (t * Δ e) ≤ Real.exp c) :
    ∑ e ∈ s, p e * Δ e ≤ mass * ((c + Real.log (1/mass))/t) := by
  have hw (e) (_ : e ∈ s) : 0 ≤ p e / mass := div_nonneg (hp e) hmpos.le
  have hsum : ∑ e ∈ s, p e / mass = 1 := by rw [← sum_div, hm, div_self hmpos.ne']
  have hj := convexOn_exp.map_sum_le hw hsum (fun e _ ↦ Set.mem_univ (t * Δ e))
  simp only [smul_eq_mul] at hj
  have hrestrict : ∑ e ∈ s, p e * Real.exp (t * Δ e) ≤ Real.exp c :=
    (sum_le_univ_sum_of_nonneg fun e ↦ mul_nonneg (hp e) (Real.exp_pos _).le).trans hmgf
  have h' : Real.exp ((∑ e ∈ s, p e * Δ e)*t/mass) ≤ Real.exp c / mass := by
    calc _ = Real.exp (∑ e ∈ s, p e / mass * (t * Δ e)) := by
           congr 1
           rw [sum_mul, sum_div]
           apply sum_congr rfl
           intro e _
           ring
         _ ≤ _ := hj
         _ = (∑ e ∈ s, p e * Real.exp (t * Δ e)) / mass := by
           rw [sum_div]
           apply sum_congr rfl
           intro e _
           ring
         _ ≤ _ := div_le_div_of_nonneg_right hrestrict hmpos.le
  have hlog : Real.exp c / mass = Real.exp (c + Real.log (1 / mass)) := by
    rw [Real.exp_add, Real.exp_log (by positivity)]
    ring
  rw [hlog, Real.exp_le_exp] at h'
  have := (div_le_iff₀ hmpos).mp h'
  rw [← mul_div_assoc, le_div_iff₀ ht]
  linarith

/-- Apply the separately chosen temperature on every possible winning row.
The upper bound P is tested only against the distribution of the winning row. -/
theorem rounding_from_prices {Ω I : Type*} [Fintype Ω] [Nonempty Ω] [Fintype I] [Nonempty I]
    (p : Ω → ℝ) (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e = 1)
    (y : I → ℝ) (Δ : I → Ω → ℝ) (price : ℝ → ℝ) (hzero : price 0 = 0)
    (P offset : ℝ)
    (hP : ∀ q : I → ℝ, (∀ i, 0 ≤ q i) → (∑ i, q i = 1) →
      ∑ i, (q i*y i + price (q i)) ≤ P)
    (hprice : ∀ i, ∀ q : ℝ, 0 < q → q ≤ 1 → ∃ t c : ℝ, 0 < t ∧
      (∑ e, p e * Real.exp (t * Δ i e) ≤ Real.exp c) ∧
      q*((c + Real.log (1/q))/t) ≤ price q + q*offset) :
    ∃ e, ∀ i, y i + Δ i e ≤ P + offset := by
  classical
  have hmax (e : Ω) : ∃ i : I, ∀ j, y j + Δ j e ≤ y i + Δ i e := by
    obtain ⟨i, _, hi⟩ := exists_max_image univ (fun j ↦ y j + Δ j e) univ_nonempty
    exact ⟨i, fun j ↦ hi j (mem_univ _)⟩
  choose winner hw using hmax
  let fiber (i : I) := univ.filter (fun e ↦ winner e = i)
  let q (i : I) := ∑ e ∈ fiber i, p e
  have hq i : 0 ≤ q i := sum_nonneg fun e _ ↦ hp e
  have htotal : ∑ i, q i = 1 := (sum_fiberwise univ winner p).trans hs
  have hf i : ∑ e ∈ fiber i, p e * Δ i e ≤ price (q i) + q i * offset := by
    rcases (hq i).eq_or_lt with hz | hpos
    · have hmass : ∑ e ∈ fiber i, p e = 0 := hz.symm
      have hz' := (sum_eq_zero_iff_of_nonneg (fun e (_ : e ∈ fiber i) ↦ hp e)).mp hmass
      rw [hz.symm, hzero, zero_mul, add_zero]
      exact le_of_eq (sum_eq_zero fun e he ↦ by rw [hz' e he, zero_mul])
    · have hle : q i ≤ 1 := (single_le_sum (fun j _ ↦ hq j) (mem_univ i)).trans_eq htotal
      obtain ⟨t,c,ht,hm,hc⟩ := hprice i (q i) hpos hle
      exact (fiber_increment (fiber i) p (Δ i) hp rfl hpos ht hm).trans hc
  let F (e : Ω) := y (winner e) + Δ (winner e) e
  have hlocal (i : I) : ∑ e ∈ fiber i, p e * F e ≤ q i*y i + price (q i) + q i*offset := by
    calc _ = ∑ e ∈ fiber i, p e * (y i + Δ i e) :=
           sum_congr rfl fun e he ↦ by simp only [F, (mem_filter.mp he).2]
         _ = q i*y i + ∑ e ∈ fiber i, p e * Δ i e := by
           simp_rw [mul_add, sum_add_distrib, q, sum_mul]
         _ ≤ _ := by linarith only [hf i]
  obtain ⟨e, he⟩ := exists_le_weighted_sum p F hp hs
  refine ⟨e, fun i ↦ (hw e i).trans (he.trans ?_)⟩
  calc _ = ∑ i, ∑ e ∈ fiber i, p e * F e := (sum_fiberwise univ winner _).symm
       _ ≤ _ := sum_le_sum fun i _ ↦ hlocal i
       _ = (∑ i, (q i*y i + price (q i))) + offset := by
         rw [sum_add_distrib, ← sum_mul, htotal, one_mul]
       _ ≤ _ := add_le_add (hP q hq htotal) le_rfl

end SpencerDiscrepancy
