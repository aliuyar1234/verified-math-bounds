module

public import FEI.Rates

/-! Left derivatives at moving-boundary contacts and the two restriction rates of (F3).
The boundary regime persists when time decreases, including at a first contact. -/
@[expose] public section
noncomputable section
namespace FEI
open Real Set Filter Cube
open scoped Topology

private def rawMean (q : Bias) (t : ℝ) :=
  (2*q.val-1) * exp (2*(t-log 2))

private theorem exp_le_two {t : ℝ} (ht : t ≤ log 2) : exp t ≤ 2 :=
  (exp_le_exp.mpr ht).trans_eq (exp_log (by norm_num))

private theorem bitFlow_mean (q : Bias) {t : ℝ} (ht : t ∈ interiorTime) :
    (bitFlow q t).val = (1 + meanPath q t)/2 ∧ |2*(bitFlow q t).val-1| ≤ exp t - 1 := by
  have he := exp_le_two ht.2
  have hp := one_le_exp_iff.mpr ht.1.le
  have hl : 1 - exp t ≤ meanPath q t :=
    le_min (by linarith) (le_max_left _ _)
  have hu : meanPath q t ≤ exp t - 1 := min_le_left _ _
  have hx : (bitFlow q t).val = (1 + meanPath q t)/2 := by
    unfold bitFlow
    dsimp only
    rw [min_eq_right (by linarith : (1 + meanPath q t)/2 ≤ 1),
      max_eq_right (by linarith : 0 ≤ (1 + meanPath q t)/2)]
  exact ⟨hx, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem rawMean_eq (q : Bias) (t : ℝ) :
    rawMean q t = (2*q.val-1) * (exp t)^2 / 4 := by
  rw [rawMean,two_mul (t-log 2),exp_add,exp_sub,exp_log (by norm_num)]
  ring

private theorem persist {k s t : ℝ} (ht : t ≤ log 2) (hst : s ≤ t)
    (h : exp t - 1 ≤ k * (exp t)^2 / 4) :
    exp s - 1 ≤ k * (exp s)^2 / 4 := by
  have h₁ := exp_le_two ht
  have h₂ := exp_le_exp.mpr hst
  have h₃ : 0 ≤ exp t + exp s - exp t * exp s := by
    linarith only [mul_nonneg (exp_pos s).le (sub_nonneg.mpr h₁),
      mul_nonneg (exp_pos t).le (sub_nonneg.mpr (h₂.trans h₁))]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (exp_pos t))
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (exp s)),
    mul_nonneg (sub_nonneg.mpr h₂) h₃]

private theorem left_branch (q : Bias) {t d : ℝ} (ht : t ∈ interiorTime)
    {g : ℝ → ℝ} (hg : HasDerivAt g d t)
    (he : ∀ s, 0 < s → s ≤ t → meanPath q s = g s) :
    2*(bitFlow q t).val-1 = g t ∧
    HasDerivWithinAt (fun z => (bitFlow q z).val) (d/2) (Iio t) t := by
  have hh (s : ℝ) (hs : 0 < s) (hst : s ≤ t) :
      (bitFlow q s).val = (1+g s)/2 := by
    rw [(bitFlow_mean q ⟨hs,hst.trans ht.2⟩).1,he s hs hst]
  refine ⟨by rw [hh t ht.1 le_rfl]; ring,?_⟩
  apply ((hg.const_add 1).div_const 2).hasDerivWithinAt.congr_of_eventuallyEq _ (hh t ht.1 le_rfl)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht.1)]
    with s hs hpos
  exact hh s hpos (le_of_lt (show s < t from hs))

private theorem bitFlow_cases (q : Bias) {t : ℝ} (ht : t ∈ interiorTime) :
    let h := fun d : ℝ => HasDerivWithinAt (fun z => (bitFlow q z).val) (d/2) (Iio t) t
    h (2*(2*(bitFlow q t).val-1)) ∨
    (2*(bitFlow q t).val = exp t ∧ h (exp t)) ∨
    (2-2*(bitFlow q t).val = exp t ∧ h (-exp t)) := by
  dsimp only
  rcases le_or_gt (exp t - 1) (rawMean q t) with h|hu
  · have hh := left_branch q ht ((hasDerivAt_exp t).sub_const 1) (by
      intro s _ hst
      rw [rawMean_eq] at h
      have hs : exp s - 1 ≤ rawMean q s := by
        rw [rawMean_eq]
        exact persist ht.2 hst h
      exact min_eq_left (hs.trans (le_max_right _ _)))
    exact Or.inr (Or.inl ⟨by linarith [hh.1],hh.2⟩)
  rcases le_or_gt (rawMean q t) (1 - exp t) with h|hl
  · have hh := left_branch q ht ((hasDerivAt_exp t).const_sub 1) (by
      intro s hs hst
      rw [rawMean_eq] at h
      have hh := persist (k := -(2*q.val-1)) ht.2 hst (by linarith only [h])
      have hu' : rawMean q s ≤ 1 - exp s := by
        rw [rawMean_eq]
        linarith only [hh]
      change min (exp s - 1) (max (1 - exp s) (rawMean q s)) = 1 - exp s
      rw [max_eq_left hu',min_eq_right (by linarith [one_le_exp_iff.mpr hs.le])])
    exact Or.inr (Or.inr ⟨by linarith [hh.1],hh.2⟩)
  have hc : Continuous (rawMean q) := by unfold rawMean; fun_prop
  have hc₁ : Continuous (fun z : ℝ => exp z - 1) := by fun_prop
  have hc₂ : Continuous (fun z : ℝ => 1 - exp z) := by fun_prop
  have hd : HasDerivAt (rawMean q) (2 * rawMean q t) t := by
    have hh := ((((hasDerivAt_id' t).sub_const (log 2)).const_mul 2).exp).const_mul (2*q.val-1)
    convert hh using 1
    · rfl
    unfold rawMean
    ring
  have he (s : ℝ) (hs : s ∈ interiorTime) (hl' : 1-exp s < rawMean q s)
      (hu' : rawMean q s < exp s-1) : (bitFlow q s).val = (1+rawMean q s)/2 := by
    rw [(bitFlow_mean q hs).1]
    change (1 + min (exp s - 1) (max (1 - exp s) (rawMean q s)))/2 = _
    rw [max_eq_right hl'.le,min_eq_right hu'.le]
  have hx : 2*(bitFlow q t).val-1 = rawMean q t := by rw [he t ht hl hu]; ring
  left
  rw [hx]
  apply ((hd.const_add 1).div_const 2).hasDerivWithinAt.congr_of_eventuallyEq _ (he t ht hl hu)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht.1),
    mem_nhdsWithin_of_mem_nhds (hc.continuousAt.eventually_lt hc₁.continuousAt hu),
    mem_nhdsWithin_of_mem_nhds (hc₂.continuousAt.eventually_lt hc.continuousAt hl)]
    with s hs hpos hs₁ hs₂
  exact he s ⟨hpos,(le_of_lt (show s < t from hs)).trans ht.2⟩ hs₂ hs₁

private theorem rates_total {x : Bias} {β lo hi : ℝ}
    (h₁ : lo*(-2*x.val)+hi*(2-2*x.val) = β)
    (h₂ : lo*(-2*x.val)^2+hi*(2-2*x.val)^2 = bitVar x) :
    (lo+hi)*bitVar x = bitVar x + 2*(2*x.val-1)*β := by
  rw [← h₁]
  unfold bitVar at *
  linarith only [h₂]

theorem bit_rates (q : Bias) (hq : 0 < q.val ∧ q.val < 1) {t : ℝ} (ht : t ∈ interiorTime) :
    ∃ w : BitRates (bitFlow q t) t,
      HasDerivWithinAt (fun z => (bitFlow q z).val) (w.β/2) (Iio t) t := by
  let x := bitFlow q t
  have hh : 0 < x.val ∧ x.val < 1 := by
    rcases ht.2.eq_or_lt with he|hu
    · have h : bitFlow q (log 2) = q := flow_end (a := bit) q
      simpa only [x,he,h] using hq
    · exact flow_open (a := bit) q hu
  have hp := hh.1
  have hm := sub_pos.mpr hh.2
  have hb := (bitFlow_mean q ht).2
  rcases bitFlow_cases q ht with hd|⟨he,hd⟩|⟨he,hd⟩
  · let l := (1-x.val)^2/x.val
    let r := x.val^2/(1-x.val)
    have h₁ : l*(-2*x.val)+r*(2-2*x.val) = 2*(2*x.val-1) := by
      unfold l r
      field_simp
      ring
    have h₂ : l*(-2*x.val)^2+r*(2-2*x.val)^2 = bitVar x := by
      unfold l r bitVar
      field_simp
      ring
    exact ⟨⟨_,l,r,by unfold l; positivity,by unfold r; positivity,h₁,h₂,rates_total h₁ h₂,
      Or.inl ⟨rfl,rfl,rfl⟩,hb,hp,hh.2⟩,hd⟩
  · let r := x.val/(1-x.val)
    change 2*x.val = exp t at he
    have h₁ : 0*(-2*x.val)+r*(2-2*x.val) = exp t := by
      rw [← he]
      unfold r
      field_simp
      ring
    have h₂ : 0*(-2*x.val)^2+r*(2-2*x.val)^2 = bitVar x := by
      unfold r bitVar
      field_simp
      ring
    exact ⟨⟨_,0,r,le_rfl,by unfold r; positivity,h₁,h₂,rates_total h₁ h₂,
      Or.inr (Or.inl ⟨rfl,he,rfl⟩),hb,hp,hh.2⟩,hd⟩
  · let l := (1-x.val)/x.val
    change 2-2*x.val = exp t at he
    have h₁ : l*(-2*x.val)+0*(2-2*x.val) = -exp t := by
      rw [← he]
      unfold l
      field_simp
      ring
    have h₂ : l*(-2*x.val)^2+0*(2-2*x.val)^2 = bitVar x := by
      unfold l bitVar
      field_simp
      ring
    exact ⟨⟨_,l,0,by unfold l; positivity,le_rfl,h₁,h₂,rates_total h₁ h₂,
      Or.inr (Or.inr ⟨rfl,he,rfl⟩),hb,hp,hh.2⟩,hd⟩

end FEI
