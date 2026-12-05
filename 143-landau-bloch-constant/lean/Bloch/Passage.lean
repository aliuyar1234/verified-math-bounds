import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open Set MeasureTheory
open scoped Interval

namespace Bloch

private theorem compact_hits {r : ℝ → ℝ} {a b k : ℝ}
    (h : ContinuousOn r (Icc a b)) : IsCompact (Icc a b ∩ r ⁻¹' {k}) :=
  isCompact_Icc.of_isClosed_subset
    (h.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left

/-- Select the last hit of the lower radius before the first hit of the upper
radius. The whole prefix stays below the upper radius. -/
theorem firstPassageBand {a b l h : ℝ} {r : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn r (Icc a b)) (ha : r a ≤ l) (hl : l ≤ h) (hb : h ≤ r b) :
    ∃ s t : ℝ, a ≤ s ∧ s ≤ t ∧ t ≤ b ∧ r s = l ∧ r t = h ∧
      IsLeast (Icc a b ∩ r ⁻¹' {h}) t ∧ IsGreatest (Icc a t ∩ r ⁻¹' {l}) s ∧
      (∀ x ∈ Icc a t, r x ≤ h) ∧ (∀ x ∈ Icc s t, l ≤ r x) := by
  obtain ⟨y, hy, hy'⟩ := intermediate_value_Icc hab hc (show h ∈ Icc _ _ from ⟨ha.trans hl, hb⟩)
  obtain ⟨t, ht⟩ := (compact_hits (k := h) hc).exists_isLeast ⟨y, hy, hy'⟩
  have htI : t ∈ Icc a b := ht.1.1
  have hrt : r t = h := ht.1.2
  have hct := hc.mono (Icc_subset_Icc_right htI.2)
  obtain ⟨z, hz, hz'⟩ := intermediate_value_Icc htI.1 hct
    (show l ∈ Icc _ _ from ⟨ha, hrt ▸ hl⟩)
  obtain ⟨s, hs⟩ := (compact_hits (k := l) hct).exists_isGreatest ⟨z, hz, hz'⟩
  refine ⟨s,t,hs.1.1.1,hs.1.1.2,htI.2,hs.1.2,hrt,ht,hs,?_,?_⟩
  · intro x hx
    by_contra! hgt
    obtain ⟨q, hq, hrq⟩ := intermediate_value_Icc hx.1
      (hc.mono (Icc_subset_Icc_right (hx.2.trans htI.2)))
      (show h ∈ Icc _ _ from ⟨ha.trans hl, hgt.le⟩)
    have htx := ht.2 (show q ∈ Icc a b ∩ r ⁻¹' {h} from ⟨⟨hq.1,hq.2.trans (hx.2.trans htI.2)⟩,hrq⟩)
    have e : x = t := le_antisymm hx.2 (htx.trans hq.2)
    exact (hgt.ne (e ▸ hrt.symm))
  · intro x hx
    by_contra! hlt
    obtain ⟨q, hq, hrq⟩ := intermediate_value_Icc hx.2
      (hct.mono (Icc_subset_Icc_left (hs.1.1.1.trans hx.1)))
      (show l ∈ Icc _ _ from ⟨hlt.le, hrt ▸ hl⟩)
    have hqs := hs.2 (show q ∈ Icc a t ∩ r ⁻¹' {l} from ⟨⟨(hs.1.1.1.trans hx.1).trans hq.1,hq.2⟩,hrq⟩)
    have e : x = s := le_antisymm (hq.1.trans hqs) hx.1
    exact hlt.ne (e ▸ hs.1.2)

/-- The excess in one successful crossing dominates the change of a radial
primitive. Signed lower improvements are allowed even on backtracking paths. -/
theorem band_gain {a b : ℝ} {r v s f L m M : ℝ → ℝ}
    (hab : a ≤ b) (hV : ∀ t ∈ Icc a b, |s t| ≤ v t)
    (hbase : ∀ t ∈ Icc a b, L (r t) ≤ f t)
    (hlower : ∀ t ∈ Icc a b, m (r t) ≤ f t)
    (hr : ∀ t ∈ uIcc a b, HasDerivAt r (s t) t)
    (hm : ∀ t ∈ uIcc a b, HasDerivAt M (max 0 (m (r t) - L (r t))) (r t))
    (hmi : IntervalIntegrable (fun t => max 0 (m (r t) - L (r t)) * s t) volume a b)
    (hfi : IntervalIntegrable (fun t => (f t - L (r t)) * v t) volume a b) :
    M (r b) - M (r a) ≤ ∫ t in a..b, (f t - L (r t)) * v t := by
  have hc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => (hm x hx).comp x (hr x hx)) hmi
  simp only [Function.comp_apply] at hc
  rw [← hc]
  apply intervalIntegral.integral_mono_on hab hmi hfi
  intro t ht
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hV t ht)) (le_max_left _ _)).trans
    (mul_le_mul_of_nonneg_right
      (max_le (sub_nonneg.mpr (hbase t ht)) (sub_le_sub_right (hlower t ht) _))
      ((abs_nonneg _).trans (hV t ht)))

end Bloch
