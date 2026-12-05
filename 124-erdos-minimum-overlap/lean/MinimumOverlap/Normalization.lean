import MinimumOverlap.Profile

open MeasureTheory Set
namespace MinimumOverlap
noncomputable section

/-- Exchanging the two colours puts the first moment in the certified half-interval. -/
theorem bound_of_nonnegative_moment (t : ℝ)
    (bound : ∀ (f : ℝ → ℝ), Measurable f → Function.support f ⊆ Icc 0 2 →
      (∀ x, 0≤f x ∧ f x≤1) → (∫ x, f x)=1 → 0≤firstMoment f → firstMoment f≤1 →
      ∀ M : ℝ, (∀ z, correlation f z≤M) → t≤M)
    {f : ℝ → ℝ} (hf : Measurable f) (hs : Function.support f ⊆ Icc 0 2)
    (hb : ∀ x, 0≤f x ∧ f x≤1) (hm : (∫ x, f x)=1) (M : ℝ) (cap : ∀ z, correlation f z≤M) : t≤M := by
  obtain ⟨hl,hu⟩ := abs_le.mp (moment_range hf hs hb hm)
  by_cases pos : 0≤firstMoment f
  · exact bound f hf hs hb hm pos hu M cap
  · let g := otherColor f
    have hg : Measurable g := (measurable_const.sub hf).indicator measurableSet_Icc
    have hs' : Function.support g ⊆ Icc 0 2 := support_indicator_subset ..
    have gm : (∫ x,g x)=1 := by
      have fi : Integrable f := by by_contra h; rw [integral_undef h] at hm; norm_num at hm
      have gi : Integrable g := by
        rw [← integrableOn_iff_integrable_of_support_subset hs']
        exact (integrableOn_const (C := (1:ℝ)) measure_Icc_lt_top.ne).mono' hg.aestronglyMeasurable
          (Filter.Eventually.of_forall (fun x => (abs_of_nonneg (other_range hb x).1).le.trans (other_range hb x).2))
      have c := (spin_properties hf hs hb hm).2.2.2
      change (∫ x,f x-g x)=0 at c; rw [integral_sub fi gi,hm] at c; linarith
    have flip : firstMoment g = -firstMoment f := other_firstMoment hs
    exact bound g hg hs' (other_range hb) gm (by linarith) (by linarith) M
      (fun z => (other_peak hs z).le.trans (cap (-z)))

end
end MinimumOverlap
