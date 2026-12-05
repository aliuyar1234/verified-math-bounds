import SpencerDiscrepancy.Moments

/-! Reflection and convexity extend signed endpoint bounds to arbitrary matrix entries. -/

namespace SpencerDiscrepancy.Moments

theorem unit_interval_moment (η lam c : ℝ) (hlam : 0 ≤ lam)
    (hmean : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → num η x ≤ den η x)
    (hneg : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → num η x ≤ den η x →
      moment η x (-lam) ≤ Real.exp (c*(1-x^2)))
    (hpos : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → num η x ≤ den η x →
      moment η x lam ≤ Real.exp (c*(1-x^2)))
    {x v : ℝ} (hx : |x| ≤ 1) (hv : |v| ≤ 1) :
    moment η x (lam*v) ≤ Real.exp (c*(1-x^2)) := by
  have hn {z w : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (hw : |w| ≤ 1) :
      moment η z (lam*w) ≤ Real.exp (c*(1-z^2)) := by
    have hm := hmean z hz hz'
    have hbound : |mean η z| ≤ 1 := by
      have hnum : 0 ≤ num η z := by unfold num; positivity
      unfold mean
      rw [abs_of_nonneg (div_nonneg hnum (den_pos _ _).le), div_le_one (den_pos _ _)]
      exact hm
    have hseg : lam*w ∈ segment ℝ (-lam) lam := by
      rw [segment_eq_Icc (by linarith)]
      obtain ⟨hl,hr⟩ := abs_le.mp hw
      exact ⟨by linarith [mul_le_mul_of_nonneg_left hl hlam],
        by linarith [mul_le_mul_of_nonneg_left hr hlam]⟩
    exact ((moment_convex hbound).le_on_segment (Set.mem_univ _) (Set.mem_univ _) hseg).trans
      (max_le (hneg z hz hz' hm) (hpos z hz hz' hm))
  rcases le_total 0 x with h | h
  · exact hn h (abs_le.mp hx).2 hv
  · have hh := hn (z := -x) (w := -v) (by linarith) (by linarith [(abs_le.mp hx).1])
      (by simpa using hv)
    simpa [moment_reflect] using hh

theorem row_mgf_of_unit {n : ℕ} (η lam c : ℝ) (x v : Fin n → ℝ)
    (hx : ∀ j, |x j| ≤ 1) (hv : ∀ j, |v j| ≤ 1) (hmean : ∀ j, |mean η (x j)| ≤ 1)
    (hunit : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → moment η a (lam*b) ≤ Real.exp (c*(1-a^2))) :
    ∑ e, prob (fun j ↦ mean η (x j)) e *
      Real.exp (lam*∑ j, v j*(sign (e j)-x j)) ≤ Real.exp (c * ∑ j, (1-x j^2)) := by
  simpa only [Finset.mul_sum,mul_assoc,moment] using
    mgf_le (fun j ↦ mean η (x j)) hmean (fun j b ↦ (lam*v j)*(sign b-x j)) (fun j ↦ c*(1-x j^2))
      (fun j ↦ hunit (x j) (v j) (hx j) (hv j))

end SpencerDiscrepancy.Moments
