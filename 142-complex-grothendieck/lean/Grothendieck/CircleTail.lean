import Grothendieck.Tail

open MeasureTheory ContinuousMap
open scoped InnerProductSpace

namespace Grothendieck

set_option maxHeartbeats 800000 in
/-- Uniform convergence of the power series on the circle identifies every Fourier mode
and gives the absolute tail directly from the squared boundary integral. -/
theorem hardy_tail_of_circle_series {T : ℝ} [Fact (0 < T)]
    (f : C(AddCircle T, ℂ)) {c : ℕ → ℂ} {R H : ℝ} (hR : 1 < R) (N : ℕ)
    (hs : HasSum (fun j : ℕ => (c j * (R : ℂ)^j) • fourier (j : ℤ)) f)
    (hH : (∫ t, ‖f t‖^2 ∂AddCircle.haarAddCircle) ≤ H) :
    Summable (fun k : ℕ => ‖c (k+N)‖) ∧
    ∑' k : ℕ, ‖c (k+N)‖ ≤ Real.sqrt (H * ((R⁻¹^N)^2/(1-(R⁻¹)^2))) := by
  let L := ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := T)) ℂ
  have hl := L.hasSum hs
  apply hardy_tail_of_fourier (L f) hR N
  · intro j
    have hh := (innerSL ℂ (fourierLp (T := T) 2 (j : ℤ))).hasSum hl
    have he (k : ℕ) :
        inner ℂ (fourierLp (T := T) 2 (j : ℤ)) (L ((c k * (R : ℂ)^k) • fourier (k : ℤ))) =
        if j=k then c j*(R : ℂ)^j else 0 := by
      rw [map_smul]
      change inner ℂ _ ((c k * (R : ℂ)^k) • fourierLp 2 (k : ℤ)) = _
      rw [inner_smul_right, orthonormal_iff_ite.mp orthonormal_fourier]
      by_cases hj : j=k <;> simp [hj]
    have hsingle : HasSum (fun k : ℕ => if j=k then c j*(R : ℂ)^j else 0) (c j*(R : ℂ)^j) :=
      hasSum_ite_eq' j (c j*(R : ℂ)^j)
    change HasSum (fun k : ℕ => inner ℂ (fourierLp 2 (j : ℤ))
      (L ((c k * (R : ℂ)^k) • fourier (k : ℤ)))) (inner ℂ (fourierLp 2 (j : ℤ)) (L f)) at hh
    simp_rw [he] at hh
    rw [← fourierBasis_repr, HilbertBasis.repr_apply_apply, coe_fourierBasis]
    exact hh.unique hsingle
  · apply le_trans _ hH
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toAEEqFun AddCircle.haarAddCircle f] with t ht
    rw [show (L f) t = f t from ht]

end Grothendieck
