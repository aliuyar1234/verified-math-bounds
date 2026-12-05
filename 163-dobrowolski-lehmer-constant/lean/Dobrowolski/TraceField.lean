import Dobrowolski.TraceOrbit
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

namespace Dobrowolski.TraceOrbit

open Polynomial OrbitDescent IntermediateField

theorem inverse_conjugate {z : K} (hi : IsIntegral ℤ z) (hz : z ≠ 0)
    (hr : minpoly ℤ z = (minpoly ℤ z).reverse) : IsConjRoot ℚ z⁻¹ z := by
  let _ : Invertible z := invertibleOfNonzero hz
  apply IsConjRoot.symm
  rw [isConjRoot_iff_aeval_eq_zero (hi.tower_top (A := ℚ)),
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi,aeval_map_algebraMap]
  have h := ((minpoly ℤ z).eval₂_reverse_eq_zero_iff (algebraMap ℤ K) z).mpr (minpoly.aeval ℤ z)
  rwa [invOf_eq_inv,← hr] at h

private theorem trace_power_mem {z : K} (hz : z ≠ 0) (n : ℕ) :
    traceValue (z^n) ∈ ℚ⟮traceValue z⟯ := by
  let F := ℚ⟮traceValue z⟯
  have ht : traceValue z ∈ F := mem_adjoin_simple_self _ _
  induction n using Nat.twoStepInduction with
  | zero =>
    change traceValue (z^0) ∈ F
    rw [pow_zero,show traceValue (1:K) = 1+1 by simp [traceValue]]
    exact F.add_mem F.one_mem F.one_mem
  | one => simpa only [pow_one] using ht
  | more n h₀ h₁ =>
    have he : traceValue (z^(n+2)) =
        traceValue z * traceValue (z^(n+1)) - traceValue (z^n) := by
      simp only [traceValue,pow_succ,mul_inv_rev]
      field_simp
      ring
    rw [he]
    exact F.sub_mem (F.mul_mem ht h₁) h₀

/-- All the traces of positive powers generate one number field. -/
theorem powered_trace_field {z : K} (hi : IsIntegral ℤ z) (hr : IsConjRoot ℚ z⁻¹ z)
    (hz : z ≠ 0) (hnt : ∀ n : ℕ, 0 < n → z^n ≠ 1) (hs : PowerSeparated (minpoly ℤ z))
    {n : ℕ} (hn : 0 < n) :
    ℚ⟮traceValue (z^n)⟯ = ℚ⟮traceValue z⟯ := by
  have h₀ := trace_integral hi hr
  have h₁ := trace_integral (hi.pow n) (reciprocal_power hr n)
  let := adjoin.finiteDimensional (h₀.tower_top (A := ℚ))
  apply eq_of_le_of_finrank_le (adjoin_simple_le_iff.mpr (trace_power_mem hz n))
  rw [adjoin.finrank (h₀.tower_top (A := ℚ)),adjoin.finrank (h₁.tower_top (A := ℚ)),
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h₀,
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h₁,
    natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ),
    natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ)]
  have he := trace_degree hi hr hz hnt
  have he' := powered_trace_degree hi hr hz hnt hs hn
  omega

end Dobrowolski.TraceOrbit
