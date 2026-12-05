import Dobrowolski.Reduction
import Mathlib.RingTheory.Polynomial.GaussLemma

namespace Dobrowolski

open Polynomial

/-- Clear the denominators of the monic rational minimal polynomial, divide by the
integer content, and choose the sign giving positive leading coefficient. -/
noncomputable def primitiveMinPoly (α : ℂ) : Polynomial ℤ :=
  let q := (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ α)).primPart
  if 0 < q.leadingCoeff then q else -q

theorem primitiveMinPoly_spec {α : ℂ} (ha : IsIntegral ℚ α) :
    Irreducible (primitiveMinPoly α) ∧ 0 < (primitiveMinPoly α).leadingCoeff ∧
    (primitiveMinPoly α).natDegree = (minpoly ℚ α).natDegree ∧
    Polynomial.aeval α (primitiveMinPoly α) = 0 := by
  let p := minpoly ℚ α
  let q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) p
  have hp : Irreducible p := minpoly.irreducible ha
  have hq : q ≠ 0 := IsFractionRing.integerNormalization_eq_zero_iff.not.mpr hp.ne_zero
  have heval : aeval α q.primPart = 0 := aeval_primPart_eq_zero hq
    (IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ) p (minpoly.aeval ℚ α))
  obtain ⟨c, hc, hmap⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  change q.map (algebraMap ℤ ℚ) = c • p at hmap
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hmap
  change q.map (Int.castRingHom ℚ) = C (c : ℚ) * p at hmap
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hc
  have hdeg : q.primPart.natDegree = p.natDegree := by
    rw [natDegree_primPart, ← natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int,
      hmap, natDegree_C_mul hc']
  have hi : Irreducible q.primPart := by
    apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast q.isPrimitive_primPart).2
    have hir := (irreducible_isUnit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc'))).2 hp
    rw [← hmap] at hir
    rw [show q.map (Int.castRingHom ℚ) = (C q.content * q.primPart).map (Int.castRingHom ℚ) from congrArg _ q.eq_C_content_mul_primPart] at hir
    rw [Polynomial.map_mul, map_C] at hir
    have hcont : (q.content : ℚ) ≠ 0 := by exact_mod_cast (content_eq_zero_iff.not.mpr hq)
    exact (irreducible_isUnit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hcont))).1 hir
  by_cases hs : 0 < q.primPart.leadingCoeff
  · have hnorm : primitiveMinPoly α = q.primPart := by
      change (if 0 < q.primPart.leadingCoeff then q.primPart else -q.primPart) = _
      simp [hs]
    rw [hnorm]
    exact ⟨hi, hs, hdeg, heval⟩
  · have hnorm : primitiveMinPoly α = -q.primPart := by
      change (if 0 < q.primPart.leadingCoeff then q.primPart else -q.primPart) = _
      simp [hs]
    have hneg : 0 < -q.primPart.leadingCoeff :=
      neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hs) (leadingCoeff_ne_zero.mpr hi.ne_zero))
    rw [hnorm, leadingCoeff_neg, natDegree_neg, map_neg, heval, neg_zero]
    exact ⟨(Associated.refl _).neg_left.irreducible_iff.mpr hi, hneg, hdeg, rfl⟩

end Dobrowolski
