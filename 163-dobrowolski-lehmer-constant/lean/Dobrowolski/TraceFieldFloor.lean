import Dobrowolski.TraceField
import Dobrowolski.TraceFloor

namespace Dobrowolski.TraceOrbit

open IntermediateField Polynomial OrbitDescent Real

local instance (t : K) : NumberField ℚ⟮t⟯ where
  to_finiteDimensional := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) t)

/-- The discriminant of the simple field divides that of the polynomial
of its integral generator, in absolute value. -/
theorem simple_field_floor {t : K} (hi : IsIntegral ℤ t) :
    |(NumberField.discr ℚ⟮t⟯:ℝ)| ≤ ‖((minpoly ℤ t).map (Int.castRingHom ℂ)).discr‖ := by
  let F := ℚ⟮t⟯
  let b := adjoin.powerBasis (hi.tower_top (A := ℚ))
  have he : algebraMap F K b.gen = t := rfl
  have hb : IsIntegral ℤ b.gen := isIntegral_algebraMap_iff.mp (he.symm ▸ hi)
  have heq := minpoly.algebraMap_eq (A := ℤ) (algebraMap F K).injective b.gen
  rw [he] at heq
  rw [heq]
  exact OrderDiscriminant.field_discr_le_minpoly b hb

/-- All the powered minimal polynomials receive the same squared field
discriminant, including when their integral orders have different indices. -/
theorem common_field_discriminant {z : K} (hi : IsIntegral ℤ z) (hr : IsConjRoot ℚ z⁻¹ z)
    (hz : z ≠ 0) (hnt : ∀ n : ℕ, 0 < n → z^n ≠ 1) (hs : PowerSeparated (minpoly ℤ z))
    (hd : 4 ≤ (minpoly ℤ z).natDegree) {n : ℕ} (hn : 0 < n) :
    |(NumberField.discr ℚ⟮traceValue z⟯:ℝ)|^2 ≤
      ‖((minpoly ℤ (z^n)).map (Int.castRingHom ℂ)).discr‖ := by
  have hf := simple_field_floor (trace_integral (hi.pow n) (reciprocal_power hr n))
  let H (F : IntermediateField ℚ K) [NumberField F] : ℝ := |(NumberField.discr F:ℝ)|
  change H ℚ⟮traceValue (z^n)⟯ ≤ _ at hf
  have eqF := powered_trace_field hi hr hz hnt hs hn
  have eqD (A B : IntermediateField ℚ K) [NumberField A] [NumberField B] (he : A=B) :
      H A = H B := by subst B; rfl
  rw [eqD _ _ eqF] at hf
  exact (pow_le_pow_left₀ (abs_nonneg _) hf 2).trans (powered_discr_floor hi hr hz hnt hs hd hn)

end Dobrowolski.TraceOrbit
