import Dobrowolski.TraceOrbit
import Dobrowolski.Frobenius
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

namespace Dobrowolski

open OrbitDescent TraceOrbit Polynomial Matrix Algebra

/-- The basic Frobenius divisor in the resultant of the two integer minimal
polynomials, for the element itself and its p-th power. -/
theorem prime_pow_dvd_powered_resultant {z : K} (hi : IsIntegral ℤ z)
    (hs : PowerSeparated (minpoly ℤ z)) {p : ℕ} (hp : p.Prime) :
    (p : ℤ)^(minpoly ℤ z).natDegree ∣ (minpoly ℤ z).resultant (minpoly ℤ (z^p)) := by
  classical
  let B := adjoin.powerBasis' hi
  let A := leftMulMatrix B.basis B.gen
  have hgen : (B.gen : K) = z := by simp [B]
  have hchar (n : ℕ) (hn : 0 < n) : (A^n).charpoly = minpoly ℤ (z^n) := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (hi.pow _))
      (charpoly_monic _) (minpoly.isIntegrallyClosed_dvd (hi.pow _) ?_) ?_
    · have hvan : aeval (B.gen^n) (A^n).charpoly = 0 := by
        apply (injective_iff_map_eq_zero (G := ↥(adjoin ℤ {z})) (leftMulMatrix B.basis)).mp
          (leftMulMatrix_injective B.basis)
        rw [← aeval_algHom_apply, map_pow]
        exact aeval_self_charpoly _
      let incl := (adjoin ℤ {z}).val
      have hh := congrArg incl hvan
      rw [← aeval_algHom_apply, map_pow, map_zero] at hh
      simpa only [show incl B.gen = z from hgen] using hh
    · rw [charpoly_natDegree_eq_dim,Fintype.card_fin,← powered_degree hi hs hn]
      exact le_rfl
  have h := prime_pow_dvd_charpoly_resultant A hp 1 1
  have h₁ : (A^1).charpoly = minpoly ℤ z := by simpa only [pow_one] using hchar 1 (by decide)
  have h₂ : (A^(1*p^1)).charpoly = minpoly ℤ (z^p) := by simpa only [pow_one,one_mul] using hchar p hp.pos
  have he := congrArg₂ (fun f g : ℤ[X] => f.resultant g f.natDegree g.natDegree) h₁ h₂
  rw [Fintype.card_fin] at h
  exact he ▸ h

end Dobrowolski
