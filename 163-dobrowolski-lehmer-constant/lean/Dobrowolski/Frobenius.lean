import Dobrowolski.Determinant
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField

namespace Dobrowolski

open Matrix Polynomial

/-- All positive prime-power ratios, with the basic prime divisor at each edge. -/
theorem prime_pow_dvd_charpoly_resultant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) {p : ℕ} (hp : Nat.Prime p) (m j : ℕ) :
    (p : ℤ) ^ Fintype.card ι ∣
      (A ^ m).charpoly.resultant ((A ^ (m*p^j)).charpoly) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (ZMod p)
  let M := (A ^ m).map f
  have iter (n : ℕ) : (M^(p^n)).charpoly = M.charpoly := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ p n, pow_mul, ZMod.charpoly_pow_card, ih]
  have hmap : ((A^(m*p^j)).charpoly).map f = ((A^m).charpoly).map f := by
    rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, pow_mul, Matrix.map_pow]
    exact iter j
  rw [← (A^m).charpoly_natDegree_eq_dim]
  apply pow_dvd_resultant_of_coeff_congruence
  · simp
  · intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    simpa only [coeff_map, f, Int.coe_castRingHom] using congrArg (fun q => q.coeff i) hmap

end Dobrowolski
