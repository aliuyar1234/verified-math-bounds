import Dobrowolski.Weighted
import Dobrowolski.Certificates

namespace Dobrowolski

open Finset Polynomial Real OrbitDescent Certificates

/-- The prime-only ordinary determinant hypothesis used by the middle
certificate holds for the actual measure of every separated orbit. -/
theorem separated_prime_determinant {z : K} (hi : IsIntegral ℤ z) (hz : z ≠ 0)
    (hs : PowerSeparated (minpoly ℤ z)) :
    PrimeDeterminant (log (minpoly ℤ z).natDegree) (log (mahlerMeasure (minpoly ℤ z))) := by
  classical
  intro ps k hk hps
  simpa only [Nat.cast_one,one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.cast_sum] using
    weighted_prime_determinant hi hz hs ps k (fun _ => 1) hk hps

/-- Both effective inequalities for any separated orbit with log degree
in the entire middle interval. -/
theorem separated_bounds_medium {z : K} (hi : IsIntegral ℤ z) (hz : z ≠ 0)
    (hs : PowerSeparated (minpoly ℤ z))
    (hl : 80 ≤ log (minpoly ℤ z).natDegree) (hu : log (minpoly ℤ z).natDegree ≤ 466) :
    Bounds (minpoly ℤ z) := by
  have h := medium_prime_bound (separated_prime_determinant hi hz hs) hl hu
  have hpos : 0 ≤ profile (minpoly ℤ z).natDegree := by
    unfold profile
    exact pow_nonneg (div_nonneg (log_nonneg (by linarith)) (by linarith)) _
  have hm : 0 < mahlerMeasure (minpoly ℤ z) := zero_lt_one.trans_le (one_le_measure (minpoly.ne_zero hi))
  change (66190:ℝ)/100000*profile (minpoly ℤ z).natDegree < _ at h
  have hE := Real.add_one_le_exp (log (mahlerMeasure (minpoly ℤ z)))
  rw [exp_log hm] at hE
  constructor <;> linarith

end Dobrowolski
