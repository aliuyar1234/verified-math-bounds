import Polya.Bernstein
import Polya.Numbers

open MeasureTheory
namespace Polya.Dual

/-- The integer controls in the verifier reconstruct each physical polynomial
exactly on the grid, before linear interpolation raises the degree to five. -/
theorem control_reconstructs (n d k : ℕ) {p : ℕ} (hp : p ≤ 4) (hd : 0 < d) (u : ℝ) :
    24*(d:ℝ)^4 * (((k:ℝ)+u)*n/d)^p =
    ∑ h : Fin 5, Polya.bern 4 h u * (control n d k h p : ℝ) := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  interval_cases p <;>
    norm_num [Fin.sum_univ_succ, Polya.bern, control, Nat.choose,
      List.range_succ, List.foldl_append] <;> field_simp <;> ring

private theorem integrate_coefficients (c : Fin 7 → ℝ) :
    (∫ u in (0:ℝ)..1, ∑ j : Fin 7, c j*u^j.val) = ∑ j : Fin 7, c j/(j.val+1) := by
  rw [intervalIntegral.integral_finsetSum (fun j _ => (by fun_prop :
    Continuous (fun u : ℝ => c j*u^j.val)).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp [div_eq_mul_inv]

private def binCoeff (h i : ℕ) : ℤ :=
  if h ≤ i ∧ i ≤ 5 then (5:ℕ).choose h * ((5-h).choose (i-h):ℤ) * (-1)^(i-h) else 0

/-- Integrating one degree-five basis function against the planar radial
density, with the Jacobian of the affine cell map included. -/
theorem planar_control_volume (a δ : ℝ) (h : Fin 6) :
    (∫ u in (0:ℝ)..1, Polya.bern 5 h u * (2*δ*(a+δ*u))) =
    2*δ*(a/6+δ*(h.val+1)/42) := by
  let c (i : Fin 7) : ℝ := 2*δ*(a*(binCoeff h i:ℝ) +
    δ*(if i.val = 0 then 0 else (binCoeff h (i.val-1):ℝ)))
  have eqn (u : ℝ) : Polya.bern 5 h u * (2*δ*(a+δ*u)) =
      ∑ i : Fin 7, c i * u^i.val := by
    fin_cases h <;> norm_num [c,binCoeff,Polya.bern,Fin.sum_univ_succ,Nat.choose] <;> ring
  simp_rw [eqn]
  rw [integrate_coefficients]
  fin_cases h <;> norm_num [c,binCoeff,Fin.sum_univ_succ,Nat.choose] <;> ring

end Polya.Dual

