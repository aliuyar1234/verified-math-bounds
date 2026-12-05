import Dobrowolski.MergedPairs
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Dobrowolski

open Finset Matrix Real
open scoped ComplexConjugate

/-- Two nodes on reciprocal radii lie within 2u exp(u) of each other,
where u is the logarithm of the larger radius. -/
theorem reciprocal_distance {z : ℂ} (hz : 1 < ‖z‖) :
    ‖(conj z)⁻¹-z‖ ≤ (2*log ‖z‖)*‖z‖ := by
  let R := ‖z‖
  let u := log R
  have hp : 0 < R := zero_lt_one.trans hz
  have hzne : z ≠ 0 := norm_ne_zero_iff.mp hp.ne'
  have hz' : conj z ≠ 0 := (map_ne_zero _).mpr hzne
  have he : ((R^2:ℝ):ℂ) = conj z*z := by rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
  have hw : (conj z)⁻¹-z = ((1-R^2:ℝ):ℂ)/(conj z) := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,he]
    field_simp
  have hd : 1 ≤ R^2 := one_le_pow₀ hz.le
  rw [hw,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hd),Complex.norm_conj]
  have hsmall := Real.add_one_le_exp (-(2*u))
  have hex : exp (-(2*u)) = (R^2)⁻¹ := by rw [Real.exp_neg,two_mul,exp_add,← sq,Real.exp_log hp]
  rw [hex,← one_div,le_div_iff₀ (sq_pos_of_pos hp)] at hsmall
  change -(1-R^2)/R ≤ 2*u*R
  apply (div_le_iff₀ hp).mpr
  linarith only [show (-(2*u)+1)*(R*R) ≤ 1 by simpa only [sq] using hsmall]

theorem gram_reciprocal_pair {r N : ℕ} (hN : r+r ≤ N) {z : ℂ} (hz : 1 < ‖z‖) :
    let B := jetBlock N (pairNodes r z ((conj z)⁻¹))
    (B.conjTranspose*B).det.re ≤ (2*log ‖z‖)^(2*r^2) *
      exp (2*log ‖z‖*r*(N-r:ℕ)) * gramAtOne N (r+r) := by
  have hw : ‖(conj z)⁻¹‖ ≤ 1 := by rw [norm_inv,Complex.norm_conj]; exact inv_le_one_of_one_le₀ hz.le
  have hne : z ≠ (conj z)⁻¹ := fun h => hz.not_ge ((congrArg norm h).trans_le hw)
  have hc : 0 ≤ gramAtOne N (r+r) := by
    rw [gramAtOne_choose hN]
    exact prod_nonneg fun _ _ => by positivity
  have hr := gram_merged_pair (N := N) (r := r) hne hz.le hw
  have hgap := pow_le_pow_left₀ (norm_nonneg _) (reciprocal_distance hz) (2*r^2)
  have hpow : 2*r^2+2*r*(N-(r+r)) = 2*r*(N-r) := by
    have h : N-r = r+(N-(r+r)) := by omega
    rw [h]; ring
  have he : ‖z‖^(2*r*(N-r)) = exp (2*log ‖z‖*r*(N-r:ℕ)) := by
    rw [show 2*log ‖z‖*r*(N-r:ℕ) = (2*r*(N-r):ℕ)*log ‖z‖ by push_cast; ring,
      exp_nat_mul,exp_log (zero_lt_one.trans hz)]
  apply hr.trans
  apply mul_le_mul_of_nonneg_right _ hc
  calc _ ≤ ((2*log ‖z‖)*‖z‖)^(2*r^2)*‖z‖^(2*r*(N-(r+r))) :=
             mul_le_mul_of_nonneg_right hgap (by positivity)
       _ = _ := by rw [mul_pow,mul_assoc,← pow_add,hpow,he]

end Dobrowolski
