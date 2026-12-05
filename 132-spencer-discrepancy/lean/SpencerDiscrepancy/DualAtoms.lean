import SpencerDiscrepancy.CellLookup
import SpencerDiscrepancy.Conjugate
import SpencerDiscrepancy.Moments

/-! Closed scalar conjugate formulas used to check the heat majorant at rational endpoints. -/

namespace SpencerDiscrepancy.Profile

open Cells

theorem conjugate_at {p : Data} (hp : Valid p) {z v : ℝ} (hz : 0 < z) (he : derivative p z = v) :
    conjugate p hp v = regularizer p z-v*z := by
  subst v
  rw [conjugate,inverse_at hp hz]

theorem conjugate_cell {p : Data} (hp : Valid p) {k : Knot} {c : Step}
    (hm : InCell k c p.start p.steps) {v : ℝ}
    (hleft : 0 < (slope p k-v)/curv p c)
    (hright : coord p k + (slope p k-v)/curv p c ≤ coord p c.stop)
    (hz : 0 < coord p k) :
    conjugate p hp v = value p k-coord p k*v+(slope p k-v)^2/(2*curv p c) := by
  let t := (slope p k-v)/curv p c
  have hc := (joins hp (hm.checked hp.cells)).2.1
  obtain ⟨hF,hP⟩ := at_cell hp hm (lt_add_of_pos_right _ hleft) hright
  have he : derivative p (coord p k+t) = v := by
    rw [hP]
    dsimp [cellSlope,t]
    field_simp
    ring
  rw [conjugate_at hp (add_pos hz hleft) he,hF]
  dsimp [cellValue,t]
  field_simp
  ring

theorem conjugate_tail {p : Data} (hp : Valid p) {v : ℝ} (hv : 0 < v) (hv' : v < lastSlope p) :
    conjugate p hp v = U p*(lastSlope p)^2/v-budget p := by
  have hu := zero_lt_one.trans (hp.tail_gt_one.trans_le hp.tail_join)
  let t := lastSlope p/v
  have ht : 1 < t := (one_lt_div hv).mpr hv'
  have ht' : 1 < t^2 := by nlinarith [sq_nonneg (t-1)]
  have hz : U p < U p*t^2 := by nlinarith [mul_pos hu (sub_pos.mpr ht')]
  obtain ⟨hF,hP⟩ := tail_formulas hp hz
  have hroot : Real.sqrt (U p*t^2)=Real.sqrt (U p)*t := by
    rw [Real.sqrt_mul hu.le,Real.sqrt_sq (by linarith)]
  have he : derivative p (U p*t^2) = v := by
    rw [hP,sqrtSlope,hroot]
    dsimp [t]
    have hs := Real.sqrt_pos.mpr hu
    field_simp [hp.last_slope_pos.ne']
  rw [conjugate_at hp (hu.trans hz) he,hF,sqrtValue,hroot]
  dsimp [t]
  field_simp
  linear_combination 2*(lastSlope p)^2*(Real.sq_sqrt hu.le)

theorem conjugate_log {p : Data} (hp : Valid p) {v : ℝ} (hv : p.T+1/V p ≤ v) :
    conjugate p hp v = (a p/V p)*Real.exp (-V p*(v-(p.T+1/V p))) := by
  let t := V p*(v-(p.T+1/V p))
  let z := a p/Real.exp t
  have ht : 0 ≤ t := mul_nonneg hp.cap_pos.le (sub_nonneg.mpr hv)
  have hz : 0 < z := div_pos hp.prefix_pos (Real.exp_pos _)
  have hza : z ≤ a p := div_le_self hp.prefix_pos.le (Real.one_le_exp ht)
  have hlog : Real.log (a p/z) = t := by
    rw [show a p/z = Real.exp t by dsimp [z]; field_simp [hp.prefix_pos.ne'],Real.log_exp]
  have hquot : t / V p = v-(p.T+1/V p) := mul_div_cancel_left₀ _ hp.cap_pos.ne'
  have he : derivative p z = v := by
    rw [derivative,ite_eq_left hza,logSlope,hlog,hquot]; ring
  rw [conjugate_at hp hz he,regularizer,ite_eq_left hza,logValue,hlog,hquot]
  rw [neg_mul,Real.exp_neg]
  change z * _ - v*z = (a p/V p)*(Real.exp t)⁻¹
  dsimp [z]
  ring

theorem conjugate_log_upper {p : Data} (hp : Valid p) {v : ℝ} (hv : p.T+1/V p ≤ v) :
    conjugate p hp v ≤ a p / (V p * Moments.expPoly 8 (V p*(v-(p.T+1/V p)))) := by
  let t := V p*(v-(p.T+1/V p))
  have ht : 0 ≤ t := mul_nonneg hp.cap_pos.le (sub_nonneg.mpr hv)
  have hpoly : 0 < Moments.expPoly 8 t := by
    unfold Moments.expPoly
    apply Finset.sum_pos'
    · intro i _; positivity
    · exact ⟨0, by decide, by norm_num⟩
  have he := Real.sum_le_exp_of_nonneg ht 9
  change Moments.expPoly 8 t ≤ Real.exp t at he
  rw [conjugate_log hp hv,neg_mul,Real.exp_neg]
  change (a p/V p)*(Real.exp t)⁻¹ ≤ a p/(V p*Moments.expPoly 8 t)
  rw [← div_eq_mul_inv,div_div]
  exact div_le_div_of_nonneg_left hp.prefix_pos.le (mul_pos hp.cap_pos hpoly)
    (mul_le_mul_of_nonneg_left he hp.cap_pos.le)

end SpencerDiscrepancy.Profile
