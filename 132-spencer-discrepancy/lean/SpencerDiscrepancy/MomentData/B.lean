import SpencerDiscrepancy.MomentData.B.T00Neg
import SpencerDiscrepancy.MomentData.B.T00Pos
import SpencerDiscrepancy.MomentData.B.T01Neg
import SpencerDiscrepancy.MomentData.B.T01Pos
import SpencerDiscrepancy.MomentData.B.T02Neg
import SpencerDiscrepancy.MomentData.B.T02Pos
import SpencerDiscrepancy.MomentData.B.T03Neg
import SpencerDiscrepancy.MomentData.B.T03Pos
import SpencerDiscrepancy.MomentData.B.T04Neg
import SpencerDiscrepancy.MomentData.B.T04Pos
import SpencerDiscrepancy.MomentData.B.T05Neg
import SpencerDiscrepancy.MomentData.B.T05Pos
import SpencerDiscrepancy.MomentData.B.T06Neg
import SpencerDiscrepancy.MomentData.B.T06Pos
import SpencerDiscrepancy.MomentData.B.T07Neg
import SpencerDiscrepancy.MomentData.B.T07Pos
import SpencerDiscrepancy.MomentData.B.T08Neg
import SpencerDiscrepancy.MomentData.B.T08Pos
import SpencerDiscrepancy.MomentData.B.T09Neg
import SpencerDiscrepancy.MomentData.B.T09Pos
import SpencerDiscrepancy.MomentData.B.T10Neg
import SpencerDiscrepancy.MomentData.B.T10Pos
import SpencerDiscrepancy.MomentData.B.T11Neg
import SpencerDiscrepancy.MomentData.B.T11Pos
import SpencerDiscrepancy.MomentData.B.T12Neg
import SpencerDiscrepancy.MomentData.B.T12Pos
import SpencerDiscrepancy.MomentData.B.T13Neg
import SpencerDiscrepancy.MomentData.B.T13Pos
import SpencerDiscrepancy.MomentData.B.T14Neg
import SpencerDiscrepancy.MomentData.B.T14Pos
import SpencerDiscrepancy.MomentData.B.T15Neg
import SpencerDiscrepancy.MomentData.B.T15Pos
import SpencerDiscrepancy.MomentData.B.T16Neg
import SpencerDiscrepancy.MomentData.B.T16Pos
import SpencerDiscrepancy.MomentExtension

/-! All seventeen certified temperatures for branch B. -/

namespace SpencerDiscrepancy.MomentData.B

open SpencerDiscrepancy.Moments

noncomputable def temperatures : Fin 17 → ℝ := ![(1/50), (1/10), (1/5), (3/10), (2/5), (1/2), (13/20), (4/5), 1, (23/20), (5/4), (27/20), (29/20), (31/20), (33/20), (7/4), (19/10)]
noncomputable def costs : Fin 17 → ℝ := ![(629/100000), (3283/100000), (6877/100000), (1343/12500), (2979/20000), (3867/20000), (6639/25000), (1078/3125), (11589/25000), (56423/100000), (1597/2500), (7221/10000), (18057/20000), (4937/4000), (16501/10000), (21691/10000), (31923/10000)]

theorem mean_le (x : ℝ) (_ : 0 ≤ x) (hx : x ≤ 1) : num (1337/1000) x ≤ den (1337/1000) x := by
  let t := 1-x
  have ht : 0 ≤ t := sub_nonneg.mpr hx
  have he : den (1337/1000) x - num (1337/1000) x =
      t*((81865906289283/500000000000) + t*((10523942460717/250000000000)+t*(22992976289283/500000000000))) := by unfold den num t; ring
  rw [← sub_nonneg, he]
  positivity

theorem moments (i : Fin 17) {x v : ℝ} (hx : |x| ≤ 1) (hv : |v| ≤ 1) :
    moment (1337/1000) x (temperatures i*v) ≤ Real.exp (costs i*(1-x^2)) := by
  fin_cases i
  · apply unit_interval_moment _ _ _ (by norm_num) mean_le (by simpa only [neg_div] using T00Neg.bound) T00Pos.bound hx hv
  · apply unit_interval_moment _ _ _ (by norm_num) mean_le (by simpa only [neg_div] using T01Neg.bound) T01Pos.bound hx hv
  · apply unit_interval_moment _ _ _ (by norm_num) mean_le (by simpa only [neg_div] using T02Neg.bound) T02Pos.bound hx hv
  · apply unit_interval_moment _ _ _ (by norm_num) mean_le (by simpa only [neg_div] using T03Neg.bound) T03Pos.bound hx hv
  · apply unit_interval_moment _ _ _ (by norm_num) mean_le (by simpa only [neg_div] using T04Neg.bound) T04Pos.bound hx hv
  · apply unit_interval_moment _ _ _ (by norm_num) mean_le (by simpa only [neg_div] using T05Neg.bound) T05Pos.bound hx hv
  · apply unit_interval_moment _ _ _ (by norm_num) mean_le (by simpa only [neg_div] using T06Neg.bound) T06Pos.bound hx hv
  · apply unit_interval_moment _ _ _ (by norm_num) mean_le (by simpa only [neg_div] using T07Neg.bound) T07Pos.bound hx hv
  · apply unit_interval_moment _ _ _ (by norm_num) mean_le (by simpa only [neg_div] using T08Neg.bound) T08Pos.bound hx hv
  · apply unit_interval_moment _ _ _ (by norm_num) mean_le (by simpa only [neg_div] using T09Neg.bound) T09Pos.bound hx hv
  · apply unit_interval_moment _ _ _ (by norm_num) mean_le (by simpa only [neg_div] using T10Neg.bound) T10Pos.bound hx hv
  · apply unit_interval_moment _ _ _ (by norm_num) mean_le (by simpa only [neg_div] using T11Neg.bound) T11Pos.bound hx hv
  · apply unit_interval_moment _ _ _ (by norm_num) mean_le (by simpa only [neg_div] using T12Neg.bound) T12Pos.bound hx hv
  · apply unit_interval_moment _ _ _ (by norm_num) mean_le (by simpa only [neg_div] using T13Neg.bound) T13Pos.bound hx hv
  · apply unit_interval_moment _ _ _ (by norm_num) mean_le (by simpa only [neg_div] using T14Neg.bound) T14Pos.bound hx hv
  · apply unit_interval_moment _ _ _ (by norm_num) mean_le (by simpa only [neg_div] using T15Neg.bound) T15Pos.bound hx hv
  · apply unit_interval_moment _ _ _ (by norm_num) mean_le (by simpa only [neg_div] using T16Neg.bound) T16Pos.bound hx hv

end SpencerDiscrepancy.MomentData.B
