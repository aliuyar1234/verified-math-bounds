import SpencerDiscrepancy.MomentData.A.T00Neg
import SpencerDiscrepancy.MomentData.A.T00Pos
import SpencerDiscrepancy.MomentData.A.T01Neg
import SpencerDiscrepancy.MomentData.A.T01Pos
import SpencerDiscrepancy.MomentData.A.T02Neg
import SpencerDiscrepancy.MomentData.A.T02Pos
import SpencerDiscrepancy.MomentData.A.T03Neg
import SpencerDiscrepancy.MomentData.A.T03Pos
import SpencerDiscrepancy.MomentData.A.T04Neg
import SpencerDiscrepancy.MomentData.A.T04Pos
import SpencerDiscrepancy.MomentData.A.T05Neg
import SpencerDiscrepancy.MomentData.A.T05Pos
import SpencerDiscrepancy.MomentData.A.T06Neg
import SpencerDiscrepancy.MomentData.A.T06Pos
import SpencerDiscrepancy.MomentData.A.T07Neg
import SpencerDiscrepancy.MomentData.A.T07Pos
import SpencerDiscrepancy.MomentData.A.T08Neg
import SpencerDiscrepancy.MomentData.A.T08Pos
import SpencerDiscrepancy.MomentData.A.T09Neg
import SpencerDiscrepancy.MomentData.A.T09Pos
import SpencerDiscrepancy.MomentData.A.T10Neg
import SpencerDiscrepancy.MomentData.A.T10Pos
import SpencerDiscrepancy.MomentData.A.T11Neg
import SpencerDiscrepancy.MomentData.A.T11Pos
import SpencerDiscrepancy.MomentData.A.T12Neg
import SpencerDiscrepancy.MomentData.A.T12Pos
import SpencerDiscrepancy.MomentData.A.T13Neg
import SpencerDiscrepancy.MomentData.A.T13Pos
import SpencerDiscrepancy.MomentData.A.T14Neg
import SpencerDiscrepancy.MomentData.A.T14Pos
import SpencerDiscrepancy.MomentData.A.T15Neg
import SpencerDiscrepancy.MomentData.A.T15Pos
import SpencerDiscrepancy.MomentData.A.T16Neg
import SpencerDiscrepancy.MomentData.A.T16Pos
import SpencerDiscrepancy.MomentExtension

/-! All seventeen certified temperatures for branch A. -/

namespace SpencerDiscrepancy.MomentData.A

open SpencerDiscrepancy.Moments

noncomputable def temperatures : Fin 17 → ℝ := ![(1/50), (1/10), (1/5), (3/10), (2/5), (1/2), (13/20), (4/5), 1, (23/20), (5/4), (27/20), (29/20), (31/20), (33/20), (7/4), (19/10)]
noncomputable def costs : Fin 17 → ℝ := ![(69/10000), (1783/50000), (741/10000), (1441/12500), (15917/100000), (10289/50000), (14043/50000), (36239/100000), (9639/20000), (58087/100000), (65203/100000), (2913/4000), (10137/12500), (45191/50000), (12431/10000), (33371/20000), (50223/20000)]

theorem mean_le (x : ℝ) (_ : 0 ≤ x) (hx : x ≤ 1) : num (1491/1000) x ≤ den (1491/1000) x := by
  let t := 1-x
  have ht : 0 ≤ t := sub_nonneg.mpr hx
  have he : den (1491/1000) x - num (1491/1000) x =
      t*((77306944897683/500000000000) + t*((10183393852317/250000000000)+t*(31499374897683/500000000000))) := by unfold den num t; ring
  rw [← sub_nonneg, he]
  positivity

theorem moments (i : Fin 17) {x v : ℝ} (hx : |x| ≤ 1) (hv : |v| ≤ 1) :
    moment (1491/1000) x (temperatures i*v) ≤ Real.exp (costs i*(1-x^2)) := by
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

end SpencerDiscrepancy.MomentData.A
