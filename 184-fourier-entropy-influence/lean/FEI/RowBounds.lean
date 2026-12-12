module

public import FEI.RegularPoly
public import FEI.AuxScalar

@[expose] public section
noncomputable section
namespace FEI.Row
open Real

private theorem log_five : log 5 ≤ 1.61 := by
  have H := log_div_le_sum_range_add (show (0:ℝ) ≤ 1/9 by norm_num) (by norm_num) 2
  rw [show ((1:ℝ)+1/9)/(1-1/9) = 5/4 by norm_num,log_div (by norm_num) (by norm_num),log_four] at H
  norm_num [Finset.sum_range_succ] at H
  linarith [log_two_lt_d9]

theorem half : κ (1/2) ≤ 0.649 ∧ charge (1/2) ≤ 0.956 := by
  unfold charge κ
  rw [show (1:ℝ)+1/(1/2) = 3 by norm_num,one_div,log_inv]
  constructor <;> linarith [log_two_gt_d9,log_three_hi]

theorem quarter : κ (1/4) ≤ 1.013 ∧ charge (1/4) ≤ 0.628 := by
  unfold charge κ
  rw [show (1:ℝ)+1/(1/4) = 5 by norm_num,one_div,log_inv,log_four]
  constructor <;> linarith [log_two_gt_d9,log_five]

private theorem log_a : log (480/11) ≤ 3.776 := by
  have H := log_div_le_sum_range_add (show (0:ℝ) ≤ 2/13 by norm_num) (by norm_num) 3
  rw [show ((1:ℝ)+2/13)/(1-2/13) = 15/11 by norm_num] at H
  norm_num [Finset.sum_range_succ] at H
  rw [show (480/11:ℝ) = 2^5*(15/11) by norm_num, log_mul (by norm_num) (by norm_num),log_pow]
  push_cast
  linarith [log_two_lt_d9]

private theorem log_b : log (40/9) ≤ 1.492 := by
  have H := log_div_le_sum_range_add (show (0:ℝ) ≤ 1/19 by norm_num) (by norm_num) 2
  rw [show ((1:ℝ)+1/19)/(1-1/19) = 10/9 by norm_num] at H
  norm_num [Finset.sum_range_succ] at H
  rw [show (40/9:ℝ) = 4*(10/9) by norm_num, log_mul (by norm_num) (by norm_num),log_four]
  linarith [log_two_lt_d9]

theorem boxes {t : ℝ} (ht : t ∈ interiorTime) :
    2 ≤ Z (timeFrac t) ∧ 5.19 ≤ k (timeFrac t) ∧
    k (timeFrac t) ≤ regularK t ∧ auxD t ≤ a (timeFrac t) ∧
    auxV t ≤ b (timeFrac t) ∧ B (timeFrac t) ≤ 2.223 ∧ 1.1 ≤ K (timeFrac t) := by
  let x := timeFrac t
  have hl : 0 ≤ x := div_nonneg ht.1.le log2pos.le
  have hu : x ≤ 1 := (div_le_one log2pos).mpr ht.2
  have hm : 0 ≤ 1-(1-x)^5 := sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
  have hk : 15/2 ≤ 15/2+11*x/10+3/20*(1-(1-x)^5) := by linarith
  have he : log 2 ≤ 0.69315 := by linarith [log_two_lt_d9]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · have h : 46/25 ≤ 46/25 + 2*x-x^2+x^3/2 := by nlinarith [show 0 ≤ x^3 by positivity]
    change 2 ≤ Z x
    unfold Z
    nlinarith
  · change 5.19 ≤ k x
    unfold k
    linarith
  · exact mul_le_mul_of_nonneg_left (show 0.69314 ≤ log 2 by linarith [log_two_gt_d9])
      (le_trans (by norm_num) hk)
  · exact add_le_add log_a (mul_le_mul_of_nonneg_right he
      (show 0 ≤ 2*x+(2*x-x^2)/9 by nlinarith))
  · exact add_le_add log_b (mul_le_mul_of_nonneg_right he
      (show 0 ≤ 4*x/5-9*x^2/40 by nlinarith))
  · change B x ≤ _
    unfold B
    linarith
  · change _ ≤ K x
    unfold K
    linarith [show 0 ≤ (1-x)^4 by positivity]

end FEI.Row
