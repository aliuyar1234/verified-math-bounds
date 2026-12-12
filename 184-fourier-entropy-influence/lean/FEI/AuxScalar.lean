module

public import FEI.Auxiliary
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! A closed certificate for the auxiliary two-coefficient comparison. -/
@[expose] public section
noncomputable section
namespace FEI
open Real Set

private theorem kappa_local {z : ℝ} (hz : 2/5 ≤ z) :
    κ z ≤ (z+1/6)/(z*(2*z+1)) := by
  let y := 1/(1+2*z)
  have hp : 0 < z := by linarith
  have hl : 0 < y := by unfold y; positivity
  have hu : y ≤ 5/9 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hlt : y < 1 := by linarith
  have he : (1+y)/(1-y) = 1+1/z := by
    rw [div_eq_iff (sub_pos.mpr hlt).ne']
    unfold y
    field_simp
    ring
  have H := log_div_le_sum_range_add hl.le hlt 4
  rw [he] at H
  norm_num [Finset.sum_range_succ] at H
  have hpos : 0 < 1 - y^2 := by nlinarith
  have hbound : y^2 ≤ 1/3 := by nlinarith
  have hbr : 0 ≤ 1/3 - 1/5 + (1/5-1/7)*y^2 - (1-1/7)*y^4 := by
    nlinarith [pow_le_pow_left₀ (sq_nonneg y) hbound 2]
  have h : (1/2:ℝ) * log (1+1/z) ≤ y + y^3/(3*(1-y^2)) := by
    rw [one_div z]
    apply H.trans
    field_simp
    linarith only [mul_nonneg (show 0 ≤ y^4 by positivity) hbr]
  have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(1+z) by positivity)
  have heq : 2*(1+z)*(y+y^3/(3*(1-y^2))) - 1 = (z+1/6)/(z*(2*z+1)) := by
    unfold y
    have Hn : (1+2*z)^2 - 1 ≠ 0 := by nlinarith
    rw [div_pow,one_pow,div_pow,one_pow,show 1 - 1/(1+2*z)^2 = ((1+2*z)^2-1)/(1+2*z)^2 by
      field_simp]
    field_simp
    ring
  unfold κ
  linarith only [heq,ht]

private theorem kappa_aux {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1) :
    κ (2/5+(x+x^2)/2) ≤ 4/5 - 9*x/20 := by
  let z := 2/5+(x+x^2)/2
  have h₀ : 2/5 ≤ z := by unfold z; linarith [sq_nonneg x]
  have h₁ : 0 < z := by linarith
  apply (kappa_local h₀).trans
  rw [div_le_iff₀ (by positivity)]
  have he : (4/5-9*x/20)*(z*(2*z+1))-(z+1/6) =
      7/750 + 27/125*x + 7/100*x^2 + 1/100*x^2*(1-x) +
      1/20*x^2*(1-x^2) + 9/40*x^2*(1-x^3) := by unfold z; ring
  have hp : 0 ≤ 1-x := sub_nonneg.mpr hu
  have hq : 0 ≤ 1-x^2 := sub_nonneg.mpr (pow_le_one₀ hl hu)
  have hr : 0 ≤ 1-x^3 := sub_nonneg.mpr (pow_le_one₀ hl hu)
  rw [← sub_nonneg,he]
  positivity

theorem charge_line {z c : ℝ} (hz : 0 < z) (hc : 0 < c) :
    charge z ≤ log (1+c) + z * log (1+1/c) := by
  have hz' : 0 < 1+z := by positivity
  have hc' : 0 < 1+c := by positivity
  have hx := log_le_sub_one_of_pos (div_pos hz' hc')
  have hy := log_le_sub_one_of_pos (show 0 < ((1+z)/z)/((1+c)/c) by positivity)
  rw [log_div hz'.ne' hc'.ne'] at hx
  rw [log_div (by positivity) (by positivity)] at hy
  have he : ((1+z)/(1+c)-1) + z*(((1+z)/z)/((1+c)/c)-1) = 0 := by field_simp; ring
  unfold charge κ
  rw [show 1+1/z = (1+z)/z by field_simp; ring,show 1+1/c = (1+c)/c by field_simp; ring]
  rw [log_div hz'.ne' hz.ne'] at hy ⊢
  linarith only [hx,mul_le_mul_of_nonneg_left hy hz.le,he]

theorem log_three_hi : log 3 ≤ 1.099 := by
  have H := log_div_le_sum_range_add (show (0:ℝ) ≤ 1/5 by norm_num) (by norm_num) 3
  rw [show ((1:ℝ)+1/5)/(1-1/5) = 3/2 by norm_num,log_div (by norm_num) (by norm_num)] at H
  norm_num [Finset.sum_range_succ] at H
  linarith [log_two_lt_d9]

private theorem log_difference : 2.282 ≤ log (480/11) - log (40/9) := by
  have H := sum_range_le_log_div (show (0:ℝ) ≤ 5/49 by norm_num) (by norm_num) 1
  rw [show ((1:ℝ)+5/49)/(1-5/49) = 27/22 by norm_num] at H
  norm_num at H
  rw [← log_div (by norm_num) (by norm_num),
    show (480/11:ℝ)/(40/9) = 2^3*(27/22) by norm_num, log_mul (by norm_num) (by norm_num),log_pow]
  push_cast
  linarith [log_two_gt_d9]

theorem drift_chord {t : ℝ} (ht : t ∈ interiorTime) :
    drift t ≤ 2 + 2/9*(1-timeFrac t) := by
  have hl : 0 ≤ timeFrac t := div_nonneg ht.1.le log2pos.le
  have hu : timeFrac t ≤ 1 := (div_le_one log2pos).mpr ht.2
  have he := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (-log 2))
    (sub_nonneg.mpr hu) hl (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,mul_neg,exp_zero,exp_neg,exp_log (by norm_num : (0:ℝ)<2),
    show timeFrac t * log 2 = t from div_mul_cancel₀ _ log2pos.ne'] at he
  rw [drift,exp_neg]
  linarith

private theorem charge_aux {t : ℝ} (ht : t ∈ interiorTime) :
    charge (auxA t) + drift t + auxV t - auxD t ≤ 4/5 - 9*timeFrac t/20 := by
  let x := timeFrac t
  have hl : 0 ≤ x := div_nonneg ht.1.le log2pos.le
  have hu : x ≤ 1 := (div_le_one log2pos).mpr ht.2
  have hz : 0 < auxA t := by unfold auxA; dsimp; change 0 < 2/5+(x+x^2)/2; positivity
  have he : auxA t = 2/5+(x+x^2)/2 := rfl
  have hB : drift t ≤ 2+2/9*(1-x) := drift_chord ht
  have hdiff : 2.282 + 0.693*((2*x+(2*x-x^2)/9)-(4*x/5-9*x^2/40)) ≤ auxD t - auxV t := by
    have hh : 0 ≤ (2*x+(2*x-x^2)/9)-(4*x/5-9*x^2/40) := by nlinarith
    have hx := mul_le_mul_of_nonneg_right (show 0.693 ≤ log 2 by linarith [log_two_gt_d9]) hh
    change _ ≤ (log (480/11)+log 2*(2*x+(2*x-x^2)/9)) -
      (log (40/9)+log 2*(4*x/5-9*x^2/40))
    linarith only [hx,log_difference]
  change _ ≤ 4/5 - 9*x/20
  rcases le_total x (2/5) with h|h
  · have H := charge_line hz (show (0:ℝ) < 1/2 by norm_num)
    rw [show (1:ℝ)+1/2 = 3/2 by norm_num,log_div (by norm_num) (by norm_num),
      show (1:ℝ)+1/(1/2) = 3 by norm_num] at H
    have H' := mul_le_mul_of_nonneg_left log_three_hi hz.le
    rw [he] at H H' ⊢
    linarith only [hB,hdiff,H,H',log_two_gt_d9,log_three_hi,hl,
      mul_nonneg hl (sub_nonneg.mpr h)]
  · have H := charge_line hz (show (0:ℝ) < 1 by norm_num)
    rw [show (1:ℝ)+1 = 2 by norm_num,show (1:ℝ)+1/1 = 2 by norm_num] at H
    have H' := mul_le_mul_of_nonneg_left log_two_lt_d9.le hz.le
    rw [he] at H H' ⊢
    linarith only [hB,hdiff,H,H',log_two_lt_d9,h,hu,
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)]

private theorem aux_derivs (t : ℝ) :
    HasDerivAt auxD (2+2/9*(1-timeFrac t)) t ∧
    HasDerivAt auxV (4/5-9*timeFrac t/20) t := by
  have hx : HasDerivAt timeFrac (1/log 2) t := (hasDerivAt_id' t).div_const _
  have hx₂ := hx.pow 2
  have hp := log2pos
  constructor
  · have he := (((hx.const_mul 2).add (((hx.const_mul 2).sub hx₂).div_const 9)).const_mul
      (log 2)).const_add (log (480/11))
    convert he using 1
    · rfl
    norm_num
    field_simp
  · have he := ((((hx.const_mul 4).div_const 5).sub
      ((hx₂.const_mul 9).div_const 40)).const_mul (log 2)).const_add (log (40/9))
    convert he using 1
    · rfl
    norm_num
    field_simp
    ring

theorem auxiliary_row : AuxRow auxD auxV auxA := by
  refine ⟨fun t _ => (aux_derivs t).1.continuousAt.continuousWithinAt,
    fun t _ => (aux_derivs t).2.continuousAt.continuousWithinAt,?_,?_⟩
  · intro t ht
    have hl : 0 ≤ timeFrac t := div_nonneg ht.1.le log2pos.le
    unfold auxA
    dsimp
    positivity
  · intro t ht
    have hl : 0 ≤ timeFrac t := div_nonneg ht.1.le log2pos.le
    have hu : timeFrac t ≤ 1 := (div_le_one log2pos).mpr ht.2
    refine ⟨_,_,(aux_derivs t).1.hasDerivWithinAt,(aux_derivs t).2.hasDerivWithinAt,
      drift_chord ht,?_⟩
    rw [add_max]
    apply max_le
    · have h := charge_aux ht
      unfold charge at h
      linarith only [h]
    · rw [add_zero]; exact kappa_aux hl hu

end FEI
