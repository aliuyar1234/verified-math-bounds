module

public import FEI.Transport

/-! The general comparison row. The rational polynomial certificate
uses a quadratic minorant for the exponential and works on the full
time interval. -/
@[expose] public section
noncomputable section
namespace FEI
open Finset Cube Real Set
open scoped Classical
variable {a : Cube}

def timeFrac (t : ℝ) := t / log 2
def generalK (C t : ℝ) :=
  let x := timeFrac t
  (C + 17*x/8 + x*(1-x)*(3/20-x/25))*log 2
def generalGamma (t : ℝ) := 1/((46/25 + 5*timeFrac t/2)^2-1)

theorem log2pos : 0 < log 2 := log_pos (by norm_num)

private theorem kappa_five : κ 5 ≤ 1/10 := by
  have H := abs_log_sub_add_sum_range_le (by norm_num : |(1/6:ℝ)| < 1) 4
  rw [show (1:ℝ)-1/6 = (1+1/5)⁻¹ by norm_num,log_inv] at H
  norm_num [Finset.sum_range_succ] at H
  unfold κ
  linarith [(abs_le.mp H).1]

private theorem charge_five : charge 5 ≤ 2.8 := by
  have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/4)
  rw [log_div (by norm_num) (by norm_num),log_four] at hh
  unfold charge
  linarith [log_two_lt_d9,kappa_five]

private def K' (x : ℝ) := 2.275 - 0.38*x + 0.12*x^2
private def E (x : ℝ) := 1 + 0.693*x + (0.693*x)^2/2
private def Z (x : ℝ) := (46/25 + 5*x/2)^2-1

private theorem k_deriv (C t : ℝ) :
    HasDerivAt (generalK C) (K' (timeFrac t)) t := by
  have hu : HasDerivAt timeFrac (1/log 2) t := (hasDerivAt_id' t).div_const _
  have he := ((((hu.const_mul 17).div_const 8).const_add C).add
    ((hu.mul (hu.const_sub 1)).mul ((hu.div_const 25).const_sub (3/20)))).mul_const (log 2)
  convert he using 1
  · rfl
  simp only [Pi.mul_apply]
  unfold K'
  have := log2pos
  field_simp
  ring

set_option maxHeartbeats 600000 in
private theorem polynomial_row {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1) :
    0 ≤ (K' x - 16/9)*E x*Z x - 4/9*Z x - 1/10*E x := by
  have hh : 0 ≤ 1-x := sub_nonneg.mpr hu
  have he : (K' x - 16/9)*E x*Z x - 4/9*Z x - 1/10*E x =
    (1943/75000) * (1-x)^6 * x^0 +
    (109616777/225000000) * (1-x)^5 * x^1 +
    (886564986061/450000000000) * (1-x)^4 * x^2 +
    (1149698654969/375000000000) * (1-x)^3 * x^3 +
    (15341961759599/9000000000000) * (1-x)^2 * x^4 +
    (23738969081/900000000000) * (1-x)^1 * x^5 +
    (176415794749/3000000000000) * (1-x)^0 * x^6 := by unfold K' E Z; ring
  rw [he]
  positivity

private theorem general_step {t : ℝ} (ht : t ∈ interiorTime) :
    drift t + κ 5 * generalGamma t ≤ K' (timeFrac t) := by
  let x := timeFrac t
  have hl : 0 ≤ x := div_nonneg ht.1.le log2pos.le
  have hu : x ≤ 1 := (div_le_one log2pos).mpr ht.2
  have he : 0 < E x := by unfold E; positivity
  have hz : 0 < Z x := by unfold Z; nlinarith
  have he' : E x ≤ exp t := by
    have hh : x*log 2 = t := div_mul_cancel₀ _ log2pos.ne'
    have hm : 0.693*x ≤ t := by
      linarith only [hh,mul_le_mul_of_nonneg_right (show 0.693 ≤ log 2 by linarith [log_two_gt_d9]) hl]
    exact (quadratic_le_exp_of_nonneg (by positivity : 0 ≤ 0.693*x)).trans (exp_le_exp.mpr hm)
  have he'' : exp (-t) ≤ 1/E x := by
    rw [exp_neg,one_div]
    simpa only [one_div] using one_div_le_one_div_of_le he he'
  have hk := mul_le_mul_of_nonneg_right kappa_five (show 0 ≤ 1/Z x by positivity)
  have hnum : 16/9 + 4/9*(1/E x) + 1/10*(1/Z x) ≤ K' x := by
    apply le_of_mul_le_mul_right _ (mul_pos he hz)
    have h := polynomial_row hl hu
    field_simp
    linarith only [h]
  change drift t + κ 5 * (1/Z x) ≤ K' x
  unfold drift
  linarith only [hnum,he'',hk]

theorem general_row {C : ℝ} (hc : 15/2 ≤ C) :
    ScalarRow (generalK C) generalGamma (fun _ => 5) (fun _ => 0) := by
  refine ⟨fun t _ => (k_deriv C t).continuousAt.continuousWithinAt,
    fun _ _ => by norm_num,fun _ _ => le_rfl,?_⟩
  intro t ht
  refine ⟨_,(k_deriv C t).hasDerivWithinAt,?_⟩
  have hl : 0 ≤ timeFrac t := div_nonneg ht.1.le log2pos.le
  have hu : timeFrac t ≤ 1 := (div_le_one log2pos).mpr ht.2
  have hk : 5.19 ≤ generalK C t := by
    have hp : 0 ≤ timeFrac t * (1-timeFrac t) * (3/20-timeFrac t/25) :=
      mul_nonneg (mul_nonneg hl (sub_nonneg.mpr hu)) (by linarith)
    unfold generalK
    dsimp
    apply le_trans _ (mul_le_mul_of_nonneg_right (show (15/2:ℝ) ≤
      C + 17*timeFrac t/8 + timeFrac t*(1-timeFrac t)*(3/20-timeFrac t/25) by linarith)
      log2pos.le)
    linarith [log_two_gt_d9]
  have hm : K' (timeFrac t) ≤ 2.275 := by unfold K'; nlinarith
  dsimp only
  rw [zero_mul,max_eq_left (by linarith [general_step ht,charge_five]),add_zero]
  exact general_step ht

theorem transfer_of_motion {p : ℝ → Law a} {f : Fn a} {C : ℝ}
    (hf : Boolean f) (hfair : FairRestrictions C f) (hm : Motion p f)
    (hp : Pivot p f (generalK (max C (15/2))) generalGamma) :
    Hplus (p (log 2)) f ≤ (max C (15/2) + 17/8) * Delta (p (log 2)) f := by
  let c := max C (15/2)
  have h₀ (r : Pins a) : Fpath p f r 0 ≤ generalK c 0 * Dpath p f r 0 := by
    rw [Fpath,nats,Dpath,hm.start]
    have hi := (hfair r).trans (mul_le_mul_of_nonneg_right (le_max_left C (15/2))
      (delta_nonneg (fair a) (hf.restrict r)))
    have hh : generalK c 0 = c * log 2 := by simp [generalK,timeFrac]
    rw [hh,mul_right_comm]
    exact mul_le_mul_of_nonneg_right hi log2pos.le
  have H := compare_row hf hm (general_row (le_max_right C (15/2))) hp h₀
    (fun r t _ _ _ => by rw [zero_mul]; exact (weight_bounds (p t) (hf.restrict r)).2.1)
    (noPins a) (log 2) ⟨log2pos.le,le_rfl⟩
  rw [Fpath,nats,Dpath,restrict_none,generalK,timeFrac,div_self log2pos.ne'] at H
  apply le_of_mul_le_mul_right _ log2pos
  linarith only [H]

end FEI
