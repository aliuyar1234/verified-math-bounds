import DiffBases.ConvolutionCharge
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open Real Set MeasureTheory

namespace DiffBases

private theorem window_off {r z : ℝ} (hr : 0 < r) (hz : r ≤ |z|) : window r z = 0 := by
  have H := pow_le_pow_left₀ hr.le hz 2
  rw [sq_abs] at H
  exact max_eq_left (sub_nonpos.mpr ((one_le_div (sq_pos_of_pos hr)).mpr H))

theorem ordinary_window_integral {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    Integrable (window r) ∧ (∫ x, window r x) = 4*r/3 := by
  let I := Icc (-1:ℝ) 1
  have hzero (x : ℝ) (hx : x ∉ I) : window r x=0 :=
    window_off hr (hr1.trans (le_of_not_ge (fun h ↦ hx (abs_le.mp h))))
  have he : I.indicator (window r) = window r := by
    funext x; by_cases h : x ∈ I <;> simp [h,hzero]
  have hI : IntegrableOn (window r) I volume := (show Continuous (window r) by unfold window; fun_prop).integrableOn_Icc
  have H := baseline_window_integral (L:=4) hr hr1 (by linarith)
  rw [setIntegral_congr_fun measurableSet_Icc (fun z hz ↦ baseline_window_unfold hr
    (by linarith : 1+r ≤ 4) (abs_le.mpr hz))] at H
  exact ⟨he ▸ hI.integrable_indicator measurableSet_Icc,(setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm.trans H⟩

private theorem centered_base {L r c : ℝ} (z : ℝ) : circleWindow L r (c:AddCircle L) z =
    circleWindow L r 0 (z-c) := by
  unfold circleWindow
  rw [zero_sub,norm_neg,AddCircle.coe_sub,norm_sub_rev]

private theorem circle_periodic (L r : ℝ) : Function.Periodic (circleWindow L r 0) L := by
  intro x
  simp [circleWindow]

theorem period_window_integral {L r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hL : r ≤ L/2) (c : ℝ) :
    (∫ x in c..(c+L), circleWindow L r 0 x) = 4*r/3 := by
  have hp : 0 < L := by linarith
  have H := (circle_periodic L r).intervalIntegral_add_eq c (-L/2)
  rw [show -L/2+L = L/2 by ring,intervalIntegral.integral_of_le (by linarith : -L/2 ≤ L/2),
    ← integral_Icc_eq_integral_Ioc] at H
  rw [setIntegral_congr_fun measurableSet_Icc (fun x hx ↦ baseline_window_unfold hr
    (by linarith : L/2+r ≤ L) (abs_le.mpr ⟨by linarith [hx.1],hx.2⟩))] at H
  apply H.trans
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ window_off hr (hL.trans (by
    by_contra! h
    exact hx ⟨by linarith [(abs_le.mp h.le).1],(abs_le.mp h.le).2⟩)))]
  exact (ordinary_window_integral hr hr1).2

/-- An interval of baseline length two contributes at most one full window
per covering period. The short and doubled circles use two and one respectively. -/
theorem baseline_copies {L r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hL : r ≤ L/2)
    (n : ℕ) (hn : 2 ≤ (n:ℝ)*L) (c : AddCircle L) :
    (∫ x in Icc (-1:ℝ) 1, circleWindow L r c x) ≤ n*(4*r/3) := by
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective c
  let W := circleWindow L r 0
  have hW := translated_circleWindow_continuous L r 0
  rw [setIntegral_congr_fun measurableSet_Icc (fun z _ ↦ centered_base (L:=L) (r:=r) (c:=y) z),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    intervalIntegral.integral_comp_sub_right]
  let a := -1-y
  have H : (∫ x in a..(1-y), W x) ≤ ∫ x in a..(a+(n:ℝ)*L), W x :=
    intervalIntegral.integral_mono_interval le_rfl (by dsimp [a]; linarith) (by dsimp [a]; linarith)
      (Filter.Eventually.of_forall (fun _ ↦ le_max_left _ _)) (hW.intervalIntegrable _ _)
  have he := (circle_periodic L r).intervalIntegral_add_zsmul_eq (n:ℤ) a (fun x y ↦ hW.intervalIntegrable x y)
  simp only [zsmul_eq_mul,Int.cast_natCast,period_window_integral hr hr1 hL] at he
  exact H.trans_eq he

/-- A translate distant from the overlap sees only the ordinary line copy. -/
theorem baseline_one_outside_overlap {L r c : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hc : |c| ≤ L-1-r) :
    (∫ x in Icc (-1:ℝ) 1, circleWindow L r (c:AddCircle L) x) ≤ 4*r/3 := by
  have H (z : ℝ) (hz : z ∈ Icc (-1:ℝ) 1) : circleWindow L r (c:AddCircle L) z = window r (z-c) := by
    rw [centered_base]
    exact baseline_window_unfold hr (by linarith : (1+|c|)+r ≤ L)
      ((abs_sub _ _).trans (add_le_add (abs_le.mpr hz) le_rfl))
  rw [setIntegral_congr_fun measurableSet_Icc H,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_of_le (by linarith : -1-c ≤ 1-c)]
  obtain ⟨hi,he⟩ := ordinary_window_integral hr hr1
  exact (setIntegral_le_integral hi (Filter.Eventually.of_forall (fun _ ↦ le_max_left _ _))).trans_eq he

end DiffBases
