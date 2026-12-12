module

public import FEI.BudgetBound
public import FEI.R10Base
public import FEI.GapCheck
public import FEI.GapGrid

/-! Conditional gap costs at a fixed suffix. The first two lengths use
the exact logarithms. For all other lengths we use the rational envelope,
including its analytic tail. -/
@[expose] public section
noncomputable section
namespace FEI
open Finset Real Set

namespace Gap

private theorem point_sound {rs : List Cell} {k w e : ℕ} (h : pointOK rs k w e = true) :
    activation ((w:ℝ)/1000) + (budget k w 1 rs:ℝ) / 1000000000000000000000 ≤ log 12 := by
  rw [pointOK,Bool.and_eq_true,Nat.ble_eq] at h
  have hn := (Nat.cast_le (α := ℝ)).mpr h.2
  push_cast at hn
  have hlog : log 12 = 2*log 2 + log 3 := by
    rw [← log_four,← log_mul (by norm_num) (by norm_num)]
    norm_num
  linarith only [hn,actCheck_sound h.1,hlog,log_two_gt_d9,log_three_gt_d9]

private theorem interpolation {x : ℝ} {rs : List Cell} {v e : ℕ} {ls : List (ℕ × ℕ)}
    (hg : gridOK rs v e ls = true) (hx : (v:ℝ)/1000 ≤ x) :
    ∃ (k v w : ℕ) (a b : ℝ), 0 ≤ a ∧ 0 ≤ b ∧ a+b = 1 ∧
      (k ≠ 0 → x ≤ mix a b v w / 1000) ∧
      activation x + mix a b (budget k v 1 rs) (budget k w 1 rs) / 1000000000000000000000 ≤
        log 12 := by
  induction ls generalizing v e with
  | nil =>
    rw [gridOK] at hg
    refine ⟨0,v,v,1,0,zero_le_one,le_rfl,by norm_num,fun h => (h rfl).elim,?_⟩
    simp only [mix,one_mul,zero_mul,add_zero]
    have hn : (v:ℝ)/1000 ∈ Ici (0:ℝ) := by change 0 ≤ _; positivity
    exact (add_le_add (activation_anti hn (le_trans hn hx) hx) le_rfl).trans (point_sound hg)
  | cons p rest ih =>
    obtain ⟨w,f⟩ := p
    rw [gridOK,Bool.and_eq_true,Bool.and_eq_true] at hg
    rcases le_or_gt ((w:ℝ)/1000) x with h|h
    · exact ih hg.2 h
    let l := (v:ℝ)/1000
    let r := (w:ℝ)/1000
    have hr : 0 < r-l := sub_pos.mpr (lt_of_le_of_lt hx h)
    let b := (x-l)/(r-l)
    let a := 1-b
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hx) hr.le
    have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_one hr).mpr (sub_le_sub h.le le_rfl))
    have hs : a+b = 1 := sub_add_cancel _ _
    have he : a*l + b*r = x := by
      have hh : b * (r-l) = x-l := div_mul_cancel₀ _ hr.ne'
      unfold a
      linarith only [hh]
    refine ⟨v+w,v,w,a,b,ha,hb,hs,fun _ => ?_,?_⟩
    · unfold mix
      unfold l r at he
      linarith only [he]
    have hc := activation_convex.2 (show l ∈ Ici (0:ℝ) from by
      change 0 ≤ l; unfold l; positivity) (show r ∈ Ici (0:ℝ) from by
      change 0 ≤ r; unfold r; positivity) ha hb hs
    simp only [smul_eq_mul,he] at hc
    have h₁ := mul_le_mul_of_nonneg_left (point_sound hg.1.1) ha
    have h₂ := mul_le_mul_of_nonneg_left (point_sound hg.1.2) hb
    unfold mix
    unfold l r at hc
    linarith only [hc,h₁,h₂,congrArg (fun z : ℝ => z*log 12) hs]

end Gap

open Gap in
theorem gap_inequality : R10 := by
  intro x u m hx hc hl
  have hm₀ : activation x ≤ log 4 := activation_zero ▸
    activation_anti (show (0:ℝ) ∈ Ici (0:ℝ) from le_rfl) hx hx
  have he : log 12 = log 4 + log 3 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  have hh : 0 ≤ log 3 := log_nonneg (by norm_num)
  match m with
  | 0 =>
    have hu := (hc 0 le_rfl).2
    norm_num [cap,central,Nat.centralBinom_eq_two_mul_choose] at hu
    rw [range_zero,sum_empty]
    linarith only [he,hm₀,mul_le_mul_of_nonneg_left hu hh]
  | 1 =>
    have hu := (hc 1 le_rfl).2
    norm_num [cap,central,Nat.centralBinom_eq_two_mul_choose,Nat.choose] at hu
    simp only [sum_range_one,Nat.zero_add,gapJump_one]
    linarith only [he,hm₀,mul_le_mul_of_nonneg_left hu hh]
  | m+2 =>
    obtain ⟨k,v,w,a,b,ha,hb,hs,hx',hi⟩ :=
      interpolation grid_valid (x := x) (by simpa using hx)
    have hc' := Gap.cost_bound last_cap ha hb hs hx' (by omega : 2 ≤ m+2) hc hl
      table_valid le_rfl (by omega)
    rw [show (1:ℕ)-1 = 0 from rfl, prefixSum, prefixSum, range_zero,sum_empty] at hc'
    linarith only [hc',hi]

end FEI
