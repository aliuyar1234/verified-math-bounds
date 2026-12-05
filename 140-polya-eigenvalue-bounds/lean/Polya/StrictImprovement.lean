import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace Polya
open Set Filter Topology

/-- At a maximizing momentum the rational objective touches a polynomial
upper bound after multiplication by its positive denominator. -/
theorem negative_active_slope {r A b p q : ℝ} (hr : 0 < r) (hr1 : r ≠ 1)
    (hA : 0 < A) (hb : 0 < b) (hp : p ∈ Icc (-1:ℝ) 1)
    (touch : (1-p^2)*(A-b*p^2) = q*(1+r^2-2*r*p))
    (dominates : ∀ t ∈ Icc (-1:ℝ) 1, (1-t^2)*(A-b*t^2) ≤ q*(1+r^2-2*r*t)) :
    0 < p ∧ p < r ∧ (1-p^2)/(1+r^2-2*r*p)*p*(p-r) < 0 := by
  have p2 : p^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (by linarith [hp.1] : 0 ≤ p+1)]
  have denpos : 0 < 1+r^2-2*r*p := by
    have hrq : 0 < (r-1)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hr1)
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hp.2)]
  have qpos : 0 < q := by
    have hz := dominates 0 (by constructor <;> norm_num)
    by_contra! h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h (by positivity : 0 ≤ 1+r^2)]
  have leftpos := mul_pos qpos denpos
  have strict : p^2 < 1 := by
    by_contra! hn
    rw [le_antisymm p2 hn] at touch
    linarith
  have ip : -1 < p ∧ p < 1 := by
    constructor <;> by_contra! hh
    · have h := le_antisymm hh hp.1; rw [h] at strict; norm_num at strict
    · have h := le_antisymm hp.2 hh; rw [h] at strict; norm_num at strict
  have Fpos : 0 < A-b*p^2 := pos_of_mul_pos_right (touch ▸ leftpos : 0 < (1-p^2)*(A-b*p^2)) (sub_nonneg.mpr p2)
  let P := fun t : ℝ => (1-t^2)*(A-b*t^2)-q*(1+r^2-2*r*t)
  have hext : IsMaxOn P (Icc (-1:ℝ) 1) p := by
    intro t ht
    dsimp [P]
    linarith [dominates t ht]
  have hcrit := (hext.isLocalMax (Icc_mem_nhds ip.1 ip.2)).deriv_eq_zero
  have d2 := (hasDerivAt_id p).pow 2
  have der := (((hasDerivAt_const p (1:ℝ)).sub d2).mul
    ((hasDerivAt_const p A).sub (d2.const_mul b))).sub
    (((hasDerivAt_const p (1+r^2)).sub ((hasDerivAt_id p).const_mul (2*r))).const_mul q)
  have stat : q*r = p*(A-b*p^2)+b*p*(1-p^2) := by
    have h := der.deriv.symm.trans hcrit
    dsimp at h
    linarith
  have pp : 0 < p := by
    by_contra! hh
    nlinarith [mul_pos qpos hr,mul_nonpos_of_nonpos_of_nonneg hh Fpos.le,
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hb.le hh) (sub_nonneg.mpr p2)]
  have qF : q ≤ A-b*p^2 := by
    apply le_of_mul_le_mul_right (a := 1-p^2) _ (sub_pos.mpr strict)
    nlinarith [mul_nonneg qpos.le (sq_nonneg (r-p))]
  have pr : p < r := by
    by_contra! hh
    nlinarith [mul_le_mul qF hh hr.le Fpos.le, mul_pos (mul_pos hb pp) (sub_pos.mpr strict)]
  exact ⟨pp,pr,mul_neg_of_pos_of_neg (mul_pos (div_pos (sub_pos.mpr strict) denpos) pp) (sub_neg.mpr pr)⟩

end Polya
