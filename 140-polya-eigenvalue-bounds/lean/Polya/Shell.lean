import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Polya.Shell

def pricedGain (price : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (rate, capacity) :: rest => (rate - price) * capacity + pricedGain price rest

/-- Both mass and gain are expressed in the common integer units of the certificate. -/
inductive Allocation : List (ℕ × ℕ) → ℝ → ℝ → Prop
  | nil : Allocation [] 0 0
  | cons {rest m g rate cap} (prev : Allocation rest m g) (x : ℝ)
      (hx : 0 ≤ x) (hcap : x ≤ (cap : ℕ)) :
      Allocation ((rate, cap) :: rest) (m+x) (g+(rate : ℕ)*x)

theorem Allocation.dual {segs m g} (h : Allocation segs m g) (price : ℕ) :
    g ≤ price*m + pricedGain price segs := by
  induction h with
  | nil => simp [pricedGain]
  | @cons rest m g rate cap prev x hx hcap ih =>
    simp only [pricedGain, Nat.cast_add, Nat.cast_mul]
    by_cases hr : price ≤ rate
    · rw [Nat.cast_sub hr]
      nlinarith [mul_nonneg (sub_nonneg.mpr (show (price : ℝ) ≤ rate by exact_mod_cast hr))
        (sub_nonneg.mpr hcap)]
    · rw [Nat.sub_eq_zero_of_le (by omega)]
      have hh : (rate : ℝ) ≤ price := by exact_mod_cast (le_of_not_ge hr)
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) hx]

structure Feasible (segs : List (ℕ × ℕ)) (charge cash scale : ℕ) (M tail : ℝ) : Prop where
  scale_pos : 0 < scale
  tail_nonneg : 0 ≤ tail
  loads : ∃ m g, Allocation segs m g ∧ M*scale = m + tail*scale ∧
    charge*(M*scale) ≤ cash*(scale : ℝ)+g

theorem mass_le_of_price {segs charge cash scale M tail}
    (h : Feasible segs charge cash scale M tail) (price : ℕ) {upper : ℕ}
    (hp : price < charge) (hg : pricedGain price segs + cash*scale = upper) :
    M ≤ (upper : ℝ) / ((charge-price : ℕ)* (scale : ℝ)) := by
  obtain ⟨m,g,ha,hm,hb⟩ := h.loads
  have hd := ha.dual price
  have hs : (0 : ℝ) < scale := by exact_mod_cast h.scale_pos
  have hprice : (price : ℝ) < charge := by exact_mod_cast hp
  rw [Nat.cast_sub hp.le, le_div_iff₀ (mul_pos (sub_pos.mpr hprice) hs)]
  have he : (pricedGain price segs : ℝ) + (cash:ℝ)*scale = upper := by exact_mod_cast hg
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) price)
    (mul_nonneg h.tail_nonneg hs.le), congrArg (fun z : ℝ => (price:ℝ)*z) hm]

theorem coefficient_of_mass_bound {n : ℕ} (hn : 0 < n) {M m c : ℝ}
    (hM : 0 < M) (hb : M ≤ m) (hp : 0 ≤ c ∧ c^n * m^2 ≤ 1) :
    c ≤ M ^ (-(2 : ℝ) / n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hexp : (-(2 : ℝ) / n) * n = -2 := by field_simp
  have hm : 0 < m := hM.trans_le hb
  have hpow : c^n ≤ (M^2)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_left (by nlinarith : M^2 ≤ m^2)
      (pow_nonneg hp.1 n)) hp.2
  have id : (M ^ (-(2 : ℝ) / n)) ^ n = (M^2)⁻¹ := by
    rw [← Real.rpow_mul_natCast hM.le, hexp, Real.rpow_neg hM.le]
    norm_num
  rw [← id] at hpow
  exact le_of_not_gt fun h => (not_lt_of_ge hpow)
    (pow_lt_pow_left₀ h (Real.rpow_nonneg hM.le _) hn.ne')

end Polya.Shell
