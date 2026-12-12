module

public import Track175.Legendre
public import Mathlib.Algebra.Order.Ring.Int

@[expose] public section

/-! Integer recurrence for non-endpoint cosines. The rounding error is
measured before rescaling by the positive working precision. -/
namespace Track175.Legendre

def fixed (a b S : ℤ) : ℕ → ℤ
  | 0 => S
  | 1 => S*a/b
  | l+2 => ((2*l+3)*a*fixed a b S (l+1) - (l+1)*b*fixed a b S l) / ((l+2)*b)

noncomputable section

theorem floor_error (u v : ℤ) (hv : 0 < v) :
    |((u/v : ℤ) : ℝ) - (u : ℝ)/v| ≤ 1 := by
  have hp : (0 : ℝ) < v := by exact_mod_cast hv
  have h₁ : ((u/v : ℤ) : ℝ)*v ≤ u := by exact_mod_cast Int.ediv_mul_le u hv.ne'
  have h₂ : (u : ℝ) < (((u/v : ℤ) : ℝ)+1)*v := by
    have h : u < (u/v+1)*v := by
      linarith [Int.emod_lt_of_pos u hv, Int.emod_add_mul_ediv u v]
    exact_mod_cast h
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem denominator_int {a b : ℤ} (hb : 0 < b) (ha : |a| < b) :
    1 ≤ (1-((a : ℝ)/b)^2)*(b : ℝ)^2 := by
  have hp : (0 : ℝ) < b := by exact_mod_cast hb
  have hh : a^2 < b^2 := by
    rw [← sq_abs a]
    exact pow_lt_pow_left₀ ha (abs_nonneg _) (by decide)
  have hc : (a : ℝ)^2+1 ≤ (b : ℝ)^2 := by
    exact_mod_cast (show a^2 + 1 ≤ b^2 by omega)
  rw [sub_mul, one_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hp.ne')]
  linarith

theorem fixed_step (a b S : ℤ) (hb : 0 < b) (l : ℕ) :
    |(fixed a b S (l+2) : ℝ) -
      next ((a : ℝ)/b) l (fixed a b S l) (fixed a b S (l+1))| ≤ 1 := by
  have h := floor_error
    ((2*l+3 : ℤ)*a*fixed a b S (l+1) - (l+1 : ℤ)*b*fixed a b S l)
    ((l+2 : ℤ)*b) (by positivity)
  rw [fixed]
  have hp : (0 : ℝ) < b := by exact_mod_cast hb
  have hl : (0 : ℝ) < l+2 := by positivity
  convert h using 3
  unfold next
  push_cast
  field_simp
  ring

theorem fixed_error {a b : ℤ} (S : ℤ) (hb : 0 < b) (ha : |a| < b) (n : ℕ) :
    |(fixed a b S n : ℝ) - S * P ((a : ℝ)/b) n| ≤ ((n : ℝ)+1)*b := by
  have hp : (0 : ℝ) < b := by exact_mod_cast hb
  have hx : |(a : ℝ)/b| < 1 := by
    rw [abs_div, abs_of_pos hp, div_lt_one hp]
    exact_mod_cast ha
  have aux {e : ℝ} (he : |e| ≤ 1) : e^2 ≤ (1-((a : ℝ)/b)^2)*(b : ℝ)^2 := by
    apply le_trans _ (denominator_int hb ha)
    nlinarith [sq_abs e, abs_nonneg e]
  have hh := error_energy (S := (S : ℝ)) hx hp.le (fun k => (fixed a b S k : ℝ)) rfl
    (by
      apply aux
      simpa only [fixed, Int.cast_mul, mul_div_assoc] using floor_error (S*a) b hb)
    (fun l => aux (fixed_step a b S hb l)) n
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
  exact (dominates hx _ _).trans hh

/-- At the final precision the nearest integer is within one unit.
The hypotheses cover all 16,485 evaluation steps for every stored radius. -/
theorem record_precision {a b : ℤ} (hb : 0 < b) (ha : |a| < b) (hb' : b ≤ 4500000)
    {n : ℕ} (hn : n ≤ 16485) :
    |(↑((fixed a b (10^36) n + 5*10^15) / (10^16) : ℤ) : ℝ) -
      10^20 * P ((a : ℝ)/b) n| ≤ 1 := by
  let z := fixed a b (10^36) n
  have h := fixed_error (10^36) hb ha n
  have hx : (b : ℝ) ≤ 4500000 := by exact_mod_cast hb'
  have hn' : (n : ℝ) ≤ 16485 := by exact_mod_cast hn
  have hu : ((n : ℝ)+1)*b ≤ 5*10^15 := by
    nlinarith [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (n : ℝ)+1)]
  have he := h.trans hu
  let d : ℤ := 10^16
  let m := (z + 5*10^15)/d
  have hd : 0 < d := by norm_num [d]
  have h₁ : (m : ℝ)*10^16 ≤ (z : ℝ)+5*10^15 := by
    have hh : m*d ≤ z+5*10^15 := Int.ediv_mul_le _ hd.ne'
    exact_mod_cast hh
  have h₂ : (z : ℝ)+5*10^15 < ((m : ℝ)+1)*10^16 := by
    have h' : z+5*10^15 < (m+1)*d := by
      unfold m
      linarith [Int.emod_lt_of_pos (z+5*10^15) hd, Int.emod_add_mul_ediv (z+5*10^15) d]
    exact_mod_cast h'
  change |(m : ℝ) - _| ≤ _
  change |(z : ℝ) - _| ≤ _ at he
  push_cast at he
  rw [abs_le] at he ⊢
  constructor <;> linarith

end
end Track175.Legendre
