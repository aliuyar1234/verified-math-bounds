module

public import Track175.Grid
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

noncomputable section
namespace Track175.Grid
open Trig Real

def polynomial (t : ℝ) :=
  45*t + 840*sin t + 672*sin (t/8) + 416*sin (t/4) - 146*sin (t/2)

theorem sample_bound {k : ℤ} (h₁ : 0 ≤ k) (h₂ : k ≤ 6291456) :
    45*((k : ℝ)/131072) + value (sample k) - 1/256 ≤ polynomial (k / 131072) := by
  have ha := sine_error (k := 8*k) (abs_le.mpr ⟨by omega, by omega⟩)
  have hb := sine_error (k := k) (abs_le.mpr ⟨by omega, by omega⟩)
  have hc := sine_error (k := 2*k) (abs_le.mpr ⟨by omega, by omega⟩)
  have hd := sine_error (k := 4*k) (abs_le.mpr ⟨by omega, by omega⟩)
  have he : value (sample k) = 840*value (sine (8*k)) + 672*value (sine k) +
      416*value (sine (2*k)) - 146*value (sine (4*k)) := by
    unfold sample value
    push_cast
    ring
  rw [he, polynomial]
  rw [abs_le] at ha hb hc hd
  push_cast at ha hc hd
  ring_nf at ha hb hc hd ⊢
  linarith

theorem near {x t d : ℝ} (h : |t-x| ≤ d) : polynomial x - 1146*d ≤ polynomial t := by
  have hdiv (a : ℝ) (ha : 0 < a) : |sin (t/a) - sin (x/a)| ≤ d/a := by
    refine (abs_sin_sub_sin_le _ _).trans ?_
    rw [← sub_div, abs_div, abs_of_pos ha]
    exact div_le_div_of_nonneg_right h ha.le
  have ha := (abs_sin_sub_sin_le _ _).trans h
  have hb := hdiv 8 (by norm_num)
  have hc := hdiv 4 (by norm_num)
  have hd := hdiv 2 (by norm_num)
  rw [abs_le] at ha hb hc hd h
  unfold polynomial
  linarith

theorem pass_correct {k d : ℤ} (hp : pass k d = true) {t : ℝ}
    (ht : |131072*t - k| ≤ d) : 0 ≤ polynomial t := by
  obtain ⟨hk, hk', hs⟩ := of_decide_eq_true hp
  have hs' : 1146*(d : ℝ)*scale + 512*scale ≤
      45*(k : ℝ)*scale + 131072*(sample k : ℝ) := by exact_mod_cast hs
  have he : 1146*((d : ℝ)/131072) ≤ 45*((k : ℝ)/131072) + value (sample k) - 1/256 := by
    have := scale_real_pos
    unfold value
    field_simp
    linarith
  have hdist : |t - (k : ℝ)/131072| ≤ (d : ℝ)/131072 := by
    rw [abs_le] at ht ⊢
    constructor <;> linarith
  exact le_trans (sub_nonneg.mpr (he.trans (sample_bound hk hk'))) (near hdist)

theorem cover_correct {n : ℕ} {k d : ℤ} (hc : cover n k d = true)
    (hd : (2 : ℤ)^n ∣ d) {t : ℝ} (ht : |131072*t - k| ≤ d) : 0 ≤ polynomial t := by
  induction n generalizing k d with
  | zero => exact pass_correct hc ht
  | succ n ih =>
    rw [cover, Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with h | ⟨hl,hr⟩
    · exact pass_correct h ht
    obtain ⟨u, hu⟩ := hd
    have he : d/2 = 2^n*u := by
      rw [hu, pow_succ', mul_assoc]
      exact Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)
    have half : ((↑(d/2 : ℤ)) : ℝ) * 2 = d := by
      rw [he, hu, pow_succ']
      push_cast
      ring
    have hd' : (2 : ℤ)^n ∣ d/2 := ⟨u, he⟩
    rw [abs_le] at ht
    rcases le_total (131072*t) k with h | h
    · apply ih hl hd'
      rw [Int.cast_sub, abs_le]
      constructor <;> linarith
    · apply ih hr hd'
      rw [Int.cast_add, abs_le]
      constructor <;> linarith

theorem small {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 3) : 0 ≤ polynomial t := by
  have hp := Real.pi_gt_three
  have h₁ := Real.sin_nonneg_of_nonneg_of_le_pi ht (ht'.trans hp.le)
  have h₂ := Real.sin_nonneg_of_nonneg_of_le_pi (x := t/8) (by linarith) (by linarith)
  have h₃ := Real.sin_nonneg_of_nonneg_of_le_pi (x := t/4) (by linarith) (by linarith)
  have h₄ := mul_le_of_le_one_right h₃ (cos_le_one (t/4))
  unfold polynomial
  rw [show t/2 = 2*(t/4) by ring, sin_two_mul]
  linarith

theorem large {t : ℝ} (ht : 48 ≤ t) : 0 ≤ polynomial t := by
  unfold polynomial
  linarith [neg_one_le_sin t, neg_one_le_sin (t/8), neg_one_le_sin (t/4), sin_le_one (t/2)]

end Track175.Grid
