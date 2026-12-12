module

public import Track175.Interval.TrigSlots

@[expose] public section

namespace Track175.Interval.Exact
open Real
set_option maxHeartbeats 600000

theorem local_error {z s c a b : ℤ} {u v : ℝ}
    (ha : |(a:ℝ)-U*u| ≤ 2) (hb : |(b:ℝ)-U*v| ≤ 2)
    (hs : |s| ≤ 2^87) (hc : |c| ≤ 2^87)
    (ht : |(U:ℤ)*z - (a*s+b*c)| ≤ 2^89) :
    |(z:ℝ) - (u*s+v*c)| ≤ 16 := by
  have hh : |(U:ℝ)*z - ((a:ℝ)*s+(b:ℝ)*c)| ≤ 2^89 := by exact_mod_cast ht
  have hm := mul_le_mul ha (show |(s:ℝ)| ≤ 2^87 by exact_mod_cast hs)
    (abs_nonneg _) (by norm_num)
  have hn := mul_le_mul hb (show |(c:ℝ)| ≤ 2^87 by exact_mod_cast hc)
    (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at hm hn
  rw [abs_le] at hh ⊢
  norm_num [U] at hm hn hh
  constructor <;> linarith

theorem project_error {s c s' c' x a r e : ℝ}
    (hs : |s' - (cos x*s + sin x*c)| ≤ 16)
    (hc : |c' - (cos x*c - sin x*s)| ≤ 16)
    (ih : |s*cos (x+a) + c*sin (x+a) - r| ≤ e) :
    |s'*cos a + c'*sin a - r| ≤ e+32 := by
  have hu := mul_le_mul hs (abs_cos_le_one a) (abs_nonneg _) (by norm_num)
  have hv := mul_le_mul hc (abs_sin_le_one a) (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at hu hv
  rw [cos_add,sin_add,abs_le] at ih
  rw [abs_le]
  constructor <;> linarith

theorem rotate_error {k s c : ℕ} (hk : k ≤ 27248) (ht : trigCheck k s c)
    {i : ℕ} (hi : i ≤ 3000) (a : ℝ) :
    |(coord s i:ℝ)*cos a + (coord c i:ℝ)*sin a - U*sin (i*(k/2000:ℝ)+a)| ≤ 32*i := by
  obtain ⟨hs,hc,hs0,hc0,h⟩ := trig_parts hk ht
  induction i generalizing a with
  | zero => simp [hs0,hc0]
  | succ i ih =>
    obtain ⟨h₁,h₂⟩ := step_error hk
    have hu := coord_bound hs (show i ≤ 3000 by omega)
    have hv := coord_bound hc (show i ≤ 3000 by omega)
    have hl := local_error h₂ h₁ hu hv (h i hi).1
    have hn : |((- (trigStep k).1 : ℤ):ℝ)-U*(-sin (k/2000:ℝ))| ≤ 2 := by
      rw [Int.cast_neg,mul_neg,neg_sub_neg]
      simpa [abs_sub_comm] using h₁
    have hr := local_error (z := coord c (i+1)) h₂ hn hv hu
      (by rw [neg_mul,← sub_eq_add_neg]; exact (h i hi).2)
    rw [neg_mul,← sub_eq_add_neg] at hr
    rw [Nat.cast_succ,add_mul,one_mul,add_assoc,mul_add,mul_one]
    exact project_error hl hr (ih (by omega) _)

theorem trig_error {k s c : ℕ} (hk : k ≤ 27248) (ht : trigCheck k s c)
    {i : ℕ} (hi : i ≤ 3000) :
    |(coord s i:ℝ) - U*sin (i*(k/2000:ℝ))| ≤ 96000 ∧
    |(coord c i:ℝ) - U*cos (i*(k/2000:ℝ))| ≤ 96000 := by
  have h : (32:ℝ)*i ≤ 96000 := by exact_mod_cast (show 32*i ≤ 96000 by omega)
  constructor
  · simpa using (rotate_error hk ht hi 0).trans h
  · simpa [sin_add] using (rotate_error hk ht hi (π/2)).trans h

end Track175.Interval.Exact
