module

public import Track175.Interval.Check
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Track175.Interval.Exact
open Real

noncomputable section

def value (m : ℤ) : ℝ := (m : ℝ) / (scale : ℝ)

def Valid (z : ℤ × ℤ) (x e : ℝ) : Prop :=
  |value z.1 - sin x| ≤ e ∧ |value z.2 - cos x| ≤ e

theorem scale_pos : (0 : ℤ) < scale := by norm_num [scale, radix]
theorem scale_real_pos : (0 : ℝ) < scale := by exact_mod_cast scale_pos

theorem rounding (m : ℤ) :
    |value (m / scale) - (m : ℝ) / (scale : ℝ)^2| ≤ 1 / (scale : ℝ) := by
  have hp := scale_real_pos
  have h₁ : ((m / scale : ℤ) : ℝ) * (scale : ℝ) ≤ m := by
    exact_mod_cast Int.ediv_mul_le m scale_pos.ne'
  have h₂ : (m : ℝ) < (((m / scale : ℤ) : ℝ) + 1) * (scale : ℝ) := by
    have h : m < (m / scale + 1) * scale := by
      have hh := Int.emod_lt_of_pos m scale_pos
      linarith [Int.emod_add_mul_ediv m scale]
    exact_mod_cast h
  unfold value
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem prod_error {a b u v e : ℝ} (ha : |a - u| ≤ e) (hb : |b - v| ≤ e)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (he : e ≤ 1/4) :
    |a*b - u*v| ≤ 9/4 * e := by
  have hb' : |b| ≤ 5/4 := by
    have h := abs_add_le (b-v) v
    rw [sub_add_cancel] at h
    linarith
  calc
    _ = |(a-u)*b + u*(b-v)| := by ring_nf
    _ ≤ |(a-u)*b| + |u*(b-v)| := abs_add_le _ _
    _ ≤ e * (5/4) + 1 * e := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul ha hb' (abs_nonneg _) ((abs_nonneg _).trans ha))
        (mul_le_mul hu hb (abs_nonneg _) zero_le_one)
    _ = _ := by ring

theorem step_valid {z : ℤ × ℤ} {x e : ℝ} (h : Valid z x e)
    (he : e ≤ 1/4) (hl : 1 / (scale : ℝ) ≤ e/2) : Valid (step z) (2*x) (5*e) := by
  have hp := scale_real_pos
  constructor
  · have hm := prod_error h.1 h.2 (abs_sin_le_one x) (abs_cos_le_one x) he
    have hr := rounding (2*z.1*z.2)
    rw [show ((↑(2*z.1*z.2 : ℤ)) : ℝ) / (scale : ℝ)^2 = 2*value z.1*value z.2 by
      unfold value; push_cast; field_simp] at hr
    rw [step, sin_two_mul]
    dsimp only
    rw [abs_le] at hm hr ⊢
    constructor <;> linarith
  · have hs := prod_error h.1 h.1 (abs_sin_le_one x) (abs_sin_le_one x) he
    have hc := prod_error h.2 h.2 (abs_cos_le_one x) (abs_cos_le_one x) he
    have hr := rounding (z.2^2-z.1^2)
    rw [show ((↑(z.2^2-z.1^2 : ℤ)) : ℝ) / (scale : ℝ)^2 = value z.2^2-value z.1^2 by
      unfold value; push_cast; field_simp] at hr
    change |value ((z.2^2 - z.1^2) / scale) - cos (2*x)| ≤ _
    rw [cos_two_mul']
    rw [abs_le] at hs hc hr ⊢
    constructor <;> linarith [sin_sq_add_cos_sq x]

theorem seed_valid {k : ℤ} (hk : |k| ≤ 27248) :
    Valid (seed k) ((k : ℝ) / radix) (1/2^240) := by
  let x := (k : ℝ) / radix
  have hk' : |(k : ℝ)| ≤ 27248 := by exact_mod_cast hk
  have hx : |x| ≤ 1/2^60 := by
    unfold x
    rw [abs_div]
    norm_num [radix]
    linarith
  have hx' : |x| ≤ 1 := by linarith
  have h₁ : value (seed k).1 = x - x^3/6 := by
    norm_num [seed, value, scale, radix, x]
    ring
  have h₂ : value (seed k).2 = 1 - x^2/2 := by
    norm_num [seed, value, scale, radix, x]
    ring
  constructor
  · rw [h₁, abs_sub_comm]
    exact (sin_bound hx').trans (by
      have := pow_le_pow_left₀ (abs_nonneg _) hx 5
      linarith)
  · rw [h₂, abs_sub_comm]
    exact (cos_bound hx').trans (by
      have := pow_le_pow_left₀ (abs_nonneg _) hx 4
      linarith)

theorem run_valid {k : ℤ} (hk : |k| ≤ 27248) (n : ℕ) (hn : n ≤ 64) :
    Valid (run k n) (2^n * ((k : ℝ) / radix)) (5^n * (1/2^240)) := by
  induction n with
  | zero => simpa [run] using seed_valid hk
  | succ n ih =>
    have hu : (5 : ℝ)^n ≤ 5^64 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hl : (1 : ℝ) ≤ 5^n := one_le_pow₀ (by norm_num)
    have h := step_valid (ih (by omega)) (by linarith)
      (by norm_num [scale, radix]; linarith)
    rw [run, pow_succ', pow_succ', mul_assoc, mul_assoc (5 : ℝ)]
    exact h


theorem coarse {z : ℤ} {u : ℝ} (h : |value z - u| ≤ 1 / 2^86) :
    |((z*U/scale:ℤ):ℝ) - U*u| ≤ 2 := by
  have hp := scale_real_pos
  have h₁ : ((z*U/scale:ℤ):ℝ) * scale ≤ z*(U:ℝ) := by
    exact_mod_cast Int.ediv_mul_le (z*U) scale_pos.ne'
  have h₂ : (z:ℝ)*U < (((z*U/scale:ℤ):ℝ)+1) * scale := by
    have hh := Int.emod_lt_of_pos (z*U) scale_pos
    exact_mod_cast (show z*(U:ℤ) < (z*U/scale+1)*scale by
      linarith [Int.emod_add_mul_ediv (z*U) scale])
  unfold value at h
  rw [abs_le] at h ⊢
  norm_num [scale,radix,U] at h h₁ h₂ ⊢
  constructor <;> linarith

theorem step_error {k : ℕ} (hk : k ≤ 27248) :
    |((trigStep k).1 : ℝ) - U*sin (k/2000:ℝ)| ≤ 2 ∧
    |((trigStep k).2 : ℝ) - U*cos (k/2000:ℝ)| ≤ 2 := by
  have h := run_valid (k := k) (by rw [abs_of_nonneg (by positivity)]; omega) 64 le_rfl
  rw [show (2:ℝ)^64 * (((k:ℤ):ℝ)/radix) = k/2000 by norm_num [radix]; ring] at h
  exact ⟨coarse (h.1.trans (by norm_num)),coarse (h.2.trans (by norm_num))⟩

end
end Track175.Interval.Exact
