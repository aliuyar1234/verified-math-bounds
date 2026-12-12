module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Spherical Bessel functions of integral degree. The second coordinate
stores x j_(l-1)(x), starting with cos x. A discrete energy identity gives
the large-argument estimate without a limiting argument at infinity. -/
noncomputable section
namespace Track175.Bessel
open Real

def state (x : ℝ) : ℕ → ℝ × ℝ
  | 0 => (sinc x, cos x)
  | l+1 => let v := state x l
           (((2*l+1)*v.1 - v.2)/x, x*v.1)

def j (l : ℕ) (x : ℝ) := (state x l).1
def z (l : ℕ) (x : ℝ) := (state x l).2
def slope (l : ℕ) (x : ℝ) := z l x - (l+1)*j l x

@[simp] theorem j_zero (x : ℝ) : j 0 x = sinc x := rfl
@[simp] theorem z_zero (x : ℝ) : z 0 x = cos x := rfl

theorem j_succ (l : ℕ) (x : ℝ) :
    j (l+1) x = ((2*l+1)*j l x - z l x)/x := rfl

theorem z_succ (l : ℕ) (x : ℝ) : z (l+1) x = x*j l x := rfl

@[simp] theorem j_at_zero (l : ℕ) : j (l+1) 0 = 0 := by simp [j_succ]
@[simp] theorem z_at_zero (l : ℕ) : z (l+1) 0 = 0 := by simp [z_succ]
@[simp] theorem slope_at_zero (l : ℕ) : slope l 0 = 0 := by cases l <;> simp [slope]

theorem recurrence (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    z (l+2) x = (2*l+1)*j l x - z l x := by
  rw [z_succ, j_succ, mul_div_cancel₀ _ hx]

theorem derivative (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (j l) (slope l x / x) x ∧
    HasDerivAt (z l) ((l : ℝ)*z l x/x - x*j l x) x := by
  induction l with
  | zero =>
    have h : ∀ᶠ t : ℝ in nhds x, j 0 t = sin t / t :=
      (eventually_ne_nhds hx).mono fun _ ht => sinc_of_ne_zero ht
    constructor
    · have h' := (hasDerivAt_sin x).div (hasDerivAt_id' x) hx
      convert! h'.congr_of_eventuallyEq h using 1
      simp only [slope, j_zero, z_zero, Nat.cast_zero, zero_add, one_mul, sinc_of_ne_zero hx]
      field_simp
    · convert! hasDerivAt_cos x using 1
      simp [sinc_of_ne_zero hx, mul_div_cancel₀ _ hx]
  | succ l ih =>
    constructor
    · have h := (((ih.1.const_mul (2*(l : ℝ)+1)).sub ih.2).div (hasDerivAt_id' x) hx)
      convert! h using 1
      simp only [slope, j_succ, z_succ, Nat.cast_succ, Pi.sub_apply]
      field_simp
      ring
    · convert! (hasDerivAt_id' x).mul ih.1 using 1
      simp only [slope, z_succ, j_succ, Nat.cast_succ]
      field_simp
      ring

theorem radial_derivative (l : ℕ) (x : ℝ) :
    HasDerivAt (fun r => j l (r*x)) (slope l x) 1 := by
  by_cases hx : x = 0
  · simpa [hx] using hasDerivAt_const (1 : ℝ) (j l 0)
  have h := (derivative l (x := 1*x) (by simpa using hx)).1.comp 1
    ((hasDerivAt_id' 1).mul_const x)
  simpa [Function.comp_def, hx] using h

def energy (l : ℕ) (x : ℝ) := (z l x - l*j l x)^2 + (x^2 - (l : ℝ)^2)*j l x^2

theorem energy_zero {x : ℝ} (hx : x ≠ 0) : energy 0 x = 1 := by
  simp only [energy, z_zero, j_zero, Nat.cast_zero, zero_mul, sub_zero, sinc_of_ne_zero hx]
  rw [div_pow, zero_pow (by decide : 2 ≠ 0), sub_zero, mul_div_cancel₀ _ (pow_ne_zero _ hx)]
  exact cos_sq_add_sin_sq x

theorem energy_step (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    energy (l+1) x = energy l x - (2*l+1)*j l x^2 := by
  simp only [energy, j_succ, z_succ, Nat.cast_succ]
  field_simp
  ring

theorem energy_le (l : ℕ) {x : ℝ} (hx : x ≠ 0) : energy l x ≤ 1 := by
  induction l with
  | zero => exact (energy_zero hx).le
  | succ l ih => rw [energy_step l hx]; exact (sub_le_self _ (by positivity)).trans ih

theorem bessel_bound (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    (x^2 - (l : ℝ)^2)*j l x^2 ≤ 1 :=
  (le_add_of_nonneg_left (sq_nonneg _)).trans (energy_le l hx)

theorem tail (l : ℕ) {x : ℝ} (hx : 0 < x) (hl : 2*(l : ℝ)^2 ≤ x^2) :
    |j l x| ≤ √2 / x := by
  rw [le_div_iff₀ hx, ← sq_le_sq₀ (by positivity) (by positivity),
    mul_pow, sq_abs, sq_sqrt (by norm_num)]
  nlinarith [bessel_bound l hx.ne', mul_le_mul_of_nonneg_right hl (sq_nonneg (j l x))]

def phase (l : ℕ) (x : ℝ) := cos (x - (l : ℝ)*π/2)

theorem phase_two (l : ℕ) (x : ℝ) : phase (l+2) x = -phase l x := by
  unfold phase
  push_cast
  rw [show x - (l+2 : ℝ)*π/2 = x - l*π/2 - π by ring, cos_sub_pi]

theorem z_phase (l : ℕ) {x : ℝ} (hx : 0 < x) (hl : 2*(l : ℝ)^2 ≤ x^2) :
    |z l x - phase l x| ≤ ((l : ℝ)*(l-1)/2)*(√2 / x) := by
  induction l using Nat.twoStepInduction with
  | zero => simp [phase]
  | one =>
    rw [z_succ, j_zero, sinc_of_ne_zero hx.ne', mul_div_cancel₀ _ hx.ne']
    simp [phase, cos_sub]
  | more n ih _ =>
    push_cast at hl ⊢
    have hh : 2*(n : ℝ)^2 ≤ x^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    rw [recurrence n hx.ne', phase_two, show
      (2*n+1 : ℝ)*j n x - z n x - -phase n x =
        (2*n+1 : ℝ)*j n x - (z n x - phase n x) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2*n+1 by positivity)]
    exact (add_le_add (mul_le_mul_of_nonneg_left (tail n hx hh) (by positivity))
      (ih hh)).trans_eq (by ring)

theorem slope_tail (l : ℕ) {x : ℝ} (hx : 0 < x) (hl : 2*(l : ℝ)^2 ≤ x^2) :
    |slope l x - phase l x| ≤ (1 + (l : ℝ)*(l+1)/2)*(√2/x) := by
  unfold slope
  rw [sub_right_comm]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ l+1 by positivity)]
  exact (add_le_add (z_phase l hx hl) (mul_le_mul_of_nonneg_left (tail l hx hl)
    (by positivity))).trans_eq (by ring)

end Track175.Bessel
