module

public import Track175.Record
public import Track175.Derivative
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-! Quadratic bounds valid up to the origin. No division by a grid
coordinate occurs in the resulting certificate. -/
namespace Track175.Record
open Real Bessel
set_option maxHeartbeats 1000000

def Atom.curvature : Atom → ℕ × ℕ
  | .scalar d => (d*d, 6000000)
  | .pair 0 r s => (r*r+s*s, 6000000)
  | .pair (l+1) r s => (r*s, 1000000*(l+2)^2)
  | .mixed 0 _ => (2,3)
  | .mixed (l+1) r => (2*r, 1000*(l+2))
  | .square _ => (4,1)

def curvatureCharge (a : Atom) (c : ℤ) :=
  c.natAbs*a.curvature.1 / a.curvature.2 + 1

noncomputable section

theorem sinc_near {x : ℝ} (hx : 0 ≤ x) : |sinc x - 1| ≤ x^2/6 := by
  rcases hx.eq_or_lt with he|hp
  · simp [← he]
  have hl : 1 - x^2/6 ≤ sinc x := by
    rw [sinc_of_ne_zero hp.ne', le_div_iff₀ hp]
    linarith [sin_ge_sub_cube hp.le]
  have hu := le_of_abs_le (abs_sinc_le_one x)
  rw [abs_le]
  constructor <;> linarith [sq_nonneg x]

theorem j_near (l : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |j (l+1) x| ≤ x/((l:ℝ)+2) := by
  rcases hx.eq_or_lt with he|hp
  · simp [← he]
  obtain ⟨u,hu,he⟩ := j_step_mean l hp
  rw [he, abs_div, abs_of_pos (by positivity : 0 < (l:ℝ)+2), abs_mul, abs_of_pos hu.1]
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_right hu.1.le (j_abs l u)).trans hu.2.le) (by positivity)

theorem slope_zero_near {x : ℝ} (hx : 0 ≤ x) : |slope 0 x| ≤ 2*x^2/3 := by
  have he := sinc_near hx
  have hu := one_sub_sq_div_two_le_cos (x := x)
  simp only [Bessel.slope, z_zero, j_zero, Nat.cast_zero, zero_add, one_mul]
  rw [abs_le] at he ⊢
  constructor <;> linarith [cos_le_one x, sq_nonneg x]

theorem slope_near (l : ℕ) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    |slope l x| ≤ 2*x := by
  cases l with
  | zero => exact (slope_zero_near hx).trans (by nlinarith)
  | succ l =>
    rw [Bessel.slope, z_succ]
    have hj := (le_div_iff₀ (show 0 < (l:ℝ)+2 by positivity)).mp (j_near l hx)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hx, abs_mul, abs_of_pos (by positivity : 0 < ((l+1:ℕ):ℝ)+1)]
    push_cast
    linarith [mul_le_of_le_one_right hx (j_abs l x)]

theorem pair_zero_near {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |sinc x*sinc y - 1| ≤ x^2/6+y^2/6 := by
  rw [show sinc x*sinc y - 1 = (sinc x-1)*sinc y + (sinc y-1) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ (sinc_near hy))
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sinc_le_one y)).trans (sinc_near hx)

theorem Atom.near (a : Atom) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    |a.eval t - a.eval 0| ≤ ((a.curvature.1:ℝ)/a.curvature.2)*t^2 := by
  rw [a.origin]
  cases a with
  | scalar d =>
    simp only [eval, atZero, curvature, Int.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    exact (sinc_near (show 0 ≤ d*t/1000 by positivity)).trans_eq (by ring)
  | pair l r s =>
    cases l with
    | zero =>
      simp only [eval, atZero, curvature, Int.cast_one, Nat.cast_mul, Nat.cast_add,
        Nat.cast_ofNat, j_zero]
      exact (pair_zero_near (show 0 ≤ r*t/1000 by positivity)
        (show 0 ≤ s*t/1000 by positivity)).trans_eq (by ring)
    | succ l =>
      simp only [eval, atZero, curvature, Int.cast_zero, sub_zero, abs_mul, Nat.cast_mul,
        Nat.cast_add, Nat.cast_ofNat, Nat.cast_pow]
      exact (mul_le_mul (j_near l (show 0 ≤ r*t/1000 by positivity))
        (j_near l (show 0 ≤ s*t/1000 by positivity)) (abs_nonneg _) (by positivity)).trans_eq
          (by field_simp; ring)
  | mixed l r =>
    cases l with
    | zero =>
      simp only [eval, atZero, curvature, Int.cast_zero, sub_zero, abs_mul, Nat.cast_ofNat]
      exact ((mul_le_of_le_one_left (abs_nonneg _) (j_abs 0 _)).trans
        (slope_zero_near ht)).trans_eq (by ring)
    | succ l =>
      simp only [eval, atZero, curvature, Int.cast_zero, sub_zero, abs_mul, Nat.cast_ofNat,
        Nat.cast_mul, Nat.cast_add]
      exact (mul_le_mul (j_near l (show 0 ≤ r*t/1000 by positivity)) (slope_near (l+1) ht hu)
        (abs_nonneg _) (by positivity)).trans_eq (by field_simp)
  | square l =>
    simp only [eval, atZero, curvature, Int.cast_zero, sub_zero, abs_pow, Nat.cast_ofNat,
      Nat.cast_one, div_one]
    exact (pow_le_pow_left₀ (abs_nonneg _) (slope_near l ht hu) 2).trans_eq (by ring)

theorem curvature_charge (a : Atom) (c : ℤ) :
    |(c:ℝ)| *((a.curvature.1:ℝ)/a.curvature.2) ≤ (curvatureCharge a c:ℝ) := by
  have hp : 0 < a.curvature.2 := by
    cases a with
    | pair l _ _ | mixed l _ => cases l <;> simp [Atom.curvature]
    | _ => simp [Atom.curvature]
  rw [← mul_div_assoc, div_le_iff₀ (by exact_mod_cast hp : 0 < (a.curvature.2:ℝ))]
  have hh : c.natAbs*a.curvature.1 ≤ curvatureCharge a c * a.curvature.2 := by
    unfold curvatureCharge
    rw [add_mul, one_mul, mul_comm (_ / _)]
    have := Nat.mod_lt (c.natAbs * a.curvature.1) hp
    have := Nat.mod_add_div (c.natAbs * a.curvature.1) a.curvature.2
    omega
  simpa only [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs] using (Nat.cast_le (α := ℝ)).mpr hh

end
end Track175.Record
