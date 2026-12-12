module

public import Track175.Bessel
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.Normed.Group.InfiniteSum

@[expose] public section

/-! The two parity sums used to account for every degree above the stored
matrices. We use a discrete Wronskian, with the squared-energy identity
for coincident arguments. -/
noncomputable section
namespace Track175.Bessel

open Set Real Filter Topology

theorem j_neg (l : ℕ) (x : ℝ) : j l (-x) = (-1 : ℝ)^l * j l x := by
  induction l using Nat.twoStepInduction with
  | zero => simp
  | one => rw [j_succ, j_succ]; simp; ring
  | more n h k =>
    rw [j_succ, j_succ (n+1), z_succ, z_succ, h, k, pow_succ, pow_succ]
    ring

def scaled (l : ℕ) (x : ℝ) := x^(l+1)*j l x

theorem continuous_scaled (l : ℕ) : Continuous (scaled l) := by
  induction l using Nat.twoStepInduction with
  | zero => exact (continuous_id.pow 1).mul continuous_sinc
  | one =>
    have he : scaled 1 = fun x => x*(sinc x - cos x) := by
      funext x
      by_cases hx : x = 0
      · simp [hx, scaled]
      simp only [scaled, j_succ, z_zero, j_zero, Nat.cast_zero, mul_zero, zero_add, one_mul]
      field_simp
      ring
    rw [he]
    exact continuous_id.mul (continuous_sinc.sub continuous_cos)
  | more n h k =>
    have he : scaled (n+2) = fun x => (2*((n : ℝ)+1)+1) * scaled (n+1) x - x^2 * scaled n x := by
      funext x
      by_cases hx : x = 0
      · simp [hx, scaled]
      simp only [scaled, j_succ (n+1), z_succ, Nat.cast_succ, pow_succ]
      field_simp
    rw [he]
    exact (continuous_const.mul k).sub ((continuous_id.pow 2).mul h)

theorem scaled_deriv (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (scaled (l+1)) (x^(l+2)*j l x) x := by
  convert! ((hasDerivAt_id' x).pow (l+2)).mul (derivative (l+1) hx).1 using 1
  simp only [slope, z_succ, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    show l + 2 - 1 = l + 1 by omega, Pi.pow_apply, pow_succ]
  field_simp
  ring

theorem j_step_mean (l : ℕ) {x : ℝ} (hx : 0 < x) :
    ∃ c ∈ Ioo 0 x, j (l+1) x = c * j l c / (l + 2 : ℝ) := by
  have hd (t : ℝ) (_ : t ∈ Ioo 0 x) :
      HasDerivAt (fun s : ℝ => s^(l+2)) ((l+2 : ℝ)*t^(l+1)) t := by
    simpa [Pi.pow_def] using (hasDerivAt_id' t).pow (l+2)
  obtain ⟨c,hc,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (scaled (l+1))
    (fun t => t^(l+2)*j l t) hx (continuous_scaled _).continuousOn
    (fun _ ht => scaled_deriv _ ht.1.ne') (fun t => t^(l+2))
    (fun t => (l+2 : ℝ)*t^(l+1)) (by fun_prop) hd
  refine ⟨c,hc,?_⟩
  have hc' := hc.1
  simp only [scaled, zero_pow (Nat.succ_ne_zero _), zero_mul, sub_zero, pow_succ] at he
  rw [eq_div_iff (by positivity)]
  apply mul_left_cancel₀ (show x^(l+2)*c^(l+1) ≠ 0 by positivity)
  simp only [pow_succ]
  linarith

theorem factorial_bound (l : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |j l x| ≤ x^l / (l.factorial : ℝ) := by
  induction l generalizing x with
  | zero => simpa using abs_sinc_le_one x
  | succ l ih =>
    rcases hx.eq_or_lt with he | hp
    · simp [← he]
    obtain ⟨c,hc,h⟩ := j_step_mean l hp
    have hc' := hc.1
    have hc'' := hc.2
    rw [h, abs_div, abs_of_pos (by positivity : 0 < (l : ℝ)+2), abs_mul, abs_of_pos hc',
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ']
    calc
      _ ≤ (x * (x^l / (l.factorial : ℝ))) / (l+1 : ℝ) := by
        apply div_le_div₀ (by positivity) _ (by positivity) (by linarith)
        exact mul_le_mul hc''.le ((ih hc'.le).trans (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ hc'.le hc''.le _) (by positivity))) (abs_nonneg _) hp.le
      _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

theorem j_tendsto (x : ℝ) : Tendsto (fun n => j n x) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine squeeze_zero (fun n => abs_nonneg _) ?_
    (FloorSemiring.tendsto_pow_div_factorial_atTop |x|)
  intro n
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    exact factorial_bound n h
  · rw [abs_of_nonpos h]
    simpa [j_neg, abs_mul] using factorial_bound n (neg_nonneg.mpr h)

theorem z_tendsto (x : ℝ) : Tendsto (fun n => z n x) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [z_succ, mul_zero] using (j_tendsto x).const_mul x

end Track175.Bessel
