module

public import Track175.BesselSeries

@[expose] public section

noncomputable section
namespace Track175.Bessel
open Filter Topology Real

def kernel (x y : ℝ) (l : ℕ) := (2*l+1 : ℝ)*j l x*j l y

theorem energy_limit {x : ℝ} (hx : x ≠ 0) : Tendsto (fun n => energy n x) atTop (𝓝 0) := by
  have hj := j_tendsto x
  have hz := z_tendsto x
  have hu : Tendsto (fun n => z (n+2) x) atTop (𝓝 0) :=
    hz.comp (tendsto_add_atTop_nat 2)
  have he : (fun n => energy n x) =
      fun n => x^2*j n x^2 - z n x * (z (n+2) x - j n x) := by
    funext n
    rw [energy, recurrence n hx]
    ring
  rw [he]
  simpa using ((hj.pow 2).const_mul (x^2)).sub (hz.mul (hu.sub hj))

theorem diagonal_sum (x : ℝ) : HasSum (kernel x x) 1 := by
  by_cases hx : x = 0
  · subst x
    convert! hasSum_ite_eq (0 : ℕ) (1 : ℝ) using 1
    funext n
    cases n <;> simp [kernel]
  have h (n : ℕ) : ∑ l ∈ Finset.range n, kernel x x l = 1 - energy n x := by
    induction n with
    | zero => simp [energy_zero hx]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, energy_step _ hx, kernel]
      ring
  have hnn : ∀ l, 0 ≤ kernel x x l := by
    intro l
    rw [kernel, mul_assoc, ← sq]
    positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  simp_rw [h]
  simpa using (energy_limit hx).const_sub 1

theorem kernel_summable (x y : ℝ) : Summable (fun l => ‖kernel x y l‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    ?_ ((diagonal_sum x).summable.add (diagonal_sum y).summable)
  intro n
  simp only [kernel, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2*n+1 : ℝ))]
  have h : |j n x| * |j n y| ≤ j n x^2+j n y^2 := by
    nlinarith [sq_abs (j n x), sq_abs (j n y), sq_nonneg (|j n x|-|j n y|),
      sq_nonneg (j n x), sq_nonneg (j n y)]
  linarith [mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2*n+1)]

def wronskian (x y : ℝ) (l : ℕ) := x*j l x*z l y - y*j l y*z l x

theorem wronskian_step {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (l : ℕ) :
    wronskian x y (l+1) = wronskian x y l - (x-y)*kernel x y l := by
  simp only [wronskian, kernel, z_succ, j_succ]
  field_simp
  ring

theorem wronskian_limit (x y : ℝ) : Tendsto (wronskian x y) atTop (𝓝 0) := by
  unfold wronskian
  simpa using (((j_tendsto x).const_mul x).mul (z_tendsto y)).sub
    (((j_tendsto y).const_mul y).mul (z_tendsto x))

theorem sum_zero_right (x : ℝ) : HasSum (kernel x 0) (sinc x) := by
  convert! hasSum_ite_eq (0 : ℕ) (sinc x) using 1
  funext n
  cases n <;> simp [kernel]

theorem kernel_sum (x y : ℝ) : HasSum (kernel x y) (sinc (x-y)) := by
  by_cases hx : x = 0
  · subst x
    rw [zero_sub, sinc_neg]
    exact (sum_zero_right y).congr_fun fun n => by unfold kernel; ring
  by_cases hy : y = 0
  · subst y
    simpa using sum_zero_right x
  by_cases he : x = y
  · subst y
    simpa using diagonal_sum x
  have hn := sub_ne_zero.mpr he
  have h (n : ℕ) :
      ∑ l ∈ Finset.range n, kernel x y l = (sin (x-y) - wronskian x y n)/(x-y) := by
    induction n with
    | zero =>
      rw [Finset.sum_range_zero, wronskian, j_zero, j_zero, z_zero, z_zero, sinc_of_ne_zero hx,
        sinc_of_ne_zero hy, mul_div_cancel₀ _ hx, mul_div_cancel₀ _ hy, sin_sub]
      ring
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, wronskian_step hx hy]
      field_simp
      ring
  rw [hasSum_iff_tendsto_nat_of_summable_norm (kernel_summable x y), sinc_of_ne_zero hn]
  simp_rw [h]
  simpa using ((wronskian_limit x y).const_sub (sin (x-y))).div_const (x-y)

theorem parity_sum (x y : ℝ) (even odd : ℝ) :
    HasSum (fun l => (if l%2 = 0 then even else odd) * kernel x y l)
      ((even+odd)/2 * sinc (x-y) + (even-odd)/2 * sinc (x+y)) := by
  have hs := ((kernel_sum x y).mul_left ((even+odd)/2)).add
    ((kernel_sum x (-y)).mul_left ((even-odd)/2))
  rw [sub_neg_eq_add] at hs
  refine hs.congr_fun fun l => ?_
  have h : (-1 : ℝ)^l = if l%2 = 0 then 1 else -1 := by
    rcases Nat.even_or_odd l with he | ho
    · rw [ite_eq_left (Nat.even_iff.mp he), he.neg_one_pow]
    · rw [ite_eq_right (by have := Nat.odd_iff.mp ho; omega), ho.neg_one_pow]
  simp only [kernel, j_neg, h]
  split <;> ring

end Track175.Bessel
