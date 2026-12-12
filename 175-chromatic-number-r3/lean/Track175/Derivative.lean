module

public import Track175.Parity
public import Track175.Moments
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-! Spectral mean-square differentiability at the empty shell. The bound
depends on the harmonic degree, independently of the spatial frequency. -/
noncomputable section
namespace Track175.Bessel
open Filter Real Topology Set

def slopeBound (l : ℕ) : ℝ := 2 + l*(l+1 : ℝ)/2

theorem j_abs (l : ℕ) (x : ℝ) : |j l x| ≤ 1 := by
  have hh := (diagonal_sum x).summable.le_tsum l (fun i _ => by
    rw [kernel, mul_assoc, ← sq]; positivity)
  rw [(diagonal_sum x).tsum_eq, kernel] at hh
  nlinarith [sq_abs (j l x), mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (sq_nonneg (j l x)),
    abs_nonneg (j l x)]

theorem z_abs (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    |z l x| ≤ 1 + (l : ℝ)*(l-1)/2 := by
  induction l using Nat.twoStepInduction with
  | zero => simpa using abs_cos_le_one x
  | one =>
    rw [z_succ, j_zero, sinc_of_ne_zero hx, mul_div_cancel₀ _ hx]
    simpa using abs_sin_le_one x
  | more n h _ =>
    rw [recurrence n hx]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2*n+1 : ℝ))]
    push_cast
    linarith [mul_le_of_le_one_right (by positivity : 0 ≤ (2*n+1 : ℝ)) (j_abs n x)]

theorem slope_abs (l : ℕ) (x : ℝ) : |slope l x| ≤ slopeBound l := by
  by_cases hx : x = 0
  · rw [hx, slope_at_zero, abs_zero]; unfold slopeBound; positivity
  unfold slope slopeBound
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (l+1 : ℝ))]
  linarith [z_abs l hx, mul_le_of_le_one_right (by positivity : 0 ≤ (l+1 : ℝ)) (j_abs l x)]

theorem scaled_radial_derivative (l : ℕ) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s => j l (s*x)) (slope l (r*x)/r) r := by
  by_cases hx : x = 0
  · simpa [hx] using hasDerivAt_const r (j l 0)
  have he := (derivative l (x := r*x) (mul_ne_zero hr.ne' hx)).1.comp r
    ((hasDerivAt_id' r).mul_const x)
  convert! he using 1
  field_simp

theorem quotient_estimate (l : ℕ) (x : ℝ) {a b : ℝ} (ha : 1/2 ≤ a) (hab : a < b) :
    |(j l (b*x) - j l (a*x))/(b-a)| ≤ 2*slopeBound l := by
  have hc : ContinuousOn (fun s => j l (s*x)) (Icc a b) := fun s hs =>
    (scaled_radial_derivative l x (show 0 < s by linarith [hs.1])).continuousAt.continuousWithinAt
  obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope (fun s => j l (s*x))
    (fun s => slope l (s*x)/s) hab hc (fun s hs =>
      scaled_radial_derivative l x (by linarith [hs.1]))
  have hcp : 0 < c := by linarith [hc'.1]
  rw [← he, abs_div, abs_of_pos hcp, div_le_iff₀ hcp]
  have hnn : 0 ≤ slopeBound l := by unfold slopeBound; positivity
  nlinarith [slope_abs l (c*x), hc'.1]

def quotient (l : ℕ) (x r : ℝ) := (j l (r*x) - j l x)/(r-1)

theorem quotient_abs (l : ℕ) (x : ℝ) {r : ℝ} (hr : 1/2 ≤ r) :
    |quotient l x r| ≤ 2*slopeBound l := by
  unfold quotient
  rcases lt_trichotomy r 1 with h | h | h
  · rw [← neg_div_neg_eq, neg_sub, neg_sub]
    simpa using quotient_estimate l x hr h
  · rw [h, sub_self, div_zero, abs_zero]; unfold slopeBound; positivity
  · simpa using quotient_estimate l x (by norm_num) h

theorem quotient_tendsto (l : ℕ) (x : ℝ) :
    Tendsto (quotient l x) (𝓝[≠] 1) (𝓝 (slope l x)) := by
  have he : quotient l x = _root_.slope (fun r => j l (r*x)) 1 := by
    funext r
    simp [quotient, slope_def_field]
  rw [he]
  exact (radial_derivative l x).tendsto_slope

theorem mean_square_derivative {A : Set Torus} (hA : MeasurableSet A)
    (hd : 0 < density A) (p : ℝ) (l : ℕ) :
    Tendsto (fun r => ∑' n, weight A n *
      (quotient l (radius p n) r - slope l (radius p n))^2) (𝓝[≠] 1) (𝓝 0) := by
  let f := fun (r : ℝ) (n : Mode) => weight A n *
    (quotient l (radius p n) r - slope l (radius p n))^2
  have ht (n : Mode) : Tendsto (fun r => f r n) (𝓝[≠] 1) (𝓝 0) := by
    simpa [f] using (((quotient_tendsto l (radius p n)).sub_const
      (slope l (radius p n))).pow 2).const_mul (weight A n)
  have he : ∀ᶠ r : ℝ in 𝓝[≠] 1, ∀ n : Mode,
      ‖f r n‖ ≤ weight A n * (3*slopeBound l)^2 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show (1 : ℝ)/2 < 1 by norm_num))] with r hr
    intro n
    have hh := quotient_abs l (radius p n) hr.le
    have he := slope_abs l (radius p n)
    have h := abs_sub (quotient l (radius p n) r) (slope l (radius p n))
    unfold f
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (weight_nonneg _ _) (sq_nonneg _))]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg _ _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
  simpa using tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => 0)
    ((weight_sum hA hd).summable.mul_right ((3*slopeBound l)^2)) ht he

end Track175.Bessel
