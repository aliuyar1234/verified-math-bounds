module

public import Track175.Interval.RadialError

@[expose] public section

noncomputable section
namespace Track175.Interval.Exact
open Real Bessel
set_option maxHeartbeats 600000

theorem unit_arg (k : ℕ) : arg k 2 = k/2 := by
  rw [arg,show radius 2 = 1000 by decide]
  push_cast
  ring

theorem unit_error {k s c y l : ℕ} (hp : 0 < k) (hk : k ≤ 27248)
    (ht : trigCheck k s c) (hy : shellCheck k s c y) (hl : l ≤ 134) :
    |approx y l 2 - j l (k/2)| ≤ tol := by
  rw [← unit_arg]
  exact bessel_error hp hk ht hy le_rfl (by decide) hl

theorem cos_error {k s c : ℕ} (hk : k ≤ 27248) (ht : trigCheck k s c) :
    |(coord c 1000:ℝ)-U*cos (k/2)| ≤ 96000 := by
  have hh := (trig_error hk ht (show 1000 ≤ 3000 by decide)).2
  rwa [show ((1000:ℕ):ℝ)*(k/2000:ℝ) = k/2 by push_cast; ring] at hh

theorem slope_initial {k s c y : ℕ} (hk : k ≤ 27248) (ht : trigCheck k s c)
    (hy : shellCheck k s c y) :
    |approx y 0 1 + approx y 0 2 - cos (k/2)| ≤ drift := by
  have hc := cos_error hk ht
  simp only [shellCheck,Bool.and_eq_true,decide_eq_true_eq] at hy
  have he : |((entry y 0 1:ℝ)+entry y 0 2)*2^23 - coord c 1000| ≤ 2^27 := by
    simp only [entry,mul_zero,zero_add,coord]
    exact_mod_cast hy.1.1.2
  rw [abs_le] at he hc ⊢
  norm_num [U,approx,T,drift] at hc ⊢
  constructor <;> linarith

theorem slope_residual {k s c y l : ℕ} (hk : k ≤ 27248)
    (hy : shellCheck k s c y) (hl : l+1 ≤ 134) :
    |approx y (l+1) 1 + (((l:ℝ)+1)+1)*approx y (l+1) 2 -
      k/2 * approx y l 2| ≤ drift := by
  have hn : 135 ≤ rows k := by unfold rows; split <;> decide
  have he : |2000*((entry y (l+1) 1:ℝ) + (↑(l+1:ℕ):ℝ)*entry y (l+1) 2 + entry y (l+1) 2) -
      (k:ℝ)*1000*entry y l 2| ≤ 2^26 := by
    exact_mod_cast slope_step hk hy (show l+1 < rows k by omega)
  rw [abs_le] at he ⊢
  norm_num [approx,T,drift]
  push_cast at he
  constructor <;> linarith

def slopeTol : ℝ := 3/100000000

theorem slope_error {k s c y l : ℕ} (hp : 0 < k) (hk : k ≤ 27248)
    (ht : trigCheck k s c) (hy : shellCheck k s c y) (hl : l ≤ 134) :
    |approx y l 1 - Bessel.slope l (k/2)| ≤ slopeTol := by
  have hu := unit_error hp hk ht hy hl
  cases l with
  | zero =>
    have he := slope_initial hk ht hy
    rw [abs_le] at hu he ⊢
    norm_num [Bessel.slope,tol,drift,slopeTol] at hu he ⊢
    constructor <;> linarith
  | succ l =>
    have he := slope_residual hk hy hl
    have hv := unit_error hp hk ht hy (show l ≤ 134 by omega)
    have ha : (l:ℝ)+1+1 ≤ 135 := by
      have hh : (l:ℝ) ≤ 133 := by exact_mod_cast (show l ≤ 133 by omega)
      linarith
    have hb : (k:ℝ)/2 ≤ 13624 := by
      have hh : (k:ℝ) ≤ 27248 := by exact_mod_cast hk
      linarith
    have hm := mul_le_mul ha hu (abs_nonneg _) (by norm_num)
    have hn := mul_le_mul hb hv (abs_nonneg _) (by norm_num)
    rw [← abs_of_nonneg (by positivity : 0 ≤ (l:ℝ)+1+1), ← abs_mul,abs_le] at hm
    rw [← abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)/2), ← abs_mul,abs_le] at hn
    rw [abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)/2)] at hn
    rw [abs_le] at he ⊢
    norm_num [Bessel.slope,z_succ,tol,drift,slopeTol] at hm hn he ⊢
    constructor <;> linarith

end Track175.Interval.Exact
