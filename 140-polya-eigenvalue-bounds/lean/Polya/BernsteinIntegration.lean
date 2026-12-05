import Polya.R1Majorant
import Polya.BernsteinBounds

noncomputable section
namespace Polya.Bernstein
open MeasureTheory intervalIntegral

def w0 (l u r : ℝ) := ((u-r)/(u-l))^2
def w1 (l u r : ℝ) := 2*((u-r)/(u-l))*((r-l)/(u-l))
def w2 (l u r : ℝ) := ((r-l)/(u-l))^2

theorem bernstein_weights {l r u : ℝ} (hl : l ≤ r) (hu : r ≤ u) (hlt : l < u) :
    0 ≤ w0 l u r ∧ 0 ≤ w1 l u r ∧ 0 ≤ w2 l u r ∧
    w0 l u r + w1 l u r + w2 l u r = 1 ∧
    l*w0 l u r + ((l+u)/2)*w1 l u r + u*w2 l u r = r ∧
    l^2*w0 l u r + l*u*w1 l u r + u^2*w2 l u r = r^2 := by
  dsimp [w0,w1,w2]
  refine ⟨sq_nonneg _,mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hlt.le)))
    (div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hlt.le)),sq_nonneg _,?_,?_,?_⟩ <;>
    field_simp [sub_ne_zero.mpr hlt.ne'] <;> ring

/-- An affine Gram tested against either linear Bernstein factor. -/
theorem affine_gram_split {l u r : ℝ} (hlt : l<u) (v q : ℝ) :
    (u-r)/(u-l)*(v+r*q) = w0 l u r*(v+l*q)+w1 l u r/2*(v+u*q) ∧
    (r-l)/(u-l)*(v+r*q) = w1 l u r/2*(v+l*q)+w2 l u r*(v+u*q) := by
  dsimp [w0,w1,w2]
  constructor <;> field_simp [sub_ne_zero.mpr hlt.ne'] <;> ring

private theorem quadratic_integral (n : ℕ) (hn : 0<n) (l u A B C : ℚ) :
    (∫ r in (l:ℝ)..(u:ℝ), (n:ℝ)*r^(n-1)*((A:ℝ)+(B:ℝ)*r+(C:ℝ)*r^2)) =
      ((A*R1.moment n 0 l u+B*R1.moment n 1 l u+C*R1.moment n 2 l u:ℚ):ℝ) := by
  let f := fun (i : ℕ) (r : ℝ) => (n:ℝ)*r^(n-1)*r^i
  have int (i : ℕ) (v : ℝ) : IntervalIntegrable (fun r => v*f i r) volume (l:ℝ) (u:ℝ) := by
    apply Continuous.intervalIntegrable; unfold f; fun_prop
  have val (i : ℕ) : (∫ r in (l:ℝ)..(u:ℝ), f i r) = (R1.moment n i l u:ℝ) := by
    rw [R1.radial_monomial n i hn]; unfold R1.moment; push_cast; rfl
  have id (r : ℝ) : (n:ℝ)*r^(n-1)*((A:ℝ)+(B:ℝ)*r+(C:ℝ)*r^2) =
      (A:ℝ)*f 0 r+(B:ℝ)*f 1 r+(C:ℝ)*f 2 r := by dsimp [f]; ring
  simp_rw [id]
  rw [intervalIntegral.integral_add ((int 0 A).add (int 1 B)) (int 2 C),
    intervalIntegral.integral_add (int 0 A) (int 1 B)]
  simp only [intervalIntegral.integral_const_mul,val]
  push_cast
  ring

/-- The three rational volumes used by the numerical acceptance test are
the exact integrals of the positive Bernstein weights. -/
theorem bin_volumes_exact (n : ℕ) (hn : 0<n) (l u : ℚ) (hlt : l<u) :
    (∫ r in (l:ℝ)..(u:ℝ), (n:ℝ)*r^(n-1)*w0 l u r) = ((binVolumes n l u)[0]!:ℝ) ∧
    (∫ r in (l:ℝ)..(u:ℝ), (n:ℝ)*r^(n-1)*w1 l u r) = ((binVolumes n l u)[1]!:ℝ) ∧
    (∫ r in (l:ℝ)..(u:ℝ), (n:ℝ)*r^(n-1)*w2 l u r) = ((binVolumes n l u)[2]!:ℝ) := by
  let H := (u-l)^2
  have huv : (u:ℝ)-(l:ℝ)≠0 := sub_ne_zero.mpr (by exact_mod_cast hlt.ne')
  have e0 (r : ℝ) : w0 l u r = ((u^2/H:ℚ):ℝ)+((-2*u/H:ℚ):ℝ)*r+((1/H:ℚ):ℝ)*r^2 := by
    dsimp [w0,H]; push_cast; field_simp <;> ring
  have e1 (r : ℝ) : w1 l u r = ((-2*l*u/H:ℚ):ℝ)+((2*(l+u)/H:ℚ):ℝ)*r+((-2/H:ℚ):ℝ)*r^2 := by
    dsimp [w1,H]; push_cast; field_simp <;> ring
  have e2 (r : ℝ) : w2 l u r = ((l^2/H:ℚ):ℝ)+((-2*l/H:ℚ):ℝ)*r+((1/H:ℚ):ℝ)*r^2 := by
    dsimp [w2,H]; push_cast; field_simp <;> ring
  simp_rw [e0,e1,e2,quadratic_integral n hn]
  simp [binVolumes,H,div_eq_mul_inv]
  push_cast
  constructor
  · ring
  constructor <;> ring

end Polya.Bernstein

