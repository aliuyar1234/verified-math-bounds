module

public import Track175.ZonalSpan
public import Track175.Series

@[expose] public section

/-! Transfer estimates for arbitrary finite linear combinations of samples.
It suffices to bound the same combination on all phase-shifted cosines
with frequencies up to the stated bandwidth. -/
noncomputable section
namespace Track175.Interval
open Rotation MeasureTheory Real Legendre Bessel
set_option maxHeartbeats 550000

def Band (f : ℝ → ℝ) (d m : ℝ) :=
  ∀ (n : ℕ) (w t : Fin n → ℝ) (b : ℝ), 0 ≤ b →
    (∀ a c : ℝ, |a| ≤ d → |∑ i, w i * cos (a * t i + c)| ≤ b) →
      |∑ i, w i * f (t i)| ≤ m*b

namespace Band
variable {f g : ℝ → ℝ} {a b d m k : ℝ}

theorem mono (hf : Band f a m) (ha : a ≤ d) (hm : m ≤ k) : Band f d k := by
  intro n w t e he h
  exact (hf n w t e he fun u v hu => h _ _ (hu.trans ha)).trans
    (mul_le_mul_of_nonneg_right hm he)

theorem wave (c : ℝ) (ha : |a| ≤ d) : Band (fun t => cos (a*t+c)) d 1 := by
  intro n w t e _ h
  rw [one_mul]
  exact h _ _ ha

theorem zero : Band (fun _ => 0) d 0 := by
  intro n w t e _ _
  simp

theorem add (hf : Band f d m) (hg : Band g d k) : Band (fun x => f x + g x) d (m+k) := by
  intro n w t e he h
  simp only [mul_add,Finset.sum_add_distrib,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf n w t e he h) (hg n w t e he h))

theorem sub (hf : Band f d m) (hg : Band g d k) : Band (fun x => f x - g x) d (m+k) := by
  intro n w t e he h
  simp only [mul_sub,Finset.sum_sub_distrib,add_mul]
  exact (abs_sub _ _).trans (add_le_add (hf n w t e he h) (hg n w t e he h))

theorem scale (z : ℝ) (hf : Band f d m) : Band (fun x => z*f x) d (|z| *m) := by
  intro n w t e he h
  simp only [mul_left_comm _ z,← Finset.mul_sum,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf n w t e he h) (abs_nonneg _)

theorem product (hf : Band f a m) (hg : Band g b k) (hm : 0 ≤ m) :
    Band (fun x => f x * g x) (a+b) (m*k) := by
  intro n w t e he h
  have ha (u v : ℝ) (hu : |u| ≤ b) :
      |∑ i, (w i*f (t i)) * cos (u*t i + v)| ≤ m*e := by
    simp_rw [mul_right_comm (w _) (f _)]
    apply hf n (fun i => w i*cos (u*t i+v)) t e he
    intro x y hx
    have h₁ := h (x+u) (y+v) ((abs_add_le _ _).trans (add_le_add hx hu))
    have h₂ := h (x-u) (y-v) ((abs_sub _ _).trans (add_le_add hx hu))
    have heq (i : Fin n) : w i*cos (u*t i+v)*cos (x*t i+y) =
        (w i*cos ((x+u)*t i+(y+v)) + w i*cos ((x-u)*t i+(y-v))) / 2 := by
      rw [show (x+u)*t i+(y+v) = (x*t i+y)+(u*t i+v) by ring,
        show (x-u)*t i+(y-v) = (x*t i+y)-(u*t i+v) by ring,cos_add (x*t i+y) (u*t i+v),cos_sub (x*t i+y) (u*t i+v)]
      ring
    simp_rw [heq]
    rw [← Finset.sum_div,Finset.sum_add_distrib,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (div_le_iff₀ (by norm_num)).mpr
      ((abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring)))
  have hh := hg n (fun i => w i * f (t i)) t (m*e) (mul_nonneg hm he) ha
  simpa only [mul_assoc,mul_left_comm k m] using hh

theorem bessel (l : ℕ) (r : ℝ) : Band (fun t => j l (r*t)) |r| 1 := by
  intro n w t e he h
  let z (i : Fin n) (g : Group3) := w i * integrand (r*t i) l (height g)
  have hc (i : Fin n) : Integrable (z i) law :=
    int_law (continuous_const.mul ((integrand_cont _ _).comp height_cont))
  have hz (g : Group3) : ‖∑ i, z i g‖ ≤ e := by
    have hq := h (r*height g) (-(l:ℝ)*π/2) (by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (height_bound _))
    have hr (i : Fin n) : z i g = P (height g) l *
        (w i * cos (r*height g*t i + -(l:ℝ)*π/2)) := by
      unfold z integrand phase
      rw [show r*t i*height g-l*π/2 = r*height g*t i + -(l:ℝ)*π/2 by ring]
      ring
    simp_rw [hr]
    rw [← Finset.mul_sum,Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (bounded (height_bound _) _)).trans hq
  have hu := norm_integral_le_of_norm_le_const (μ := law) (Filter.Eventually.of_forall hz)
  rw [integral_finsetSum _ (fun i _ => hc i),probReal_univ,mul_one,Real.norm_eq_abs] at hu
  have hh (i : Fin n) : (∫ g, z i g ∂law) = w i * j l (r*t i) := by
    unfold z height
    rw [integral_const_mul,bessel_average norm_axis norm_axis]
  simpa only [hh,one_mul] using hu

end Band
end Track175.Interval
