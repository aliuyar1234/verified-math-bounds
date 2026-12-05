import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

namespace Grothendieck

noncomputable def taylorCoefficient (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0

/-- Antisymmetrization selects all the odd Taylor coefficients without requiring
a separate identity theorem for the complex continuation. -/
theorem oddTaylor_hasSum {f : ℂ → ℂ} {R : ℝ} (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    {z : ℂ} (hz : ‖z‖ < R) :
    HasSum (fun k : ℕ => taylorCoefficient f (2*k+1)*z^(2*k+1)) ((f z-f (-z))/2) := by
  have series (w : ℂ) (hw : ‖w‖ < R) :
      HasSum (fun k => taylorCoefficient f k * w^k) (f w) := by
    have hh := Complex.hasSum_taylorSeries_on_ball hf (show w ∈ Metric.ball 0 R by simpa using hw)
    convert! hh using 1
    funext k
    simp only [taylorCoefficient, smul_eq_mul, sub_zero]
    ring
  let g (n : ℕ) := (taylorCoefficient f n*z^n - taylorCoefficient f n*(-z)^n)/2
  have hg : HasSum g ((f z-f (-z))/2) :=
    ((series z hz).sub (series (-z) (by simpa using hz))).div_const 2
  have he (k : ℕ) : g (2*k) = 0 := by simp [g, pow_mul]
  have ho (k : ℕ) : g (2*k+1) = taylorCoefficient f (2*k+1)*z^(2*k+1) := by
    simp [g,pow_succ,pow_mul]
  have hs : Summable (fun k : ℕ => g (2*k+1)) :=
    hg.summable.comp_injective (fun i j (hh : 2*i+1=2*j+1) => by omega)
  have hzero : HasSum (fun k : ℕ => g (2*k)) 0 := by simp only [he]; exact hasSum_zero
  have hall := hzero.even_add_odd hs.hasSum
  rw [zero_add] at hall
  rw [← hall.unique hg]
  simpa only [ho] using hs.hasSum

end Grothendieck
