import Grothendieck.CircleTail
import Grothendieck.OddTaylor

open MeasureTheory ContinuousMap Metric

namespace Grothendieck

/-- A bound on the actual function along one circle controls all its Taylor
coefficients beyond a finite index. -/
theorem analytic_hardy_tail {f : ℂ → ℂ} {r R M : ℝ} (hr : 1<r) (hR : r<R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hM : ∀ z ∈ sphere (0:ℂ) r, ‖f z‖ ≤ M) (N : ℕ) :
    Summable (fun k : ℕ => ‖taylorCoefficient f (k+N)‖) ∧
    ∑' k : ℕ, ‖taylorCoefficient f (k+N)‖ ≤ Real.sqrt (M^2*((r⁻¹^N)^2/(1-(r⁻¹)^2))) := by
  let c := taylorCoefficient f
  have hr0 : 0<r := by linarith
  have series (z : ℂ) (hz : ‖z‖<R) : HasSum (fun n : ℕ => c n*z^n) (f z) := by
    have hh := Complex.hasSum_taylorSeries_on_ball hf (show z∈ball 0 R by simpa using hz)
    convert! hh using 1
    funext j
    simp only [c,taylorCoefficient,smul_eq_mul,sub_zero]
    ring
  have hfou (n : ℤ) (x : AddCircle (1:ℝ)) : ‖fourier n x‖=1 := Circle.norm_coe _
  have fpower (n : ℕ) (x : AddCircle (1:ℝ)) : fourier (n:ℤ) x=(fourier 1 x)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,fourier_add,ih,pow_succ]
  let term (j : ℕ) : C(AddCircle (1:ℝ),ℂ) := (c j*(r:ℂ)^j) • fourier (j:ℤ)
  have summ : Summable term := by
    apply (series (r:ℂ) (by simpa [abs_of_pos hr0] using hR)).summable.norm.of_norm_bounded
    intro n
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    simp [term]
  let b := ∑' n, term n
  have bv (x : AddCircle (1:ℝ)) : b x = f ((r:ℂ)*fourier 1 x) := by
    have hh := (ContinuousMap.evalCLM ℂ x).hasSum summ.hasSum
    have hh' : HasSum (fun n => term n x) (b x) := hh
    apply hh'.unique
    have hx : ‖(r:ℂ)*fourier 1 x‖ < R := by simpa [norm_mul,hfou,abs_of_pos hr0] using hR
    convert! series _ hx using 1
    funext n
    simp [term,fpower,mul_pow,mul_assoc]
  apply hardy_tail_of_circle_series b hr N summ.hasSum
  have hb (x : AddCircle (1:ℝ)) : ‖b x‖^2 ≤ M^2 := by
    rw [bv]
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply hM
    simp [abs_of_pos hr0]
  have hi := integral_mono_of_nonneg (μ := AddCircle.haarAddCircle (T:=1))
    (ae_of_all _ (fun x => sq_nonneg ‖b x‖)) (integrable_const (M^2)) (ae_of_all _ hb)
  simpa using hi

end Grothendieck
