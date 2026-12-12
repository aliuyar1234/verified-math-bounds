module

public import Track175.ZonalSpan
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Reflection across a meridian removes odd powers of the transverse
coordinate. This proves the degree bound without a choice of azimuth. -/
noncomputable section
namespace Track175.Rotation
open Legendre MeasureTheory Set Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000

def transv (t : ℝ) := √(1-t^2)

theorem transv_sq {t : ℝ} (h : |t| ≤ 1) : transv t ^ 2 = 1-t^2 := by
  apply sq_sqrt
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  linarith

def evenP (a b : ℝ) (n : ℕ) (t : ℝ) :=
  P (t*a + transv t*b) n + P (t*a - transv t*b) n

def oddP (a b : ℝ) (n : ℕ) (t : ℝ) :=
  transv t * (P (t*a + transv t*b) n - P (t*a - transv t*b) n)

theorem circle_deg (a b : ℝ) (n : ℕ) :
    Span n (evenP a b n) ∧ Span (n+1) (oddP a b n) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    exact ⟨(Span.constant 2).eqv (fun t _ => by simp [evenP,P]; norm_num),
      (Span.constant 0).eqv (fun t _ => by simp [oddP,P])⟩
  | one =>
    constructor
    · exact (Span.scale (2*a) (Span.leg 1 le_rfl)).eqv
        (fun t _ => by simp only [evenP,P]; ring)
    · apply (Span.scale (2*b) ((Span.constant 1).sub
        (Span.constant (n:=0) 1).timesX.timesX)).eqv
      intro t ht
      simp only [oddP,P]
      linear_combination -2 * b * transv_sq ht
  | more n h k =>
    have hp : (n:ℝ)+2 ≠ 0 := by positivity
    constructor
    · apply (Span.scale ((n:ℝ)+2)⁻¹ ((Span.scale (2*(n:ℝ)+3)
        ((Span.scale a k.1.timesX).add (Span.scale b k.2))).sub
        (Span.scale (n+1:ℝ) (h.1.mono (by omega))))).eqv
      intro t _
      simp only [evenP,oddP,P_step _ n]
      field_simp
      ring
    · have he := (k.1.mono (show n+1 ≤ n+1+1+1 by omega)).sub k.1.timesX.timesX
      apply (Span.scale ((n:ℝ)+2)⁻¹ ((Span.scale (2*(n:ℝ)+3)
        ((Span.scale a k.2.timesX).add (Span.scale b he))).sub
        (Span.scale (n+1:ℝ) (h.2.mono (by omega))))).eqv
      intro t ht
      simp only [evenP,oddP,P_step _ n]
      field_simp
      linear_combination -(2*(n:ℝ)+3) * b *
        (P (a*t + transv t*b) (n+1) + P (a*t - transv t*b) (n+1)) * transv_sq ht

theorem swap_cont {f : Group3 → Group3 → ℝ} (h : Continuous (Function.uncurry f)) :
    (∫ g, ∫ k, f g k ∂law ∂law) = ∫ k, ∫ g, f g k ∂law ∂law :=
  integral_integral_swap (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem Span.average {n : ℕ} {f : Group3 → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (h : ∀ g, Span n (f g)) : Span n (fun t => ∫ g, f g t ∂law) := by
  apply Span.of_coeff
  intro t ht
  have hc (k : ℕ) : Continuous (Function.uncurry (fun u g =>
      P (height u) k * f g (height u))) :=
    ((continuous_P k).comp (height_cont.comp continuous_fst)).mul
      (hf.comp (continuous_snd.prodMk (height_cont.comp continuous_fst)))
  have hi (k : ℕ) : Integrable (fun g => coeff (f g) k * P t k) law := by
    apply int_law
    unfold coeff
    apply Continuous.mul _ continuous_const
    apply Continuous.mul continuous_const
    have hh' : Continuous (Function.uncurry (fun g u => P (height u) k * f g (height u))) :=
      ((continuous_P k).comp (height_cont.comp continuous_snd)).mul
        (hf.comp (continuous_fst.prodMk (height_cont.comp continuous_snd)))
    have hh := continuous_parametric_integral_of_continuous (μ := law) hh' isCompact_univ
    simpa only [setIntegral_univ] using hh
  have eq (k : ℕ) : coeff (fun t => ∫ g, f g t ∂law) k * P t k =
      ∫ g, coeff (f g) k * P t k ∂law := by
    unfold coeff
    rw [integral_mul_const,integral_const_mul,← swap_cont (hc k)]
    simp_rw [integral_const_mul]
  simp_rw [eq]
  rw [← integral_finsetSum _ (fun k _ => hi k)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g => (h g).reproduce ht)

end Track175.Rotation
