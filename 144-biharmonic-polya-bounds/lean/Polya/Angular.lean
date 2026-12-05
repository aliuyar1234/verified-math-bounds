import Polya.Radial
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set
namespace Polya

/-- Angles may have arbitrary occupation. Angular averaging uses a probability
measure and Fubini, and only the positive energy half-line contributes. -/
theorem angular_occupation_bound {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] (n l : ℕ) (hn : 2 ≤ n) (hl : 2 ≤ l)
    (F : ℝ → S → ℝ) :
    let p : ℝ := n/(2*(l:ℝ))
    let μ := (volume.restrict (Ioi (0:ℝ))).prod ν
    let G := fun z : ℝ × S => p*z.1^(p-1)*F z.1 z.2
    let M := ∫ z, G z ∂μ
    Integrable G μ → Integrable (fun z => z.1*G z) μ →
    (∀ t, 0 < t → Integrable (F t) ν) →
    (∀ t, 0 < t → ∀ᵐ θ ∂ν, 0 ≤ F t θ ∧ F t θ ≤ min 1 (1/t)) →
    (∫ z, z.1*G z ∂μ) ≤ M → 0 < M →
    p/(p+1)*(1+8/(33*(2*p+1)^2)) ≤ M^(-(1/p)) := by
  intro p μ G M hi hiE hslice hc henergy hM
  let f := fun t => ∫ θ, F t θ ∂ν
  let g := fun t : ℝ => p*t^(p-1)*f t
  have a (t : ℝ) : (∫ θ, G (t,θ) ∂ν) = g t := by
    dsimp [G,g,f]; rw [integral_const_mul]
  have b (t : ℝ) : (∫ θ, t*G (t,θ) ∂ν) = t*g t := by rw [integral_const_mul,a]
  have H : IntegrableOn g (Ioi 0) := by simpa only [IntegrableOn,a] using hi.integral_prod_left
  have E : IntegrableOn (fun t => t*g t) (Ioi 0) := by simpa only [IntegrableOn,b] using hiE.integral_prod_left
  have hm : M = ∫ t in Ioi (0:ℝ), g t := by
    dsimp [M]; rw [integral_prod G hi]; simp_rw [a]
  have he : (∫ z, z.1*G z ∂μ) = ∫ t in Ioi (0:ℝ), t*g t := by
    rw [integral_prod _ hiE]; simp_rw [b]
  have hcap (t : ℝ) (ht : 0 < t) : 0 ≤ f t ∧ f t ≤ min 1 (1/t) := by
    refine ⟨integral_nonneg_of_ae ((hc t ht).mono fun _ h => h.1), ?_⟩
    have H' := integral_mono_ae (hslice t ht) (integrable_const (min 1 (1/t)))
      ((hc t ht).mono fun _ h => h.2)
    simpa [f] using H'
  rw [hm]
  exact (polyharmonic_closed_form_bound n l hn hl f H E hcap
    (he ▸ hm ▸ henergy) (hm ▸ hM)).1

end Polya

