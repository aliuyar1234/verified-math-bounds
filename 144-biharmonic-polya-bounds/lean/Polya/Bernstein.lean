import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

open MeasureTheory Set

namespace Polya

def bern (d j : ℕ) (u : ℝ) : ℝ := d.choose j * u^j * (1-u)^(d-j)

theorem bern_nonneg {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) (d j : ℕ) :
    0 ≤ bern d j u := by unfold bern; positivity [sub_nonneg.mpr hv]

theorem bern_sum (d : ℕ) (u : ℝ) : ∑ j ∈ Finset.range (d+1), bern d j u = 1 := by
  simpa [bern, mul_comm, mul_assoc, mul_left_comm] using (add_pow u (1-u) d).symm

noncomputable def control4 (p h : ℕ) (a step : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (min h p+1), ((h.choose j:ℝ)*p.choose j/(4:ℕ).choose j) *
    a^(p-j)*step^j

theorem bernstein_monomial {p : ℕ} (hp : p ≤ 4) (a step u : ℝ) :
    (a+step*u)^p = ∑ j : Fin 5, bern 4 j u * control4 p j a step := by
  interval_cases p <;>
    norm_num [Fin.sum_univ_succ, bern, control4, Finset.sum_range_succ, Nat.choose] <;> ring

/-- Homogeneous coordinates avoid endpoint divisions. Inputs are padded at the
outside controls, whose interpolation weights vanish. -/
theorem bernstein_interpolate (L R : ℕ → ℝ) (u : ℝ) :
    (1-u)*(∑ j : Fin 5, bern 4 j u * L j) + u*(∑ j : Fin 5, bern 4 j u * R j) =
    ∑ h : Fin 6, bern 5 h u *
      (((5-(h:ℕ):ℕ):ℝ)/5*L (min h.val 4) + (h:ℝ)/5*R (h.val-1)) := by
  norm_num [Fin.sum_univ_succ, bern, Nat.choose]
  ring

theorem bernstein_support {d : ℕ} {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1)
    (x U : ℕ → ℝ) (h : ∀ j ≤ d, x j ≤ U j) :
    ∑ j ∈ Finset.range (d+1), bern d j u * x j ≤
    ∑ j ∈ Finset.range (d+1), bern d j u * U j := by
  apply Finset.sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_left (h _ (by simpa using hj)) (bern_nonneg hu hv d j)

/-- Global trace and transition tests give the first integral comparison. The
finite and tail bounds can be verified pointwise on any measurable partition. -/
theorem dual_cell_envelope {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (S : Set α) (hS : MeasurableSet S) (H A D E : α → ℝ) (M ε : ℝ)
    (hH : Integrable H μ) (hA : IntegrableOn A S μ) (hD : IntegrableOn D S μ)
    (hE : Integrable E μ) (hEn : 0 ≤ᵐ[μ] E)
    (hGlobal : M ≤ ∫ x, H x ∂μ) (hEnergy : (∫ x, E x ∂μ) ≤ M)
    (hFinite : ∀ᵐ x ∂μ.restrict S, H x ≤ A x + D x)
    (hTail : ∀ᵐ x ∂μ.restrict Sᶜ, H x ≤ ε*E x) (hε : 0 ≤ ε) (hlt : ε < 1) :
    M ≤ ((∫ x in S, A x ∂μ)+(∫ x in S, D x ∂μ))/(1-ε) := by
  have hf := integral_mono_ae hH.integrableOn (hA.add hD) hFinite
  have ht := integral_mono_ae hH.integrableOn (hE.integrableOn.const_mul ε) hTail
  change (∫ x in S, H x ∂μ) ≤ ∫ x in S, A x + D x ∂μ at hf
  rw [integral_add hA hD] at hf
  rw [integral_const_mul] at ht
  have hsub := setIntegral_le_integral (s := Sᶜ) hE hEn
  have hsplit := integral_add_compl hS hH
  apply (le_div_iff₀ (by linarith)).2
  nlinarith only [hGlobal, hsplit, hf, ht, mul_le_mul_of_nonneg_left (hsub.trans hEnergy) hε]

end Polya

