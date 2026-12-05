import DiffBases.Thickening
import DiffBases.ContinuousFourier
import DiffBases.FiniteLeech

open MeasureTheory Set

namespace DiffBases

/-- An upper bound for densities gives a strict bound for every finite basis. -/
theorem basis_bound_of_density_bound {C : ℝ} (hC : 0 < C)
    (h : ∀ (f : ℝ → ℝ), Measurable f → (∀ x, 0 ≤ f x) → (∫ x, f x = 1) → Integrable f →
      ∀ m : ℝ, (∀ t ∈ Icc (-1 : ℝ) 1, m ≤ ∫ x, f x*f (x+t)) → m < 1/C)
    {n : ℕ} (hn : 1 ≤ n) {A : Finset ℤ} (hc : Covers n A) :
    C*n < (A.card : ℝ)^2 := by
  obtain ⟨f,hm,hnn,hi,hf,hfloor⟩ := thickened_basis hn hc
  have hcard : 0 < (A.card : ℝ) := by exact_mod_cast (hc.nonempty hn).card_pos
  have h' := (div_lt_div_iff₀ (sq_pos_of_pos hcard) hC).mp (h f hm hnn hi hf _ hfloor)
  linarith

/-- The diameter allowance for thickening suffices for every restricted ruler,
using the finite Fourier estimate below its cutoff. -/
theorem restricted_bound_of_density_bound
    (h : ∀ (f : ℝ → ℝ), Measurable f → (∀ x, 0 ≤ f x) → (∫ x, f x = 1) → Integrable f →
      Function.support f ⊆ Icc (0 : ℝ) (1001/1000) → ∀ m : ℝ,
      (∀ t ∈ Icc (-1 : ℝ) 1, m ≤ ∫ x, f x*f (x+t)) → m < 10000/24347)
    (n : ℕ) (hn : 1 ≤ n) (A : Finset ℤ) (hs : ∀ a ∈ A, 0 ≤ a ∧ a ≤ n)
    (hc : Covers n A) :
    (24347 : ℝ)*n < 10000*(A.card : ℝ)^2 := by
  by_cases hn' : n ≤ 5229
  · exact restricted_ruler_lower_bound_upto hn hn' hc
  obtain ⟨f,hm,h0,hi,hf,hfloor,hsupp⟩ := thickened_basis_with_support hn hc
  have hnR : (1000 : ℝ) ≤ n := by exact_mod_cast (show 1000 ≤ n by omega)
  have hnpos : 0 < (n : ℝ) := by linarith
  have hcard : 0 < (A.card : ℝ) := by exact_mod_cast (hc.nonempty hn).card_pos
  have hdiam : Function.support f ⊆ Icc (0 : ℝ) (1001/1000) := by
    refine (hsupp hs).trans (Set.Icc_subset_Icc_right ?_)
    have hfrac : 1/(n:ℝ) ≤ 1/1000 := by
      apply (div_le_div_iff₀ hnpos (by norm_num : (0:ℝ)<1000)).mpr
      linarith
    linarith
  have hz := (div_lt_div_iff₀ (sq_pos_of_pos hcard) (by norm_num : (0:ℝ)<24347)).mp
    (h f hm h0 hi hf hdiam _ hfloor)
  linarith

theorem floor_ae_of_everywhere {f : ℝ → ℝ} {m : ℝ}
    (h : ∀ t ∈ Icc (-1 : ℝ) 1, m ≤ ∫ x, f x * f (x+t)) :
    ∀ᵐ t ∂volume.restrict (Icc (-1 : ℝ) 1), m ≤ ∫ x, f x*f (x+t) :=
  (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall h)

theorem autocorrelation_leech_upper_bound {f : ℝ → ℝ}
    (hf : Integrable f) (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1) {m : ℝ}
    (hfloor : ∀ᵐ t ∂volume.restrict (Icc (-1 : ℝ) 1), m ≤ ∫ x, f x*f (x+t)) :
    m < (1000000000000 : ℝ)/2434467256421 := by
  obtain ⟨θ,hθ,_,_,hv⟩ := leech_trial_angle
  have h := continuous_leech_test hf hnn hi hθ hfloor
  by_cases hm : 0 < m
  · have := mul_lt_mul_of_pos_left hv hm
    linarith
  · linarith

end DiffBases
