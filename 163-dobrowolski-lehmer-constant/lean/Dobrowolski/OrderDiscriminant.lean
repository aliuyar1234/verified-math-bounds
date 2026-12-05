import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Dobrowolski.DeterminantFactors
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

namespace Dobrowolski.OrderDiscriminant

open NumberField Module Polynomial Finset

variable {K : Type*} [Field K] [NumberField K]

/-- Every basis of integral elements has discriminant equal to the field
discriminant times the square of a nonzero integer. -/
theorem integral_basis_index {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K)
    (hi : ∀ i, IsIntegral ℤ (b i)) :
    ∃ n : ℤ, n ≠ 0 ∧ Algebra.discr ℚ b = (n:ℚ)^2*(NumberField.discr K:ℚ) := by
  classical
  let e := (integralBasis K).indexEquiv b
  let B := (integralBasis K).reindex e
  have hh (i j : ι) : IsIntegral ℤ (B.toMatrix b i j) := by
    let x : 𝓞 K := ⟨b j,hi j⟩
    change IsIntegral ℤ (((integralBasis K).reindex e).repr (algebraMap (𝓞 K) K x) i)
    simp only [Basis.repr_reindex_apply,NumberField.integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (IsIntegral.det hh)
  have he : Algebra.discr ℚ b = (n:ℚ)^2*(NumberField.discr K:ℚ) := by
    conv_lhs => rw [← B.toMatrix_map_vecMul b,Algebra.discr_of_matrix_vecMul]
    rw [← hn,NumberField.coe_discr]
    simp only [B,Basis.coe_reindex,Algebra.discr_reindex,eq_intCast]
  refine ⟨n,?_,he⟩
  intro hn0
  exact Algebra.discr_not_zero_of_basis ℚ b (by simpa [hn0] using he)

private theorem basis_polynomial {ι : Type*} [Fintype ι] (p : PowerBasis ℚ K)
    (e : ι ≃ (K →ₐ[ℚ] ℂ)) :
    (minpoly ℚ p.gen).map (algebraMap ℚ ℂ) = rootProduct univ (fun i => e i p.gen) := by
  classical
  let q := (minpoly ℚ p.gen).map (algebraMap ℚ ℂ)
  have hsep : (minpoly ℚ p.gen).Separable := Algebra.IsSeparable.isSeparable ℚ p.gen
  have hn : q.roots.Nodup := nodup_roots hsep.map
  let roots := q.roots.toFinset
  let f : ι ≃ ↥roots := e.trans (p.liftEquiv'.trans
    (Equiv.subtypeEquivRight (fun v => (Multiset.mem_toFinset).symm)))
  have he (i : ι) : (f i : ℂ) = e i p.gen := rfl
  change q = _
  rw [(IsAlgClosed.splits q).eq_prod_roots_of_monic ((minpoly.monic p.isIntegral_gen).map _)]
  have hs : q.roots = roots.val := (Multiset.dedup_eq_self.mpr hn).symm
  rw [hs]
  change (∏ v ∈ roots, (X-C v)) = _
  rw [Finset.prod_subtype roots (fun _ => Iff.rfl)]
  exact (f.prod_comp (fun v : roots => (X-C (v:ℂ)))).symm

/-- The absolute discriminant of the minimal polynomial in a power basis
equals the absolute discriminant of that basis. -/
theorem basis_polynomial_discr (p : PowerBasis ℚ K) :
    ‖((minpoly ℚ p.gen).map (algebraMap ℚ ℂ)).discr‖ = |((Algebra.discr ℚ p.basis : ℚ):ℝ)| := by
  classical
  let e : Fin p.dim ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,AlgHom.card,PowerBasis.finrank p])
  let z (i : Fin p.dim) := e i p.gen
  have h := Algebra.discr_powerBasis_eq_prod' ℚ ℂ p e
  have hv := congrArg norm h
  simp only [eq_ratCast,Complex.norm_ratCast,norm_prod,norm_neg,norm_mul] at hv
  rw [hv,basis_polynomial p e,rootProduct_discriminant]
  rw [prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun i j => ‖z i-z j‖)]
  apply prod_congr rfl
  intro i _
  rw [← prod_ite_mem_eq ({i}ᶜ : Finset (Fin p.dim))]
  apply prod_congr rfl
  intro j _
  by_cases h : i=j
  · subst j; simp
  · simp [h,Ne.symm h,z,norm_sub_rev (e i p.gen) (e j p.gen)]

/-- A root-discriminant floor proved for the ring of integers applies to
the integer minimal polynomial of any integral generator of the field. -/
theorem field_discr_le_minpoly (p : PowerBasis ℚ K) (hi : IsIntegral ℤ p.gen) :
    |(NumberField.discr K:ℝ)| ≤ ‖((minpoly ℤ p.gen).map (Int.castRingHom ℂ)).discr‖ := by
  have he : (minpoly ℤ p.gen).map (Int.castRingHom ℂ) =
      (minpoly ℚ p.gen).map (algebraMap ℚ ℂ) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi,Polynomial.map_map]
    congr 1
  obtain ⟨n,hn,hh⟩ := integral_basis_index p.basis (fun i => p.basis_eq_pow i ▸ hi.pow i.val)
  rw [he,basis_polynomial_discr,hh]
  push_cast
  rw [abs_mul,abs_pow]
  apply le_mul_of_one_le_left (abs_nonneg _)
  have h : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  exact one_le_pow₀ h

end Dobrowolski.OrderDiscriminant
