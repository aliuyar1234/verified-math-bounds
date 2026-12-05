import Dobrowolski.TraceField

namespace Dobrowolski.OrbitDescent

open Finset Polynomial TraceOrbit

/-- Taking products of torsion classes preserves conjugacy with the inverse. -/
theorem inverse_classProduct {z : K} (hr : IsConjRoot ℚ z⁻¹ z) :
    IsConjRoot ℚ (classProduct z z)⁻¹ (classProduct z z) := by
  classical
  have invmem {u : K} (hu : u ∈ conjugates z) : u⁻¹ ∈ conjugates z := by
    obtain ⟨σ,rfl⟩ := (mem_conjugates.mp hu).exists_algEquiv
    rw [← map_inv₀,mem_conjugates]
    exact (isConjRoot_of_algEquiv' _ σ).trans hr
  have he : (torsionClass z z).image (fun u => u⁻¹) = torsionClass z z⁻¹ := by
    ext x
    rw [mem_image,mem_torsionClass]
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨hc,n,hn,hh⟩ := mem_torsionClass.mp hu
      exact ⟨invmem hc,n,hn,by simp only [inv_pow,hh]⟩
    · rintro ⟨hc,n,hn,hh⟩
      refine ⟨x⁻¹,mem_torsionClass.mpr ⟨invmem hc,n,hn,?_⟩,inv_inv _⟩
      simpa only [inv_pow,inv_inv] using congrArg Inv.inv hh
  have hprod : classProduct z z⁻¹ = (classProduct z z)⁻¹ := by
    unfold classProduct
    rw [← he,Finset.prod_image inv_injective.injOn]
    exact Finset.prod_inv_distrib (fun x : K => x)
  obtain ⟨σ,hσ⟩ := hr.exists_algEquiv
  have hh := map_classProduct σ z z
  rw [hσ,hprod] at hh
  exact hh ▸ isConjRoot_of_algEquiv' _ σ

/-- The descended reciprocal polynomial still has a nonzero nontorsion
root and reciprocal symmetry. It has even degree at least two. -/
theorem descend_reciprocal {P : Polynomial ℤ} (hi : Irreducible P) (hm : P.Monic)
    (hr : P=P.reverse) (hnt : HasNontorsionRoot P) :
    ∃ z : K, IsIntegral ℤ z ∧ z≠0 ∧ (∀ n : ℕ, 0<n → z^n≠1) ∧ IsConjRoot ℚ z⁻¹ z ∧
      PowerSeparated (minpoly ℤ z) ∧ mahlerMeasure (minpoly ℤ z)=mahlerMeasure P ∧
      2 ≤ (minpoly ℤ z).natDegree ∧ (minpoly ℤ z).natDegree ≤ P.natDegree := by
  obtain ⟨w,hw,hnw,htw⟩ := hnt
  have hwint : IsIntegral ℤ w := ⟨P,hm,hw⟩
  let z : K := ⟨w,mem_algebraicClosure_iff'.mpr (hwint.tower_top (A := ℚ))⟩
  have hzval : (algebraMap K ℂ) z=w := rfl
  have hzroot : aeval z P = 0 := by
    apply (algebraMap K ℂ).injective
    rw [← aeval_algebraMap_apply,hzval,hw,map_zero]
  have hz : IsIntegral ℤ z := ⟨P,hm,hzroot⟩
  have hnz : z≠0 := fun h => hnw (congrArg (algebraMap K ℂ) h)
  have htz : ∀ n : ℕ, 0<n → z^n≠1 := by
    intro n hn h
    apply htw n hn
    simpa only [map_pow,hzval,map_one] using congrArg (algebraMap K ℂ) h
  have hp : P = minpoly ℤ z := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (IsFractionRing.injective ℤ ℚ)
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz]
    exact minpoly.eq_of_irreducible_of_monic ((hm.irreducible_iff_irreducible_map_fraction_map).mp hi)
      (by rw [aeval_map_algebraMap,hzroot]) (hm.map _)
  let y := classProduct z z
  have hy : IsIntegral ℤ y := classProduct_integral hz
  have hyz : y≠0 := classProduct_ne_zero hnz
  have hyn : ∀ n : ℕ, 0<n → y^n≠1 := classProduct_nontorsion htz
  have hyr := inverse_classProduct (inverse_conjugate hz hnz (hp ▸ hr))
  change IsConjRoot ℚ y⁻¹ y at hyr
  have hdegree := trace_degree hy hyr hyz hyn
  have hpositive := minpoly.natDegree_pos (trace_integral hy hyr)
  have hdeg := degree_classProduct hz
  have hsize : 0 < (torsionClass z z).card := card_pos.mpr
    ⟨z,mem_torsionClass.mpr ⟨mem_conjugates.mpr rfl,1,by decide,rfl⟩⟩
  exact ⟨y,hy,hyz,hyn,hyr,descended_separated hz hnz htz,hp ▸ measure_classProduct hz hnz,
    by omega,hp ▸ hdeg ▸ Nat.le_mul_of_pos_right _ hsize⟩

end Dobrowolski.OrbitDescent
