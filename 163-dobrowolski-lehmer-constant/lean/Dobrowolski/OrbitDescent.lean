import Dobrowolski.Orbit
import Dobrowolski.RemainingCase
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Dynamics.PeriodicPts.Lemmas

namespace Dobrowolski.OrbitDescent

open Polynomial Finset
open scoped BigOperators

/-- All roots are viewed in the field of complex algebraic numbers. -/
abbrev K := ↥(algebraicClosure ℚ ℂ)

local instance : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ

noncomputable def conjugates (z : K) : Finset K := ((minpoly ℚ z).aroots K).toFinset

theorem mem_conjugates {x z : K} : x ∈ conjugates z ↔ IsConjRoot ℚ x z := by
  rw [conjugates, Multiset.mem_toFinset, ← isConjRoot_iff_mem_minpoly_aroots
    (Algebra.IsIntegral.isIntegral (R := ℚ) z)]
  exact ⟨IsConjRoot.symm, IsConjRoot.symm⟩

private theorem self_mem (z : K) : z ∈ conjugates z :=
  mem_conjugates.mpr rfl

/-- The quotient of two nonzero elements is torsion precisely when some
positive powers with the same exponent agree. -/
def CommonPower (x y : K) : Prop := ∃ n : ℕ, 0 < n ∧ x ^ n = y ^ n

private theorem refl_power (x : K) : CommonPower x x := ⟨1, by decide, rfl⟩

private theorem symm_power {x y : K} (h : CommonPower x y) : CommonPower y x := by
  obtain ⟨k, hk, hxy⟩ := h
  exact ⟨k, hk, hxy.symm⟩

private theorem trans_power {x y z : K} (a : CommonPower x y) (b : CommonPower y z) :
    CommonPower x z := by
  obtain ⟨n, hn, hxy⟩ := a
  obtain ⟨m, hm, hyz⟩ := b
  refine ⟨n*m, Nat.mul_pos hn hm, ?_⟩
  rw [pow_mul x, hxy, ← pow_mul, Nat.mul_comm, pow_mul y, hyz, pow_mul]

private theorem map_power (σ : K ≃ₐ[ℚ] K) (x y : K) :
    CommonPower (σ x) (σ y) ↔ CommonPower x y := by
  simp only [CommonPower, ← map_pow, σ.injective.eq_iff]

noncomputable def torsionClass (z x : K) : Finset K := by
  classical
  exact (conjugates z).filter (CommonPower · x)

theorem mem_torsionClass {v z x : K} :
    v ∈ torsionClass z x ↔ v ∈ conjugates z ∧ CommonPower v x := by
  classical
  exact mem_filter

noncomputable def classProduct (z x : K) : K := ∏ v ∈ torsionClass z x, v

private theorem map_mem (σ : K ≃ₐ[ℚ] K) (v z : K) :
    σ v ∈ conjugates z ↔ v ∈ conjugates z := by
  rw [mem_conjugates, mem_conjugates, isConjRoot_def, isConjRoot_def, minpoly.algEquiv_eq]

private theorem map_class (σ : K ≃ₐ[ℚ] K) (z x : K) :
    (torsionClass z x).map σ.toEquiv.toEmbedding = torsionClass z (σ x) := by
  ext v
  obtain ⟨v,rfl⟩ := σ.surjective v
  rw [Finset.mem_map_equiv]
  change σ.symm (σ v) ∈ torsionClass z x ↔ _
  rw [σ.symm_apply_apply, mem_torsionClass, mem_torsionClass, map_mem, map_power]

theorem map_classProduct (σ : K ≃ₐ[ℚ] K) (z x : K) :
    σ (classProduct z x) = classProduct z (σ x) := by
  simp [classProduct, ← map_class σ, Finset.prod_map]

theorem class_card_eq {z x : K} (hx : x ∈ conjugates z) :
    (torsionClass z x).card = (torsionClass z z).card := by
  obtain ⟨σ,rfl⟩ := (mem_conjugates.mp hx).exists_algEquiv
  rw [← map_class σ, card_map]

theorem product_conjugates (z : K) :
    (conjugates z).image (classProduct z) = conjugates (classProduct z z) := by
  classical
  ext y
  rw [mem_image, mem_conjugates, isConjRoot_iff_exists_algEquiv]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨σ,rfl⟩ := (mem_conjugates.mp hx).exists_algEquiv
    exact ⟨σ, map_classProduct ..⟩
  · rintro ⟨σ,rfl⟩
    exact ⟨σ z, (map_mem σ z z).mpr (self_mem z), (map_classProduct ..).symm⟩

private theorem product_power (z x : K) :
    ∃ k : ℕ, 0 < k ∧ (classProduct z x)^k = x^((torsionClass z x).card*k) := by
  simpa only [classProduct, Finset.prod_eq_multiset_prod, Multiset.map_id', Finset.card_val] using
    class_product_power (torsionClass z x).val x (fun v hv => (mem_torsionClass.mp hv).2)

private theorem eq_class_of_commonPower (z : K) {x y : K} (h : CommonPower x y) :
    torsionClass z x = torsionClass z y := by
  ext v
  simp only [mem_torsionClass]
  exact and_congr_right fun _ => ⟨(trans_power · h), (trans_power · (symm_power h))⟩

theorem classProduct_eq_iff {z x y : K} (hx : x ∈ conjugates z) (hy : y ∈ conjugates z) :
    classProduct z x = classProduct z y ↔ CommonPower x y := by
  constructor
  · intro h
    have hc : (torsionClass z x).Nonempty :=
      ⟨x, mem_torsionClass.mpr ⟨hx, refl_power x⟩⟩
    apply torsion_of_equal_class_products (torsionClass z x).val (torsionClass z y).val x y
      (card_pos.mpr hc) ((class_card_eq hx).trans (class_card_eq hy).symm)
    · simpa only [classProduct, Finset.prod_eq_multiset_prod, Multiset.map_id'] using h
    · exact fun _ hv => (mem_torsionClass.mp hv).2
    · exact fun _ hv => (mem_torsionClass.mp hv).2
  · intro h
    simp only [classProduct, eq_class_of_commonPower z h]

private theorem fiber_class {z y : K} (hy : y ∈ conjugates z) :
    (conjugates z).filter (fun x => classProduct z x = classProduct z y) = torsionClass z y := by
  ext x
  simp only [mem_filter, mem_torsionClass]
  exact and_congr_right fun hx => classProduct_eq_iff hx hy

theorem conjugate_count (z : K) :
    (conjugates z).card = (conjugates (classProduct z z)).card * (torsionClass z z).card := by
  classical
  rw [← product_conjugates, card_eq_sum_card_image (classProduct z) (conjugates z)]
  conv_rhs => rw [← Nat.nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro v hv
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  rw [fiber_class hy, class_card_eq hy]

theorem classProduct_integral {z : K} (hz : IsIntegral ℤ z) :
    IsIntegral ℤ (classProduct z z) := by
  apply IsIntegral.prod
  intro x hx
  obtain ⟨σ,rfl⟩ := (mem_conjugates.mp (mem_torsionClass.mp hx).1).exists_algEquiv
  exact map_isIntegral_int σ hz

private theorem conjugate_nz {z x : K} (hz : z ≠ 0) (hx : x ∈ conjugates z) : x ≠ 0 := by
  obtain ⟨σ,rfl⟩ := (mem_conjugates.mp hx).exists_algEquiv
  exact (_root_.map_ne_zero σ).mpr hz

theorem classProduct_ne_zero {z : K} (hz : z ≠ 0) : classProduct z z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hx => conjugate_nz hz (mem_torsionClass.mp hx).1

theorem classProduct_nontorsion {z : K} (hz : ∀ n : ℕ, 0 < n → z^n ≠ 1) :
    ∀ n : ℕ, 0 < n → (classProduct z z)^n ≠ 1 := by
  intro n hn he
  obtain ⟨k,hk,hpow⟩ := product_power z z
  have hc : 0 < (torsionClass z z).card :=
    card_pos.mpr ⟨z, mem_torsionClass.mpr ⟨self_mem z, refl_power z⟩⟩
  apply hz (_*k*n) (Nat.mul_pos (Nat.mul_pos hc hk) hn)
  rw [pow_mul, ← hpow, ← pow_mul, Nat.mul_comm k n, pow_mul, he, one_pow]

/-- Class products are already separated after one descent, even after taking
any common positive power. -/
theorem classProduct_power_injective (z : K) {u v : K}
    (hu : u ∈ conjugates (classProduct z z)) (hv : v ∈ conjugates (classProduct z z))
    (h : CommonPower u v) : u = v := by
  classical
  rw [← product_conjugates] at hu hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  obtain ⟨n,hn,he⟩ := h
  obtain ⟨a,ha,ha'⟩ := product_power z x
  obtain ⟨b,hb,hb'⟩ := product_power z y
  let c := (torsionClass z z).card
  rw [class_card_eq hx] at ha'
  rw [class_card_eq hy] at hb'
  have hc : 0 < c := card_pos.mpr ⟨z, mem_torsionClass.mpr ⟨self_mem z, refl_power z⟩⟩
  apply (classProduct_eq_iff hx hy).2
  refine ⟨c*a*b*n, by positivity, ?_⟩
  calc x^(c*a*b*n) = ((classProduct z x)^n)^(a*b) := by
         rw [show c*a*b*n = (c*a)*(b*n) by ring, pow_mul, ← ha', ← pow_mul, ← pow_mul]
         congr 1
         ring
       _ = ((classProduct z y)^n)^(a*b) := by rw [he]
       _ = y^(c*a*b*n) := by
         rw [show c*a*b*n = (c*b)*(a*n) by ring, pow_mul y, ← hb', ← pow_mul, ← pow_mul]
         congr 1
         ring

private theorem period (σ : K ≃ₐ[ℚ] K) (x : K) :
    ∃ k : ℕ, 0 < k ∧ σ^[k] x = x := by
  let f (v : ↥(conjugates x)) : ↥(conjugates x) := ⟨σ v, (map_mem σ v x).mpr v.2⟩
  have hf : Function.Injective f := fun u v h => Subtype.ext (σ.injective (congrArg Subtype.val h))
  obtain ⟨k,hk,h⟩ := Function.mem_periodicPts.mp (hf.mem_periodicPts ⟨x,self_mem x⟩)
  have hc : Function.Semiconj (Subtype.val : ↥(conjugates x) → K) f σ := fun _ => rfl
  exact ⟨k,hk, ((hc.iterate_right k) ⟨x,self_mem x⟩).symm.trans (congrArg Subtype.val h)⟩

/-- All positive powers of all conjugates of the descended element are distinct,
apart from repeating both the root and the exponent. -/
theorem classProduct_separates {z : K} (hz : z ≠ 0) (hnt : ∀ n : ℕ, 0 < n → z^n ≠ 1)
    {u v : K} (hu : u ∈ conjugates (classProduct z z)) (hv : v ∈ conjugates (classProduct z z))
    {a b : ℕ} (ha : 0 < a) (he : u^a = v^b) : u = v ∧ a = b := by
  obtain ⟨τ,hτ⟩ := (mem_conjugates.mp hu).exists_algEquiv
  obtain ⟨σ,hσ⟩ := ((mem_conjugates.mp hv).trans (mem_conjugates.mp hu).symm).exists_algEquiv
  obtain ⟨k,hk,hperiod⟩ := period σ u
  have htu : ∀ n : ℕ, 0 < n → u^n ≠ 1 := by
    intro n hn
    rw [← hτ, ← map_pow, ← map_one τ]
    exact fun h => classProduct_nontorsion hnt n hn (τ.injective h)
  have hab := exponents_eq_of_periodic_conjugates σ.toMonoidHom
    (conjugate_nz (classProduct_ne_zero hz) hu) htu hk.ne' hperiod (hσ.symm ▸ he)
  exact ⟨classProduct_power_injective z hu hv ⟨a,ha,hab.symm ▸ he⟩,hab⟩

private theorem conjugates_val (z : K) :
    (conjugates z).val = (minpoly ℚ z).aroots K := by
  have hs : (minpoly ℚ z).Separable := Algebra.IsSeparable.isSeparable ℚ z
  exact Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots hs.map)

theorem conjugates_card (z : K) (hz : IsIntegral ℤ z) :
    (conjugates z).card = (minpoly ℤ z).natDegree := by
  change (conjugates z).val.card = _
  rw [conjugates_val, aroots_def, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    natDegree_map, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz,
    natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ)]

theorem degree_classProduct {z : K} (hz : IsIntegral ℤ z) :
    (minpoly ℤ z).natDegree =
      (minpoly ℤ (classProduct z z)).natDegree * (torsionClass z z).card := by
  rw [← conjugates_card z hz, ← conjugates_card _ (classProduct_integral hz), conjugate_count]

private theorem measure_conjugates {z : K} (hz : IsIntegral ℤ z) :
    mahlerMeasure (minpoly ℤ z) = ∏ v ∈ conjugates z, max 1 ‖(v : ℂ)‖ := by
  have hs : (((minpoly ℤ z).map (algebraMap ℤ K))).Splits := IsAlgClosed.splits _
  have hm := hs.map_aroots_algebraMap (B := ℂ)
  have hroot : (conjugates z).val = (minpoly ℤ z).aroots K := by
    rw [conjugates_val, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz, aroots_map]
  rw [mahlerMeasure, (minpoly.monic hz).leadingCoeff]
  simp only [Int.cast_one, abs_one, one_mul]
  change (((minpoly ℤ z).aroots ℂ).map _).prod = _
  rw [← hm, Multiset.map_map, Finset.prod_eq_multiset_prod, hroot]
  rfl

theorem measure_classProduct {z : K} (hz : IsIntegral ℤ z) (hnz : z ≠ 0) :
    mahlerMeasure (minpoly ℤ (classProduct z z)) = mahlerMeasure (minpoly ℤ z) := by
  classical
  rw [measure_conjugates (classProduct_integral hz), measure_conjugates hz]
  rw [← Finset.prod_fiberwise_of_maps_to
    (t := conjugates (classProduct z z)) (g := classProduct z)
    (fun x hx => product_conjugates z ▸ mem_image_of_mem _ hx) (fun v => max 1 ‖(v : ℂ)‖)]
  apply Finset.prod_congr rfl
  intro y hy
  rw [← product_conjugates] at hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  rw [fiber_class hx]
  let s := (torsionClass z x).val.map (algebraMap K ℂ)
  have hc (w : ℂ) (hw : w ∈ s) : ∃ n : ℕ, 0 < n ∧ (w/(x : ℂ))^n = 1 := by
    obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hw
    obtain ⟨n,hn,h⟩ := (mem_torsionClass.mp hv).2
    have hnx : (x : ℂ) ≠ 0 := (_root_.map_ne_zero (algebraMap K ℂ)).mpr (conjugate_nz hnz hx)
    exact ⟨n,hn, by rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hnx)]
                    exact congrArg (algebraMap K ℂ) h⟩
  have h := class_mahler_factor s ((_root_.map_ne_zero (algebraMap K ℂ)).mpr (conjugate_nz hnz hx)) hc
  simpa only [s, classProduct, Finset.prod_eq_multiset_prod, Multiset.map_id',
    Multiset.map_map, ← map_multiset_prod, Function.comp_def, IntermediateField.algebraMap_apply] using h

/-- The nodes used in the determinant stay distinct for all positive exponents. -/
def PowerSeparated (P : Polynomial ℤ) : Prop :=
  ∀ x ∈ P.aroots ℂ, ∀ y ∈ P.aroots ℂ, ∀ a b : ℕ, 0 < a → 0 < b →
    x^a = y^b → x = y ∧ a = b

theorem complex_roots {z : K} (hz : IsIntegral ℤ z) :
    (minpoly ℤ z).aroots ℂ = (conjugates z).val.map (algebraMap K ℂ) := by
  rw [conjugates_val, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz, aroots_map]
  exact ((IsAlgClosed.splits _).map_aroots_algebraMap).symm

theorem descended_separated {z : K} (hz : IsIntegral ℤ z) (hnz : z ≠ 0)
    (hnt : ∀ n : ℕ, 0 < n → z^n ≠ 1) : PowerSeparated (minpoly ℤ (classProduct z z)) := by
  intro x hx y hy a b ha _ he
  rw [complex_roots (classProduct_integral hz)] at hx hy
  obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hy
  rw [← map_pow, ← map_pow] at he
  obtain ⟨rfl,rfl⟩ := classProduct_separates hnz hnt hu hv ha ((algebraMap K ℂ).injective he)
  exact ⟨rfl,rfl⟩

/-- Starting with the actual polynomial, produce its monic irreducible
class-product polynomial. The common class size is the degree ratio. -/
theorem descend_polynomial {P : Polynomial ℤ} (hi : Irreducible P) (hm : P.Monic)
    (hnt : HasNontorsionRoot P) :
    ∃ (Q : Polynomial ℤ) (h : ℕ), Irreducible Q ∧ Q.Monic ∧ HasNontorsionRoot Q ∧
      PowerSeparated Q ∧ mahlerMeasure Q = mahlerMeasure P ∧
      0 < h ∧ P.natDegree = Q.natDegree*h := by
  obtain ⟨w,hw,hnw,htw⟩ := hnt
  have hwint : IsIntegral ℤ w := ⟨P,hm,hw⟩
  let z : K := ⟨w, mem_algebraicClosure_iff'.mpr (hwint.tower_top (A := ℚ))⟩
  have hzval : (algebraMap K ℂ) z = w := rfl
  have hzroot : aeval z P = 0 := by
    apply (algebraMap K ℂ).injective
    rw [← aeval_algebraMap_apply, hzval, hw, map_zero]
  have hz : IsIntegral ℤ z := ⟨P,hm,hzroot⟩
  have hnz : z ≠ 0 := fun h => hnw (congrArg (algebraMap K ℂ) h)
  have htz : ∀ n : ℕ, 0 < n → z^n ≠ 1 := by
    intro n hn h
    apply htw n hn
    simpa only [map_pow, hzval, map_one] using congrArg (algebraMap K ℂ) h
  have hp : P = minpoly ℤ z := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (IsFractionRing.injective ℤ ℚ)
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz]
    exact minpoly.eq_of_irreducible_of_monic
      ((hm.irreducible_iff_irreducible_map_fraction_map).mp hi)
      (by rw [aeval_map_algebraMap, hzroot]) (hm.map _)
  let y := classProduct z z
  have hy : IsIntegral ℤ y := classProduct_integral hz
  have hnt' : HasNontorsionRoot (minpoly ℤ y) := by
    refine ⟨(algebraMap K ℂ) y, ?_, (_root_.map_ne_zero _).mpr (classProduct_ne_zero hnz), ?_⟩
    · rw [aeval_algebraMap_apply, minpoly.aeval, map_zero]
    · intro n hn he
      apply classProduct_nontorsion htz n hn
      apply (algebraMap K ℂ).injective
      simpa only [map_pow, map_one] using he
  refine ⟨minpoly ℤ y, (torsionClass z z).card, minpoly.irreducible hy, minpoly.monic hy,
    hnt', descended_separated hz hnz htz, hp ▸ measure_classProduct hz hnz,
    card_pos.mpr ⟨z, mem_torsionClass.mpr ⟨self_mem z, refl_power z⟩⟩,
    hp ▸ degree_classProduct hz⟩

/-- The determinant only has to bound separated monic orbits, with the
degree majorant used by the numerical certificates. -/
theorem reciprocalCase_of_separated
    (hs : ∀ Q : Polynomial ℤ, Irreducible Q → Q.Monic → HasNontorsionRoot Q →
      PowerSeparated Q →
      (66012 : ℝ)/100000 * majorant Q.natDegree < Real.log (mahlerMeasure Q) ∧
      1 + (66190 : ℝ)/100000 * majorant Q.natDegree < mahlerMeasure Q) : ReciprocalCase := by
  intro P hi hm _ _ _ hd hnt
  obtain ⟨Q,h,hiQ,hmQ,hnQ,hsep,hM,hh,hdeg⟩ := descend_polynomial hi hm hnt
  have hdQ : Q.natDegree ≤ P.natDegree := hdeg ▸ Nat.le_mul_of_pos_right _ hh
  have hprof : profile P.natDegree ≤ majorant Q.natDegree := by
    by_cases h2 : 2 ≤ Q.natDegree
    · exact (profile_le_majorant (by omega)).trans (majorant_antitone h2 hdQ)
    · have hsmall : Q.natDegree = 0 ∨ Q.natDegree = 1 := by omega
      rcases hsmall with hzero | hone
      · simpa [majorant,hzero] using (profile_lt_one_twentieth (d := P.natDegree) (by omega)).le
      · simpa [majorant,hone] using (profile_lt_one_twentieth (d := P.natDegree) (by omega)).le
  obtain ⟨hlog,hmeasure⟩ := hs Q hiQ hmQ hnQ hsep
  rw [hM] at hlog hmeasure
  constructor <;> linarith

end Dobrowolski.OrbitDescent
