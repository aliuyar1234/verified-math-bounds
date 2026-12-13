module

public import HerzogSchonheim.Enriched
import Mathlib.GroupTheory.Transfer

/-! # A transitive five-point quotient of a normal subgroup cannot be invariant -/

public section
namespace HerzogSchonheim
open Subgroup MulAction Finset
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal]

theorem no_normal_five (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (hi : ¬5 ∣ N.index) (hd : Nat.card N ∣ Nat.factorial 5) (h5 : 5 ∣ Nat.card N) : False := by
  have hp : Nat.Prime 5 := by decide
  have : Fact (Nat.Prime 5) := ⟨hp⟩
  obtain ⟨P,hP⟩ := sylow_of_index hi
  let T := (P : Subgroup G)
  have he : T.relIndex N * Nat.card T = Nat.card N := by
    simpa [inf_of_le_left hP] using relIndex_mul_card (P : Subgroup G) N
  have hcard : Nat.card T = 5 := by
    have hu : 5 ∣ Nat.card T := (hp.dvd_mul.mp (he.symm ▸ h5)).resolve_left fun h =>
      P.not_dvd_index (h.trans (relIndex_dvd_index_of_le hP))
    obtain ⟨k,hk⟩ := P.isPGroup'.exists_card_eq
    change Nat.card T = 5^k at hk
    rcases k with _ | _ | k
    · rw [hk,pow_zero] at hu
      contradiction
    · exact hk
    have hh := (card_dvd_of_le hP).trans hd
    exact False.elim ((by decide : ¬5^2 ∣ Nat.factorial 5)
      ((pow_dvd_pow _ (show 2 ≤ k+2 by omega)).trans (hk ▸ hh)))
  have ht : T.relIndex N ∣ 24 := by
    rw [← he,hcard] at hd
    exact (Nat.mul_dvd_mul_iff_right (by decide : 0 < 5)).mp hd
  let L := normalizer (T : Set G)
  have hl : L = ⊤ := by
    have hh := normal_index_split L N
    have hs : L ⊔ N = ⊤ := P.normalizer_sup_eq_top' hP
    rw [hs,index_top,mul_one] at hh
    have hld : L.index ∣ 24 := hh ▸ (relIndex_dvd_of_le_left N (le_normalizer : T ≤ L)).trans ht
    have hm : L.index ≡ 1 [MOD 5] := by
      rw [← show Nat.card (Sylow 5 G) = L.index from P.card_eq_index_normalizer]
      exact card_sylow_modEq_one _ _
    by_contra hn
    exact (by decide : ∀ d ∈ Icc 7 24, d ∣ 24 → d ≡ 1 [MOD 5] → False) _
      (mem_Icc.mpr ⟨hG L hn,Nat.le_of_dvd (by decide) hld⟩) hld hm
  have hc : L ≤ centralizer (T : Set G) := by
    have hT : IsCyclic T := isCyclic_of_prime_card (p := 5) hcard
    have key := card_dvd_of_injective _ (QuotientGroup.kerLift_injective T.normalizerMonoidHom)
    rw [normalizerMonoidHom_ker, ← index, ← relIndex, hT.card_mulAut, hcard, Nat.totient_prime hp] at key
    change (centralizer (T : Set G)).relIndex L ∣ 4 at key
    rw [hl,relIndex_top_right] at key
    have ht : centralizer (T : Set G) = ⊤ := by
      by_contra hn
      have := hG _ hn
      have := Nat.le_of_dvd (by decide) key
      omega
    rw [ht]
    exact le_top
  let K := (MonoidHom.transferSylow P hc).ker
  have hk : K.index = 5 := (MonoidHom.ker_transferSylow_isComplement' P hc).symm.index_eq_card.trans hcard
  have := hG K (fun h => by rw [h,index_top] at hk;omega)
  omega

theorem no_five_section (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    (hi : ¬5 ∣ N.index) {A : Subgroup N} (ha : A.index = 5)
    (hn : (A.normalCore.map N.subtype).Normal) : False := by
  let D := A.normalCore.map N.subtype
  let f := QuotientGroup.mk' D
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective D
  have hmin (U : Subgroup (G ⧸ D)) (hu : U ≠ ⊤) : 7 ≤ U.index := by
    rw [← index_comap_of_surjective U hf]
    exact hG _ fun h => hu (index_eq_one.mp ((index_comap_of_surjective U hf).symm.trans (index_eq_one.mpr h)))
  have hle : D ≤ N := (A.normalCore.map_le_range N.subtype).trans (range_subtype N).le
  have hk : f.ker = D := QuotientGroup.ker_mk' _
  have he : Nat.card (N.map f) = A.normalCore.index := by
    rw [← relIndex_ker,hk,relIndex,subgroupOf,show D = A.normalCore.map N.subtype from rfl,
      comap_map_eq_self_of_injective N.subtype_injective]
  have h5 : 5 ∣ A.normalCore.index := ha ▸ index_dvd_of_le A.normalCore_le
  have ht : (N.map f).Normal := Normal.map (inferInstance : N.Normal) f hf
  exact no_normal_five (N := N.map f) hmin
    (by rw [index_map_eq N hf (hk.le.trans hle)];exact hi)
    (by rw [he,← ha];exact A.index_normalCore_dvd_factorial_index) (by rwa [he])

end HerzogSchonheim

