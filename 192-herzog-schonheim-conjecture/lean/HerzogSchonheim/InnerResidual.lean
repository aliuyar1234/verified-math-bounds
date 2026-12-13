module

public import HerzogSchonheim.Rated
import all HerzogSchonheim.SixResidual
import all HerzogSchonheim.SevenFull

/-! # Index restrictions in the innermost residual -/

public section
namespace HerzogSchonheim.Exponents
open Subgroup MulAction Equiv
open scoped Classical Pointwise
universe u v
variable {G : Type u} [Group G] [Finite G] {K J H : Subgroup G} {n p : ℕ}

theorem MaxRated.min_seven [J.Normal] (h : Pad G n p) (hh : MaxRated.{u,v} n p J H) :
    ∀ A : Subgroup H, A ≠ ⊤ → 7 ≤ A.index := by
  have hq : ¬p ∣ Nat.card (Perm (Fin 6)) := by
    rw [Nat.card_perm,Nat.card_fin]
    exact fun hd => h.large.not_ge ((h.prime.dvd_factorial.mp hd).trans (by decide))
  have hd : Nat.card (Perm (Fin 6)) ∣ n := by rw [six_perm_card];exact (by decide : 720 ∣ 5040).trans h.full
  have h720 := (by decide : 720 ∣ 5040).trans h.full
  have h360 := (by decide : 360 ∣ 5040).trans h.full
  have hs : UnitBound.{0,v} (psi n) (Perm (Fin 6)) :=
    six_perm_bound (h.ps.of_dvd h720) (alternatingSix_psi h.pos h360 ((by decide : 70 ∣ 5040).trans h.full))
  exact min_seven_of_no_maps (hh.trivial h hq hd hs)

theorem MaxRated.seven [J.Normal] (h : Pad G n p) (hh : MaxRated.{u,v} n p J H)
    {A : Subgroup H} (ha : A.index = 7) :
    ∃ f : H →* Alt7, Function.Surjective f ∧ f.ker = A.normalCore := by
  have hm := hh.min_seven h
  have h5 : 5 ∣ A.normalCore.index := by
    by_contra h5
    have hd := binary_order hm ha h5
    let := Fintype.ofFinite (H ⧸ A.normalCore)
    have ht : UnitBound.{u,v} (psi n) (H ⧸ A.normalCore) :=
      dvd168_psi hd h.pos ((by decide : 168 ∣ 5040).trans h.full) ((by decide : 70 ∣ 5040).trans h.full)
    have hp : ¬p ∣ A.normalCore.index := by
      intro he
      have := h.prime.dvd_factorial.mp (he.trans A.index_normalCore_dvd_factorial_index)
      have := h.large
      omega
    have hk : A.normalCore = ⊤ := by
      refine top_unique fun x _ => (QuotientGroup.eq_one_iff _).mp ?_
      exact hh.trivial h hp (hd.trans ((by decide : 168 ∣ 5040).trans h.full)) ht
        (QuotientGroup.mk' A.normalCore) x
    have he := top_unique (hk.ge.trans A.normalCore_le)
    rw [he,index_top] at ha
    contradiction
  let X := H ⧸ A
  let := Fintype.ofFinite X
  let := Classical.typeDecidableEq X
  let f := toPermHom H X
  obtain ⟨F,hF⟩ := to_seven f (even_image hm f) (s := ∅)
    (by rw [Set.compl_empty,Set.ncard_univ];exact ha) (by simp)
  have he : F.ker = A.normalCore := hF.trans A.normalCore_eq_ker.symm
  have hc : Nat.card F.range = A.normalCore.index := by rw [← index_ker,he]
  refine ⟨F,MonoidHom.range_eq_top.mp (seven_full _ ?_ ?_),he⟩
  · rwa [hc]
  rw [hc,← ha]
  exact index_dvd_of_le A.normalCore_le

theorem MaxRated.min_eight [J.Normal] (h : Pad G n p) (hh : MaxRated.{u,v} n p J H)
    (hi : ∀ z ∈ Alt7.incidence, Alt7.Enough z.1 z.2)
    (A : Subgroup H) (ha : A ≠ ⊤) : 8 ≤ A.index := by
  have hl := hh.min_seven h A ha
  by_contra! hlt
  obtain ⟨f,hf,_⟩ := hh.seven h (A := A) (by omega)
  have hq : ¬p ∣ Nat.card Alt7 := by
    rw [seven_card]
    intro hd
    have hu := h.prime.dvd_factorial.mp (hd.trans (by decide : 2520 ∣ Nat.factorial 7))
    exact h.large.not_ge hu
  have : IsSimpleGroup Alt7 := alternatingGroup.isSimpleGroup (by simp)
  exact hh.no_simple h hq (Alt7.scored h.pos h.full hi) f hf

theorem Rated.powers [J.Normal] [H.Normal] (hr : Rated.{u,v} n p J H)
    [Fintype (G ⧸ H)] :
    ∃ j : Subgroup (G ⧸ H) → ℕ,
      Comparison.{u,v} (psi n) (fun D => (2/3:ℚ) ^ j D) ∧
      ∀ D : Subgroup G, D.relIndex H * 504 ^ j ((D ⊔ H).map (QuotientGroup.mk' H)) ∣ D.relIndex J := by
  obtain ⟨j,hj,hc⟩ := hr.2.choose_spec.2
  refine ⟨j,hc,fun D => ?_⟩
  let := Fintype.ofFinite G
  rw [← inner_split hr.1 D]
  exact Nat.mul_dvd_mul dvd_rfl (hj _)

theorem Rated.additional [K.Normal] [J.Normal] [H.Normal] (hr : Rated.{u,v} n p J H)
    [Fintype (G ⧸ H)] (hjk : J ≤ K) :
    ∃ j : Subgroup (G ⧸ H) → ℕ,
      Comparison.{u,v} (psi n) (fun D => (2/3:ℚ) ^ j D) ∧
      ∀ D : Subgroup G, 504 ^ j ((D ⊔ H).map (QuotientGroup.mk' H)) *
        sectionIndex D J K ∣ sectionIndex D H K := by
  obtain ⟨j,hc,hj⟩ := hr.powers
  refine ⟨j,hc,fun D => ?_⟩
  apply Nat.dvd_of_mul_dvd_mul_left
    (show 0 < D.relIndex H from Nat.pos_of_ne_zero index_ne_zero_of_finite)
  rw [← mul_assoc, sectionIndex_mul D (hr.1.trans hjk), ← sectionIndex_mul D hjk]
  exact Nat.mul_dvd_mul (hj _) dvd_rfl

end HerzogSchonheim.Exponents

