module

public import HerzogSchonheim.TwelveSmall
public import HerzogSchonheim.TwoTransitive

/-! # Eliminating the primitive cases at degrees 12, 18 and 20 -/

public section
namespace HerzogSchonheim.Exponents.SevenData
open Finset Subgroup MulAction
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n : ℕ} (W : SevenData n H g)
include W

omit [Fintype ι] in
theorem not_primitive {A : Subgroup G} {p : ℕ}
    (hc : A.index = 12 ∧ p = 5 ∨ (A.index = 18 ∨ A.index = 20) ∧ p = 7)
    (ha : p ∣ A.normalCore.index) (hpr : IsPreprimitive G (G ⧸ A)) : False := by
  let X := G ⧸ A
  let x : X := QuotientGroup.mk (1:G)
  have he : stabilizer G x = A := stabilizer_quotient _
  have hx : Nat.card X = A.index := rfl
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hp : p.Prime := by rcases hc with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  have ht := two_of_subdegrees (G := G) (p := p) (x := x) hp (by rw [he];rcases hc with ⟨h,rfl⟩ | ⟨h | h,rfl⟩ <;> rw [h] <;> decide) (by rwa [he]) (by omega)
  obtain ⟨s,_,hs⟩ := Set.exists_subset_card_eq (s := (Set.univ : Set X))
    (show 2 ≤ (Set.univ : Set X).ncard by rw [Set.ncard_univ];omega)
  have hd := (stabilizer G s).index_dvd_card.trans W.div
  rw [index_of_set (by rwa [hs]),hs,hx] at hd
  rcases hc with ⟨h,_⟩ | ⟨h | h,_⟩ <;> rw [h] at hd
  · have := W.primes 11 (by decide) (dvd_trans (by decide) hd);omega
  · have := W.primes 17 (by decide) (dvd_trans (by decide) hd);omega
  have := W.primes 19 (by decide) (dvd_trans (by decide) hd);omega

theorem twelve (hm : ∀ j, 12 ≤ (H j).index) {i : ι} (hi : (H i).index = 12) :
    MarkPrice n H := by
  refine W.twelve_small (i := i) hm (fun h => W.not_primitive (.inl ⟨hi,rfl⟩) h
    (primitive_of_min (by decide : Nat.Prime 7) W.min (W.proper i) (by omega))) ?_
  intro h
  have := W.primes 11 (by decide) ((active_interval (by decide : Nat.Prime 7)
    h (by omega) (by omega) (by decide : 7 ≤ 11) (by omega)).trans W.div)
  omega

omit [Fintype ι] in
theorem pair_blocks {B : Subgroup G} (hb : B.index = 18 ∨ B.index = 20)
    (ha : 7 ∣ B.normalCore.index) :
    ∃ C : Subgroup G, B ≤ C ∧ 2*C.index = B.index := by
  have hn : B ≠ ⊤ := by intro h;rw [h,index_top] at hb;omega
  have : Nontrivial (G ⧸ B) := Finite.one_lt_card_iff_nontrivial.mp
    (show 1 < B.index by omega)
  have hnc : ¬IsCoatom B := by
    intro h
    apply W.not_primitive (.inr ⟨hb,rfl⟩) ha
    rwa [← isCoatom_stabilizer_iff_preprimitive G (QuotientGroup.mk (1:G) : G ⧸ B),
      stabilizer_quotient]
  unfold IsCoatom at hnc
  push Not at hnc
  obtain ⟨C,hC,hne⟩ := hnc hn
  have hl := W.min _ hne
  have hd := index_dvd_of_le hC.le
  have hh := index_strictAnti hC
  have ht : ∀ a ∈ Icc 7 19, ∀ b ∈ [18,20], a ∣ b → a < b → 2*a = b := by decide
  exact ⟨C,hC.le,ht _ (mem_Icc.mpr (by omega)) _ (by simpa using hb) hd hh⟩

end HerzogSchonheim.Exponents.SevenData
