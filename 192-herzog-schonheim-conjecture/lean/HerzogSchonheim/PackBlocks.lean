module

public import HerzogSchonheim.Pack
public import HerzogSchonheim.NineActive
import all HerzogSchonheim.MarkedDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Restrictions on the actions of degrees 18 and 20 -/

public section
namespace HerzogSchonheim.Exponents.Pack
open Finset Subgroup MulAction
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n : ℕ} {β : ℚ} (W : Pack n H g β)
include W

omit [Finite G] in
theorem direct (L : List ℕ) (ht : checkList L 1 = true)
    (hd : ∀ a ∈ L, a ∣ 210^8) (hc : ∀ j, ∃ a ∈ L, a ∣ (H j).index) :
    density (theta n) (indices H univ) id ≤ valueList L 1 := by
  refine W.calc_list L ht hd ?_
  intro d h
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  obtain ⟨a,ha,hh⟩ := hc j
  exact ⟨a,ha,fun x => pass_dvd (Nat.pos_of_dvd_of_pos (hd a ha) (by decide))
    (by have := W.min _ (W.proper j);omega) hh x⟩

omit [Fintype ι] in
theorem shared {j k : ι} : ∃ q, (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7) ∧
    q ∣ (H j).index ∧ q ∣ (H k).index := by
  have hn : ¬(H j).index.Coprime (H k).index := by
    by_cases h : j = k
    · subst k
      exact Nat.not_coprime_of_dvd_of_dvd ((by decide : 1 < 7).trans_le (W.min _ (W.proper j)))
        dvd_rfl dvd_rfl
    exact W.not_coprime h
  obtain ⟨q,hq,hqj,hqk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  exact ⟨q,W.primes _ hq hqj,hqj,hqk⟩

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
  · exact W.missing 11 (by decide) (dvd_trans (by decide) hd)
  · exact W.missing 17 (by decide) (dvd_trans (by decide) hd)
  exact W.missing 19 (by decide) (dvd_trans (by decide) hd)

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

end HerzogSchonheim.Exponents.Pack
