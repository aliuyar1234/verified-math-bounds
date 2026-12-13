module

public import HerzogSchonheim.MiddlePacking
public import HerzogSchonheim.MiddlePairs
import all HerzogSchonheim.MarkedDescent

/-! # The packing estimates for degrees sixteen, eighteen and twenty -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Middle
open Finset Subgroup Table MulAction
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {U : ι → Subgroup G} {g : ι → G} {n p : ℕ} {β : ℚ}

namespace Packing
variable (W : Packing n p U g β)
include W

omit W [Fintype ι] in
private theorem not_primitive {A : Subgroup G} {p : ℕ}
    (hc : A.index = 12 ∧ p = 5 ∨ (A.index = 18 ∨ A.index = 20) ∧ p = 7)
    (h0 : ∀ q : ℕ, q.Prime → q ∣ A.normalCore.index → q ∈ [2,3,5,7]) (ha : p ∣ A.normalCore.index) (hpr : IsPreprimitive G (G ⧸ A)) : False := by
  let X := G ⧸ A
  let x : X := QuotientGroup.mk (1:G)
  have he : stabilizer G x = A := stabilizer_quotient _
  have hx : Nat.card X = A.index := rfl
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hp : p.Prime := by rcases hc with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  have ht := two_of_subdegrees (G := G) (p := p) (x := x) hp (by rw [he];rcases hc with ⟨h,rfl⟩ | ⟨h | h,rfl⟩ <;> rw [h] <;> decide) (by rwa [he]) (by omega)
  obtain ⟨s,_,hs⟩ := Set.exists_subset_card_eq (s := (Set.univ : Set X))
    (show 2 ≤ (Set.univ : Set X).ncard by rw [Set.ncard_univ];omega)
  have hd : (stabilizer G s).index ∣ A.normalCore.index := by
    apply index_dvd_of_le
    rw [A.normalCore_eq_ker]
    intro k hk
    have hfix (y : X) : k • y = y := Equiv.congr_fun (MonoidHom.mem_ker.mp hk) y
    apply mem_stabilizer_iff.mpr
    change (fun y => k • y) '' s = s
    simp [hfix]
  rw [index_of_set (by rwa [hs]),hs,hx] at hd
  have hq (r : ℕ) (hr : Nat.Prime r) (hl : 7 < r) (hd' : r ∣ A.normalCore.index) : False := by
    have hh := h0 r hr hd'
    simp at hh
    omega
  rcases hc with ⟨h,_⟩ | ⟨h | h,_⟩ <;> rw [h] at hd
  · exact hq 11 (by decide) (by decide) (dvd_trans (by decide) hd)
  · exact hq 17 (by decide) (by decide) (dvd_trans (by decide) hd)
  exact hq 19 (by decide) (by decide) (dvd_trans (by decide) hd)

omit [Fintype ι] in
private theorem pair_blocks {B : Subgroup G} (hb : B.index = 18 ∨ B.index = 20)
    (h0 : ∀ q : ℕ, q.Prime → q ∣ B.normalCore.index → q ∈ [2,3,5,7]) (ha : 7 ∣ B.normalCore.index) :
    ∃ C : Subgroup G, B ≤ C ∧ 2*C.index = B.index := by
  have hn : B ≠ ⊤ := by intro h;rw [h,index_top] at hb;omega
  have : Nontrivial (G ⧸ B) := Finite.one_lt_card_iff_nontrivial.mp
    (show 1 < B.index by omega)
  have hnc : ¬IsCoatom B := by
    intro h
    apply not_primitive (.inr ⟨hb,rfl⟩) h0 ha
    rwa [← isCoatom_stabilizer_iff_preprimitive G (QuotientGroup.mk (1:G) : G ⧸ B),
      stabilizer_quotient]
  unfold IsCoatom at hnc
  push Not at hnc
  obtain ⟨C,hC,hne⟩ := hnc hn
  have hl := W.low _ hne
  have hd := index_dvd_of_le hC.le
  have hh := index_strictAnti hC
  have ht : ∀ a ∈ Icc 7 19, ∀ b ∈ [18,20], a ∣ b → a < b → 2*a = b := by decide
  exact ⟨C,hC.le,ht _ (mem_Icc.mpr (by omega)) _ (by simpa using hb) hd hh⟩


theorem sixteen {i : ι} (hi : (U i).index = 16) (ha : 7 ∣ (U i).normalCore.index)
    (hm : ∀ j, 16 ≤ (U j).index) : Price n U β := by
  by_cases hp : IsPreprimitive G (G ⧸ U i)
  · apply W.cover (R := [8,20,30]) (miss := []) exact_prim16 (by decide +kernel) hm (by simp)
    intro j
    simp [ByList,or_and_right,exists_or]
    by_cases h : i = j
    · subst j;omega
    exact primitive_sixteen hi ha hp (W.disjoint h)
  apply W.cover (R := [8,14]) (miss := []) exact_sixteen (by decide +kernel) hm (by simp)
  intro j
  simp [ByList,or_and_right,exists_or]
  by_cases h : i = j
  · subst j;omega
  exact sixteen_blocks W.low hi hp (W.disjoint h)

theorem eighteen {i : ι} (hi : (U i).index = 18) (ha : 7 ∣ (U i).normalCore.index) (hm : ∀ j, 18 ≤ (U j).index) : Price n U β := by
  obtain ⟨C,hC,hc⟩ := W.pair_blocks (.inl hi) (W.supported i) ha
  apply W.cover (R := [9,84,16]) (miss := []) exact_eighteen (by decide +kernel) hm (by simp)
  intro j
  simp [ByList,or_and_right,exists_or]
  by_cases h : i = j
  · subst j;omega
  exact eighteen_blocks W.low hi hC (by omega) (W.disjoint h)

theorem twenty {i : ι} (hi : (U i).index = 20) (ha : 7 ∣ (U i).normalCore.index) (hm : ∀ j, 20 ≤ (U j).index) : Price n U β := by
  obtain ⟨C,hC,hc⟩ := W.pair_blocks (.inr hi) (W.supported i) ha
  apply W.cover (R := [10,45,42,16]) (miss := []) exact_twenty (by decide +kernel) hm (by simp)
  intro j
  simp [ByList,or_and_right,exists_or]
  by_cases h : i = j
  · subst j;omega
  exact twenty_blocks W.low hi hC (by omega) ha (W.disjoint h)

end Packing
end HerzogSchonheim.Exponents.Middle
