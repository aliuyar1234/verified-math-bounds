module

public import HerzogSchonheim.PairCharge
import all HerzogSchonheim.MarkedDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Restrictions on the actions of degrees 18 and 20 -/

public section
namespace HerzogSchonheim.Exponents.Family
open Finset Subgroup MulAction
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n : ℕ} {p : ℕ} (W : Family n p H g)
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
  · exact W.absent 11 (by decide) (by decide) (by decide) (dvd_trans (by decide) hd)
  · exact W.absent 17 (by decide) (by decide) (by decide) (dvd_trans (by decide) hd)
  exact W.absent 19 (by decide) (by decide) (by decide) (dvd_trans (by decide) hd)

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

omit [Fintype ι] in
theorem active_eighteen {A : Subgroup G} (hi : A.index = 18) : 7 ∣ A.normalCore.index := by
  by_contra hn
  apply eighteen_active W.min hi
  intro q hq h
  have hh := hq.dvd_factorial.mp (h.trans A.index_normalCore_dvd_factorial_index)
  have he := W.support (A.normalCore.index_dvd_card.trans W.div) q hq h
  have h7 : q ≠ 7 := fun e => hn (e ▸ h)
  have := W.large
  omega

omit [Finite G] in
theorem minimum {R A : List ℕ} {m : ℕ} (h : LiftRow R [] A m)
    (hl : ∀ i, m ≤ (H i).index) (hd : ∀ i, ByList R (H i).index) :
    density (theta n) (indices H univ) id ≤ upper A R := by
  refine (W.toFifth.lift_two (D := ∅) h (by simp) ?_).2
  intro d h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact ⟨W.order _,hd i,hl i⟩

set_option maxHeartbeats 6000000

theorem eighteen (hm : ∀ j, 18 ≤ (H j).index) {i : ι} (hi : (H i).index = 18) : Price29 n H := by
  obtain ⟨C,hC,hc⟩ := W.pair_blocks (.inl hi) (W.active_eighteen hi)
  refine W.charged eighteen_charge ?_ ?_
  swap
  · intro j _ t ht
    by_cases h : i = j
    · subst j;omega
    have := eighteen_blocks W.min hi hC (by omega) (W.part.disjoint h)
    simp [ByList,or_and_right,exists_or]
    omega
  refine (W.minimum (A := [18,27,32,48,63,84,112]) (R := [9,84,16]) (by decide +kernel) hm ?_).trans
    (by decide +kernel)
  intro j
  by_cases h : i = j
  · rw [← h,hi];decide
  simpa [ByList,or_and_right,exists_or] using eighteen_blocks W.min hi hC (by omega)
    (W.part.disjoint h)

theorem twenty (hm : ∀ j, 20 ≤ (H j).index) {i : ι} (hi : (H i).index = 20)
    (ha : 7 ∣ (H i).normalCore.index) : Price29 n H := by
  obtain ⟨C,hC,hc⟩ := W.pair_blocks (.inr hi) ha
  refine W.charged twenty_charge ?_ ?_
  swap
  · intro j _ t ht
    by_cases h : i = j
    · subst j;omega
    have := twenty_blocks W.min hi hC (by omega) ha (W.part.disjoint h)
    simp [ByList,or_and_right,exists_or]
    omega
  refine (W.minimum (A := [20,30,32,42,45,48,70,112]) (R := [10,45,42,16]) (by decide +kernel)
    hm ?_).trans (by decide +kernel)
  intro j
  by_cases h : i = j
  · rw [← h,hi];decide
  simpa [ByList,or_and_right,exists_or] using twenty_blocks W.min hi hC (by omega) ha
    (W.part.disjoint h)

theorem sixteen (hm : ∀ j, 16 ≤ (H j).index) {i : ι} (hi : (H i).index = 16)
    (ha : 7 ∣ (H i).normalCore.index) : Price29 n H := by
  refine W.charged even_charge ?_ ?_
  swap
  · intro j _ t ht
    have := W.power Nat.prime_two (k := 4) hi j
    exact ⟨2,by simp,by omega⟩
  by_cases hp : IsPreprimitive G (G ⧸ H i)
  · refine (W.minimum (A := [16,20,24,30,56]) (R := [8,20,30]) (by decide +kernel) hm ?_).trans
      (by decide +kernel)
    intro j
    by_cases h : i = j
    · rw [← h,hi];decide
    simpa [ByList,or_and_right,exists_or] using primitive_sixteen hi ha hp (W.part.disjoint h)
  refine (W.minimum (A := [16,24,28,42,98]) (R := [8,14]) (by decide +kernel) hm ?_).trans
    (by decide +kernel)
  intro j
  by_cases h : i = j
  · rw [← h,hi];decide
  simpa [ByList,or_and_right,exists_or] using sixteen_blocks W.min hi hp (W.part.disjoint h)

end HerzogSchonheim.Exponents.Family
