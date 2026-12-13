module

public import HerzogSchonheim.TripleNine
public import HerzogSchonheim.TripleChecks

/-! # The inner density for degree twenty-four -/

public section
namespace HerzogSchonheim.Exponents.Inside
open Finset Subgroup
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {U : ι → Subgroup G} {g : ι → G} {n p : ℕ} (W : Inside n p U g)
include W

omit [Fintype ι] in
theorem shared {j k : ι} : ∃ q, q.Prime ∧ q ∈ [p,2,3,5,7] ∧
    q ∣ (U j).index ∧ q ∣ (U k).index := by
  have hn : ¬(U j).index.Coprime (U k).index := by
    by_cases h : j = k
    · subst k
      exact Nat.not_coprime_of_dvd_of_dvd ((by decide : 1 < 8).trans_le (W.lower j))
        dvd_rfl dvd_rfl
    exact W.part.not_coprime h
  obtain ⟨q,hq,hqj,hqk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  exact ⟨q,hq,W.smooth ((U j).index_dvd_card.trans W.hd) _ hq hqj,hqj,hqk⟩

omit [Finite G] in
theorem checkedTwo {m : ℕ} {R L : List ℕ} (ht : Psi.CheckedTwo p m R [] L)
    (hm : ∀ i, m ≤ (U i).index) (hr : ∀ i, ByList R (U i).index) : InnerPrice n U := by
  apply Psi.priceTwo W.toLast ht
  intro d hd
  obtain ⟨i,_,rfl⟩ := mem_image.mp hd
  exact ⟨(U i).index_dvd_card.trans W.hd,hm i,by simp,hr i⟩

set_option maxHeartbeats 1500000 in
theorem twenty_four {i : ι} (hi : (U i).index = 24) (h0 : ¬p ∣ (U i).normalCore.index)
    (ha : 7 ∣ (U i).normalCore.index) (hm : ∀ j, 21 ≤ (U j).index) : InnerPrice n U := by
  have h11 : ¬11 ∣ (U i).normalCore.index := by
    intro h
    have hh := W.smooth ((U i).normalCore.index_dvd_card.trans W.hd) 11 (by decide) h
    simp at hh
    exact h0 (hh ▸ h)
  have h23 : ¬23 ∣ (U i).normalCore.index := by
    intro h
    have hh := W.smooth ((U i).normalCore.index_dvd_card.trans W.hd) 23 (by decide) h
    simp at hh
    exact h0 (hh ▸ h)
  obtain ⟨C,hl,hc⟩ := twenty_four_quotient W.sev h11 h23 hi ha
  have hf : ¬HasSevenFactor C := by
    rintro ⟨A,_,hA,_⟩
    have := W.min A (by intro h;rw [h,index_top] at hA;omega)
    omega
  have hd (j : ι) : 8 ∣ (U j).index ∨ 28 ∣ (U j).index ∨ 70 ∣ (U j).index ∨ 9 ∣ (U j).index := by
    by_cases e : i = j
    · subst j;omega
    exact triples_psi W.sev hi hf hl hc (W.part.disjoint e)
  by_cases h2 : ∀ j, 2 ∣ (U j).index
  · apply W.checked (Psi.triple_even p W.mem) hm
    intro j
    have := hd j
    have := h2 j
    simp [ByList,or_and_right,exists_or]
    omega
  by_cases h3 : ∀ j, 3 ∣ (U j).index
  · apply W.checkedTwo (Psi.triple_three p W.mem) hm
    intro j
    have := hd j
    have := h3 j
    simp [ByList,or_and_right,exists_or]
    omega
  push Not at h2 h3
  obtain ⟨k,hk⟩ := h2
  obtain ⟨l,hl⟩ := h3
  apply W.checkedTwo (Psi.triple_mixed p W.mem) hm
  intro j
  rcases hd j with h | h | h | h
  · obtain ⟨q,hq,hq',hu,hv⟩ := W.shared (j := j) (k := k)
    have hne : q ≠ 2 := by rintro rfl;contradiction
    have hm : 8 ∣ (U j).index := h
    have hd := (show Nat.Coprime 8 q from
      (Nat.prime_two.coprime_iff_not_dvd.mpr (fun e => hne ((Nat.prime_dvd_prime_iff_eq
        Nat.prime_two hq).mp e).symm)).pow_left 3).mul_dvd_of_dvd_of_dvd hm hu
    simp at hq'
    exact ⟨8*q,by rcases hq' with rfl|rfl|rfl|rfl|rfl <;> first | contradiction | norm_num,hd⟩
  · exact ⟨28,by simp,h⟩
  · exact ⟨70,by simp,h⟩
  obtain ⟨q,hq,hq',hu,hv⟩ := W.shared (j := j) (k := l)
  have hne : q ≠ 3 := by rintro rfl;contradiction
  have hd := (show Nat.Coprime 9 q from
    (Nat.prime_three.coprime_iff_not_dvd.mpr (fun e => hne ((Nat.prime_dvd_prime_iff_eq
      Nat.prime_three hq).mp e).symm)).pow_left 2).mul_dvd_of_dvd_of_dvd h hu
  simp at hq'
  exact ⟨9*q,by rcases hq' with rfl|rfl|rfl|rfl|rfl <;> first | contradiction | norm_num,hd⟩

end HerzogSchonheim.Exponents.Inside

