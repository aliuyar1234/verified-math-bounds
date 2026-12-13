module

public import HerzogSchonheim.TripleGcd

/-! # The additional restriction on prime supports when a power of two is present -/

public section
namespace HerzogSchonheim.Exponents.Inside
open Finset Subgroup
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {U : ι → Subgroup G} {g : ι → G} {n p : ℕ}

omit [Fintype ι] in
theorem halved (W : Inside n p U g) :
    (∀ i, ByList [3,5,7,p] (U i).index) ∨ (∀ i, ByList [4,10,14,2*p] (U i).index) ∨
    (∀ i, ByList [4,6] (U i).index) := by
  by_contra! h
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩ := h
  have he (l : ι) : 2 ∣ (U l).index := by
    obtain ⟨q,_,hq,hd,hd'⟩ := W.shared (j := i) (k := l)
    have hq2 : q = 2 := by
      by_contra h2
      exact hi ⟨q,by simp at hq ⊢;tauto,hd⟩
    exact hq2 ▸ hd'
  obtain ⟨r,hr⟩ := he i
  obtain ⟨s,hs⟩ := he j
  obtain ⟨t,ht⟩ := he k
  have h2s : ¬2 ∣ s := fun hd => hj ⟨4,by simp,by omega⟩
  have h2t : ¬2 ∣ t := fun hd => hk ⟨4,by simp,by omega⟩
  have hp (q : ℕ) (hq : q.Prime) (hd : q ∣ r) : q = 2 := by
    have hh := hd.trans (dvd_of_mul_left_eq _ hr.symm)
    have hu := W.smooth ((U i).index_dvd_card.trans W.hd) q hq hh
    by_contra hn
    exact hi ⟨q,by simp at hu ⊢;tauto,hh⟩
  have ha : r.Coprime s := by
    by_contra hn
    obtain ⟨q,hq,hqr,hqs⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact h2s (hp q hq hqr ▸ hqs)
  have hb : r.Coprime t := by
    by_contra hn
    obtain ⟨q,hq,hqr,hqt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact h2t (hp q hq hqr ▸ hqt)
  have hc : s.Coprime t := by
    by_contra hn
    obtain ⟨q,hq,hqs,hqt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hu := W.smooth ((U j).index_dvd_card.trans W.hd) q hq
      (hqs.trans (dvd_of_mul_left_eq _ hs.symm))
    by_cases h3 : q = 3
    · exact hk ⟨6,by simp,by subst q;omega⟩
    refine hj ⟨2*q,?_,by rw [hs];exact mul_dvd_mul_left _ hqs⟩
    simp at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl <;> first | contradiction | norm_num
  have diff (a b u v : ℕ) (h : a = 2*u) (h' : b = 2*v) (hl : 8 ≤ a)
      (hco : u.Coprime v) : a ≠ b := by
    intro he
    rw [show v = u by omega,Nat.coprime_self] at hco
    omega
  exact triple_two W.min hr hs ht ha hb hc
    (W.part.disjoint (fun h => diff _ _ _ _ hr hs (W.lower _) ha (h ▸ rfl)))
    (W.part.disjoint (fun h => diff _ _ _ _ hr ht (W.lower _) hb (h ▸ rfl)))
    (W.part.disjoint (fun h => diff _ _ _ _ hs ht (W.lower _) hc (h ▸ rfl)))

end HerzogSchonheim.Exponents.Inside

