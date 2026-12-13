module

public import HerzogSchonheim.TwelvePartner
import all HerzogSchonheim.NearPrices

/-! # The inner bound when the fifth prime acts below twice its degree -/

public section
namespace HerzogSchonheim.Exponents.Inside
open Finset Subgroup
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {U : ι → Subgroup G} {g : ι → G} {n p : ℕ} (W : Inside n p U g)
include W

theorem twelve {i : ι} (hi : (U i).index = 12) : InnerPrice n U := by
  have hh := W.smooth ((U i).normalCore.index_dvd_card.trans W.hd) 11
    (by decide) (twelve_eleven W.sev hi)
  simp at hh
  subst p
  apply W.checked (R := [12,22,165]) (L := [12,22,165]) (m := 1) (by decide +kernel)
    (fun j => (by decide : 1 ≤ 8).trans (W.lower j))
  intro j
  simp [ByList,or_and_right,exists_or]
  by_cases h : i = j
  · subst j;omega
  exact twelve_partner W.sev hi (W.part.disjoint h)

theorem close_degree {i : ι} (ha : p ∣ (U i).normalCore.index)
    (hl : p < (U i).index) (hm : (U i).index < 2*p) {L : List ℕ}
    (ht : Matches p (U i).index L.toFinset)
    (hc : Psi.Checked p 1 L [] L) : InnerPrice n U := by
  apply W.checked hc (fun j => (by decide : 1 ≤ 8).trans (W.lower j))
  intro j
  by_cases hij : i = j
  · subst j
    obtain ⟨e,he,hed⟩ := ht.1 1 (mem_Icc.mpr ⟨le_rfl,by omega⟩)
    exact ⟨e,List.mem_toFinset.mp he,by simpa using hed⟩
  by_cases hb : p ∣ (U j).index
  · obtain ⟨q,hq,hqi,hqj⟩ := Nat.Prime.not_coprime_iff_dvd.mp (W.part.not_coprime hij)
    have hne : p ≠ q := by
      intro eq
      subst q
      obtain ⟨k,hk⟩ := hqi
      have hk2 : 2 ≤ k := by
        by_contra! h
        have := Nat.mul_le_mul_left p (show k ≤ 1 by omega)
        rw [mul_one] at this
        omega
      exact hm.not_ge ((Nat.mul_le_mul hk2 le_rfl).trans_eq ((mul_comm k p).trans hk.symm))
    obtain ⟨e,he,hed⟩ := ht.2 q (mem_Icc.mpr
      ⟨hq.two_le,Nat.le_of_dvd (W.prime.pos.trans hl) hqi⟩) hq hqi
    exact ⟨e,List.mem_toFinset.mp he,hed.trans (((Nat.coprime_primes W.prime hq).mpr hne).mul_dvd_of_dvd_of_dvd hb hqj)⟩
  obtain ⟨k,hk,hkd⟩ := active_partner W.prime ha hl hm (W.part.disjoint hij) hb
  obtain ⟨e,he,hek⟩ := ht.1 k hk
  exact ⟨e,List.mem_toFinset.mp he,hek.trans hkd⟩

set_option maxHeartbeats 6000000 in
theorem near {i : ι} (ha : p ∣ (U i).normalCore.index) (hm : (U i).index < 2*p) :
    InnerPrice n U := by
  have hl := W.prime.dvd_factorial.mp (ha.trans (U i).index_normalCore_dvd_factorial_index)
  rcases hl.eq_or_lt with he|hl
  · exact W.prime_degree (he ▸ W.prime)
  have miss (k q : ℕ) (hq : q.Prime) (hql : 7 < q) (hqp : q ≠ p) (hqd : q ∣ k)
      (hpk : p ≤ k) : (U i).index < k := by
    by_contra! hki
    have := W.smooth W.hd q hq (hqd.trans (active_interval W.prime ha hl hm hpk hki))
    simp at this
    omega
  have hp := W.mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · have := miss 13 13 (by decide) (by decide) (by decide) (by decide) (by decide)
    exact W.twelve (i := i) (by omega)
  · have := miss 17 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases (by omega : (U i).index = 14 ∨ (U i).index = 15 ∨ (U i).index = 16) with h|h|h
    · exact W.close_degree ha hl hm (L := [14,26,91]) (by rw [h];unfold Matches;decide +kernel) (by decide +kernel)
    · exact W.close_degree ha hl hm (L := [15,39,65]) (by rw [h];unfold Matches;decide +kernel) (by decide +kernel)
    exact W.close_degree ha hl hm (L := [16,120,26]) (by rw [h];unfold Matches;decide +kernel) (by decide +kernel)
  · have := miss 19 19 (by decide) (by decide) (by decide) (by decide) (by decide)
    exact W.close_degree ha hl hm (L := [18,34,51]) (by
      rw [show (U i).index = 18 by omega];unfold Matches;decide +kernel) (by decide +kernel)
  · have := miss 22 11 (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases (by omega : (U i).index = 20 ∨ (U i).index = 21) with h|h
    · exact W.close_degree ha hl hm (L := [20,19]) (by rw [h];unfold Matches;decide +kernel) (by decide +kernel)
    exact W.close_degree ha hl hm (L := [21,19]) (by rw [h];unfold Matches;decide +kernel) (by decide +kernel)
  have := miss 26 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases (by omega : (U i).index = 24 ∨ (U i).index = 25) with h|h
  · exact W.close_degree ha hl hm (L := [24,23]) (by rw [h];unfold Matches;decide +kernel) (by decide +kernel)
  exact W.close_degree ha hl hm (L := [25,23]) (by rw [h];unfold Matches;decide +kernel) (by decide +kernel)

end HerzogSchonheim.Exponents.Inside

