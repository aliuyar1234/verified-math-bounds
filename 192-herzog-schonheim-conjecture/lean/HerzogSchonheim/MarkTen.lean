module

public import HerzogSchonheim.MarkLow

/-! # The degree-ten image containing seven gives three divisibility classes -/

public section
namespace HerzogSchonheim
open MulAction Subgroup Finset
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {A B : Subgroup G} {a b : G}

theorem ten_partner (ha : A.index = 10) (h7 : 7 ∣ A.normalCore.index)
    (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) :
    10 ∣ B.index ∨ 45 ∣ B.index ∨ 42 ∣ B.index := by
  let X := G ⧸ A
  have hc : Nat.card X = 10 := ha
  have hp : Nat.Prime 7 := by decide
  obtain ⟨P,_,hg,x,hx⟩ := moving_subgroup hp h7 (B := ⊤) (by simp [hp.not_dvd_one])
  have ht : IsMultiplyPretransitive G X 4 := by
    have hh := long_transitive hp (primitive_of_active hp h7 (by omega) (by omega))
      P hg x hx (by change 7 < A.index;omega) (by change A.index < 2*7;omega)
    change IsMultiplyPretransitive G X (Nat.card X - 7 + 1) at hh
    rwa [hc] at hh
  have hs (s : Set X) (h : s.ncard ≤ 4) :
      (stabilizer G s).index = (10:ℕ).choose s.ncard := by
    rw [← hc]
    exact index_of_set (isMultiplyPretransitive_of_le (n := 4) h (by omega))
  let s := orbit B x
  have he : B ≤ stabilizer G s := fun g h => mem_stabilizer_iff.mpr (smul_orbit (⟨g,h⟩ : B) _)
  have hl : 0 < s.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,mem_orbit_self _⟩
  have hu : s.ncard < 10 := (Set.ncard_lt_card (intransitive_of_disjoint hd x)).trans_eq hc
  by_cases h5 : s.ncard = 5
  · let T := s \ {x}
    have hT : T.ncard = 4 := by
      rw [show T = _ from rfl,Set.ncard_sdiff_singleton_of_mem (show x ∈ s from mem_orbit_self _),h5]
    have hle : stabilizer G x ⊓ B ≤ stabilizer G T := by
      intro g h
      apply mem_stabilizer_iff.mpr
      rw [show T = _ from rfl,Set.smul_set_sdiff,Set.smul_set_singleton,
        mem_stabilizer_iff.mp h.1,mem_stabilizer_iff.mp (he h.2)]
    have hh := index_dvd_of_le hle
    rw [hs T (by omega),hT,index_inf,relIndex,stabilizer_subgroupOf,index_stabilizer,h5] at hh
    right;right
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5) hh
  obtain ⟨t,ht',htl,htu⟩ : ∃ t : Set X, B ≤ stabilizer G t ∧ 0 < t.ncard ∧ t.ncard ≤ 4 := by
    by_cases h : s.ncard < 5
    · exact ⟨s,he,hl,by omega⟩
    refine ⟨sᶜ,?_,by rw [Set.ncard_compl,hc];omega,by rw [Set.ncard_compl,hc];omega⟩
    intro g hg
    apply mem_stabilizer_iff.mpr
    rw [Set.smul_set_compl,mem_stabilizer_iff.mp (he hg)]
  have hh := index_dvd_of_le ht'
  rw [hs t htu] at hh
  have test : ∀ i ∈ Icc 1 4, 10 ∣ (10:ℕ).choose i ∨ 45 ∣ (10:ℕ).choose i := by decide
  exact (test _ (mem_Icc.mpr ⟨htl,htu⟩)).elim (fun h => .inl (h.trans hh)) (fun h => .inr (.inl (h.trans hh)))

namespace Exponents.SevenData
variable {ι : Type*} [Fintype ι] {H : ι → Subgroup G} {g : ι → G} {n : ℕ}

theorem ten (W : SevenData n H g) {i : ι} (hi : (H i).index = 10)
    (ha : 7 ∣ (H i).normalCore.index) : MarkPrice n H := by
  refine W.affordable (b := 7) (by decide) (fun _ hm => hm.dvd) ?_
  have hu := W.calc_list [10,45,42] (by decide +kernel) (by decide) (by
    intro d hD
    have hl := (W.idx hD).2
    obtain ⟨j,_,rfl⟩ := mem_image.mp hD
    have hh : 10 ∣ (H j).index ∨ 45 ∣ (H j).index ∨ 42 ∣ (H j).index := by
      by_cases h : i = j
      · exact .inl (by rw [← h,hi])
      exact ten_partner hi ha (W.part.disjoint h)
    rcases hh with hh | hh | hh
    · exact ⟨10,by simp,fun x => pass_dvd (by decide) (by omega) hh x⟩
    · exact ⟨45,by simp,fun x => pass_dvd (by decide) (by omega) hh x⟩
    exact ⟨42,by simp,fun x => pass_dvd (by decide) (by omega) hh x⟩)
  exact (add_le_add_left hu _).trans (by decide +kernel)

end Exponents.SevenData
end HerzogSchonheim
