module

public import HerzogSchonheim.DoublePartner
public import HerzogSchonheim.TenPrice

/-! # No action enumeration is needed for the degree-ten local bound -/

public section
namespace HerzogSchonheim
open Finset
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G}

theorem IsPartition.ten_action (P : IsPartition H g) (ht : ∀ i, H i ≠ ⊤)
    (hG : ∀ A : Subgroup G, A ≠ ⊤ → 7 ≤ A.index)
    {i : ι} (hi : (H i).index = 10) {n : ℕ} (hn : 0 < n) (hd : Nat.card G ∣ n)
    (h30 : 30^8 ∣ n) (h7 : ¬7 ∣ n) (hr : 8/33 ≤ rate n) :
    cost n (indices H univ) ≤ 3/4 * rate n := by
  obtain ⟨C,hC,hk,hm,hdiv⟩ := double_partner (A := H i) (by decide : Nat.Prime 5)
    (by decide) (fun A h => lt_of_lt_of_le (by decide) (hG A h)) hi
  have hc : C.index ∣ n := C.index_dvd_card.trans hd
  have hb : C.index = 16 ∨ 36 ≤ C.index := by
    have hu := (Subgroup.index_dvd_of_le hk).trans (H i).index_normalCore_dvd_factorial_index
    rw [hi] at hu
    by_cases h : 36 ≤ C.index
    · exact .inr h
    have he : ∀ k ∈ Ico 7 36, k ≡ 1 [MOD 5] → k ∣ Nat.factorial 10 → ¬7 ∣ k →
        k = 16 := by decide +kernel
    exact .inl (he _ (mem_Ico.mpr ⟨hG _ hC,by omega⟩) hm hu (fun h => h7 (h.trans hc)))
  have hl (d : ℕ) (h : d ∈ indices H univ) : d ∣ n ∧ 7 ≤ d := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact ⟨(H j).index_dvd_card.trans hd,hG _ (ht j)⟩
  refine ten_price hn h30 hr (fun d h => (hl d h).1) (fun d h => (hl d h).2) ?_ hb hc ?_
  · intro d h e h'
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    obtain ⟨k,_,rfl⟩ := mem_image.mp h'
    by_cases he : j = k
    · subst k
      exact Nat.not_coprime_of_dvd_of_dvd ((by decide : 1 < 7).trans_le (hG _ (ht j)))
        dvd_rfl dvd_rfl
    exact P.not_coprime he
  intro d h h5
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  have hj : i ≠ j := by rintro rfl;rw [hi] at h5;exact h5 (by decide)
  exact hdiv _ _ _ (P.disjoint hj) h5

end HerzogSchonheim
