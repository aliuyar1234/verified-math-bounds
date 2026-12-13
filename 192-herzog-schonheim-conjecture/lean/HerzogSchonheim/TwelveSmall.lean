module

public import HerzogSchonheim.InactiveTen
public import HerzogSchonheim.SmoothCover

/-! # A projected divisor supported on two and three -/

public section
namespace HerzogSchonheim.Exponents.SevenData
open Finset Subgroup
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n : ℕ} (W : SevenData n H g)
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

omit [Finite G] [Fintype ι] in
theorem next_multiple {j : ι} {m : ℕ} (h : m ∣ (H j).index) (hl : m < (H j).index) :
    2*m ∣ (H j).index ∨ 3*m ∣ (H j).index ∨ 5*m ∣ (H j).index ∨ 7*m ∣ (H j).index := by
  obtain ⟨u,hu⟩ := h
  have hn : u ≠ 1 := by intro e;rw [e,mul_one] at hu;omega
  obtain ⟨q,hq,hqu⟩ := Nat.exists_prime_and_dvd hn
  have hh : q*m ∣ (H j).index := by rw [hu,mul_comm q];exact mul_dvd_mul_left _ hqu
  have ht := W.primes _ hq (((dvd_mul_right q m).trans hh).trans ((H j).index_dvd_card.trans W.div))
  rcases ht with rfl | rfl | rfl | rfl <;> tauto

omit [Fintype ι] in
theorem shared {j k : ι} : ∃ q, (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7) ∧
    q ∣ (H j).index ∧ q ∣ (H k).index := by
  have hn : ¬(H j).index.Coprime (H k).index := by
    by_cases h : j = k
    · subst k
      exact Nat.not_coprime_of_dvd_of_dvd ((by decide : 1 < 7).trans_le (W.min _ (W.proper j)))
        dvd_rfl dvd_rfl
    exact W.part.not_coprime h
  obtain ⟨q,hq,hqj,hqk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  exact ⟨q,W.primes _ hq (hqj.trans ((H j).index_dvd_card.trans W.div)),hqj,hqk⟩

theorem smooth_pair_price (hm : ∀ j, 12 ≤ (H j).index)
    (hs : ∀ j, 8 ∣ (H j).index ∨ 9 ∣ (H j).index ∨ 12 ∣ (H j).index) :
    MarkPrice n H := by
  by_cases h2 : ∀ j, 2 ∣ (H j).index
  · refine W.affordable (b := 14) (by decide) (fun j h =>
      (by decide : Nat.Coprime 2 7).mul_dvd_of_dvd_of_dvd (h2 _) h.dvd) ?_
    have hh := W.direct [12,16,18,40,56] (by decide +kernel) (by decide) (by
      intro j
      have := hm j
      have he := h2 j
      have hu := W.next_multiple (m := 8) (j := j) (hl := by omega)
      simp only [List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left]
      have := hs j
      omega)
    exact (add_le_add_left hh _).trans (by decide +kernel)
  push Not at h2
  obtain ⟨u,hu⟩ := h2
  by_cases h3 : ∀ j, 3 ∣ (H j).index
  · refine W.affordable (b := 21) (by decide) (fun j h =>
      (by decide : Nat.Coprime 3 7).mul_dvd_of_dvd_of_dvd (h3 _) h.dvd) ?_
    have hh := W.direct [12,18,27,45,63] (by decide +kernel) (by decide) (by
      intro j
      have := hm j
      have he := h3 j
      have hv := W.next_multiple (m := 9) (j := j) (hl := by omega)
      simp only [List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left]
      have := hs j
      omega)
    exact (add_le_add_left hh _).trans (by decide +kernel)
  push Not at h3
  obtain ⟨v,hv⟩ := h3
  refine W.affordable (b := 7) (by decide) (fun _ hm => hm.dvd) ?_
  have hh := W.direct [12,18,40,45,56,63] (by decide +kernel) (by decide) (by
    intro j
    obtain ⟨q,hq,hqj,hqu⟩ := W.shared (j := j) (k := u)
    obtain ⟨r,hr,hrj,hrv⟩ := W.shared (j := j) (k := v)
    have h1 : 3 ∣ (H j).index ∨ 5 ∣ (H j).index ∨ 7 ∣ (H j).index := by
      rcases hq with rfl | rfl | rfl | rfl <;> omega
    have h2 : 2 ∣ (H j).index ∨ 5 ∣ (H j).index ∨ 7 ∣ (H j).index := by
      rcases hr with rfl | rfl | rfl | rfl <;> omega
    have h3 := hs j
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left]
    omega)
  exact (add_le_add_left hh _).trans (by decide +kernel)

theorem twelve_small (hm : ∀ j, 12 ≤ (H j).index) {i : ι}
    (h5 : ¬5 ∣ (H i).normalCore.index) (h7 : ¬7 ∣ (H i).normalCore.index) :
    MarkPrice n H := by
  apply W.smooth_pair_price hm
  intro j
  let B := H j ⊔ (H i).normalCore
  have hB : B ≠ ⊤ := by
    by_cases hij : i = j
    · subst j
      simpa only [B,sup_of_le_left (H i).normalCore_le] using W.proper i
    have he := project_disjoint (W.part.disjoint hij)
    intro ht
    exact Set.disjoint_left.mp he (mem_own H g i)
      (by change g i ∈ g j • (B : Set G);rw [ht,mem_leftCoset_iff];trivial)
  have hk : B.index ∣ (H i).normalCore.index := index_dvd_of_le le_sup_right
  have hu : B.index ∣ (H j).index := index_dvd_of_le le_sup_left
  have hn5 : ¬5 ∣ B.index := fun h => h5 (h.trans hk)
  have hn7 : ¬7 ∣ B.index := fun h => h7 (h.trans hk)
  have hl : 8 ≤ B.index := by have := W.min B hB;omega
  have hs : Smooth235 B.index := fun q hq hqd =>
    ((W.primes _ hq (hqd.trans (B.index_dvd_card.trans W.div))).imp_right
      fun h => h.imp_right fun h => h.resolve_right fun he => hn7 (he ▸ hqd))
  obtain ⟨a,ha,hk'⟩ := hs.high hl
  have hh := hk'.trans hu
  simp [highList] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end HerzogSchonheim.Exponents.SevenData
