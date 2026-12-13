module

public import HerzogSchonheim.Bands
public import HerzogSchonheim.PairCharge

/-! # The common factors forced by indices twenty-one and twenty-eight -/

public section
namespace HerzogSchonheim.Exponents.Family
open Finset Subgroup
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n p : ℕ}

private theorem six_factors {k d : ℕ} (hs : Smooth235 k) (hk : k ∣ d) (h6 : 6 ∣ d)
    (hl : 7 ≤ k) (h9 : k ≠ 9) (h12 : k ≠ 12) (h18 : k ≠ 18) :
    ByList [14,21,24,30,36,54] d := by
  let l := k.lcm 6
  have hd : l ∣ d := Nat.lcm_dvd hk h6
  have hh : k ∣ l := Nat.dvd_lcm_left _ _
  have hu : 6 ∣ l := Nat.dvd_lcm_right _ _
  have hp := Nat.lcm_pos (by omega : 0 < k) (by decide : 0 < 6)
  have he : 24 ≤ l := by
    by_contra! h
    have := Nat.le_of_dvd hp hh
    exact (by decide : ∀ a ∈ Ico 7 24, ∀ b ∈ Ico 7 24, a ∣ b → 6 ∣ b →
      a ≠ 9 → a ≠ 12 → a ≠ 18 → False) _ (mem_Ico.mpr (by omega)) _
      (mem_Ico.mpr (by omega)) hh hu h9 h12 h18
  have hf : Smooth235 l := by
    intro q hq hqd
    rcases hq.dvd_mul.mp (hqd.trans (Nat.lcm_dvd_mul _ _)) with h | h
    · exact hs _ hq h
    rcases hq.dvd_mul.mp (show q ∣ 2*3 from h) with h | h
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
    exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h))
  obtain ⟨t,ht⟩ := hu
  obtain ⟨q,hq,v,hv⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by omega)
  have hq' := hf q hq ((dvd_of_mul_right_eq _ hv.symm).trans (dvd_of_mul_left_eq _ ht.symm))
  simp [ByList,or_and_right,exists_or]
  by_cases h5 : q = 5
  · have hh : 30 ∣ d := dvd_trans (show 30 ∣ l by rw [ht,hv,h5,← mul_assoc];exact dvd_mul_right _ _) hd
    omega
  obtain ⟨r,hr,hrv⟩ := Nat.exists_prime_and_dvd (show v ≠ 1 by intro e;rw [e,mul_one] at hv;omega)
  have h6qr : 6*(q*r) ∣ l := by rw [ht,hv];exact mul_dvd_mul_left _ (mul_dvd_mul_left _ hrv)
  have hr' := hf _ hr ((dvd_mul_left r q).trans ((dvd_mul_left _ _).trans h6qr))
  have hl' := h6qr.trans hd
  rcases hq' with rfl | rfl | rfl <;> rcases hr' with rfl | rfl | rfl <;> omega

variable (W : Family n p H g)
include W

omit [Fintype ι] in
theorem single_extra {i k : ι} (hi : (H i).index = 21) (hk : (H k).index = 28)
    (hs : ∀ j, 7 ∣ (H j).index → ByList [14,21] (H j).index) :
    Extra p H [14,21,24,30,36,54] := by
  intro j hj
  by_cases h7 : 7 ∣ (H j).index
  · obtain ⟨a,ha,hh⟩ := hs j h7
    exact ⟨a,by simp at ha ⊢;tauto,hh⟩
  have h6 : 6 ∣ (H j).index := by
    obtain ⟨q,hq,hqi,hqj⟩ := W.shared (j := i) (k := j)
    obtain ⟨r,hr,hrk,hrj⟩ := W.shared (j := k) (k := j)
    rw [hi] at hqi
    rw [hk] at hrk
    have hp := W.large
    have := Nat.le_of_dvd (by decide) hqi
    have := Nat.le_of_dvd (by decide) hrk
    have hq' : q = 3 := by rcases hq with rfl | rfl | rfl | rfl | rfl <;> omega
    have hr' : r = 2 := by rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega
    rw [hq'] at hqj
    rw [hr'] at hrj
    omega
  have hij := different (W.small_core (by omega : (H i).index < 29)) hj
  let V := H j ⊔ (H i).normalCore
  obtain ⟨hl,h12,hp,hd⟩ := W.project (W.small_core (by omega : (H i).index < 29)) hij
  have hdis := (project_disjoint (W.part.disjoint hij)).symm
  have h9 : V.index ≠ 9 := by
    intro he
    have := nine_partner he (nine_active W.min he) hdis
    omega
  have h18 : V.index ≠ 18 := by
    intro he
    obtain ⟨C,hC,hc⟩ := W.pair_blocks (.inl he) (W.active_eighteen he)
    have := eighteen_blocks W.min he hC (by omega) hdis
    omega
  have hf : Smooth235 V.index := by
    intro q hq hqd
    have hu := W.toFifth.smooth (hd.trans (W.order j)) hp q hq hqd
    have hq7 : q ≠ 7 := fun e => h7 (e ▸ hqd.trans hd)
    simpa [hq7] using hu
  exact six_factors hf hd h6 hl h9 h12 h18

end HerzogSchonheim.Exponents.Family
