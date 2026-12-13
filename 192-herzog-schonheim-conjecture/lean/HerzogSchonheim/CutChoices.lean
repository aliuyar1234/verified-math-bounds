module

public import HerzogSchonheim.FivePartner

/-! # Four lists cover the possible divisors from the three five-sets -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open MulAction Subgroup Finset
open scoped Classical Pointwise
variable {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X] [IsPretransitive G X]
    {A B : Subgroup G}

theorem cut_choices (P : Sylow 5 G) (hc : Nat.card X = 15) :
    ∃ L ∈ [[48],[27,36],[27,96],[36,81,96]], ∀ k, FitsCut P X k → ByList L k := by
  let c (k : ℕ) := (cutsAt P X k).ncard
  have hh (a : ℕ) (b : ℕ) (hne : a ≠ b) : c a + c b ≤ 3 := cut_pair P hc hne
  have hpos (k : ℕ) (h : FitsCut P X k) : 0 < c k ∧ k%5 ≤ c k ∧ c k ≤ 3 := by
    obtain ⟨hl,_,h5,_,ht⟩ := h
    change k%5 ≤ c k at ht
    have := hh k 0 (by omega)
    omega
  have h23 (k : ℕ) (h : FitsCut P X k) (p : ℕ) (hp : p.Prime) (hd : p ∣ k) : p ∈ [2,3] := by
    have := h.2.2.2.1 p hp hd
    have : p ≠ 5 := fun e => h.2.2.1 (e ▸ hd)
    simp
    tauto
  by_cases h48 : 3 ≤ c 48
  · refine ⟨[48],by simp,fun k h => ⟨48,by simp,?_⟩⟩
    have he : k = 48 := by
      by_contra hn
      have := hh k 48 hn
      have := hpos k h
      omega
    rw [he]
  by_cases h27 : 2 ≤ c 27
  · by_cases h36 : 1 ≤ c 36
    · refine ⟨[27,36],by simp,fun k h => ?_⟩
      rcases cut_full P hc (by decide : 27 ≠ 36) (by change 3 ≤ c 27 + c 36;omega)
          (hpos k h).1 with rfl|rfl <;> simp [ByList]
    refine ⟨[27,96],by simp,fun k h => ?_⟩
    refine Table.reach_sound (L := [27,96]) (miss := [24,36,48,72,144]) (m := 19) (k := 8)
      (by decide : 0 < 3) (by decide +kernel) (h23 k h) h.1 ?_ h.2.1
    have := hpos k h
    by_cases he : k = 27
    · subst k;decide
    have := hh k 27 he
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl|rfl|rfl|rfl) <;> omega
  refine ⟨[36,81,96],by simp,fun k h => ?_⟩
  refine Table.reach_sound (L := [36,81,96]) (miss := [24,27,48,54]) (m := 19) (k := 8)
    (by decide : 0 < 3) (by decide +kernel) (h23 k h) h.1 ?_ h.2.1
  have := hpos k h
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro (rfl|rfl|rfl|rfl) <;> omega

end HerzogSchonheim.Exponents

