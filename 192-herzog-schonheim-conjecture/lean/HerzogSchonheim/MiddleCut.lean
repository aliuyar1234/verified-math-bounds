module

public import HerzogSchonheim.MiddlePacking
public import HerzogSchonheim.MiddleFirst
public import HerzogSchonheim.MiddleNext

/-! # The common even divisor for marked and unmarked partners of an index fourteen -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Middle
open Finset Subgroup Table
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {U : ι → Subgroup G} {g : ι → G} {n p : ℕ} {β : ℚ}

namespace Packing
variable (W : Packing n p U g β)
include W

theorem fourteen (hm : ∀ i, 14 ≤ (U i).index) {i : ι} (hi : (U i).index = 14) :
    Price n U β := by
  obtain ⟨B,C,hB,hBC,hC,hmod,hr,⟨a,ha⟩,hd⟩ := fourteen_cut W.low hi
  have hn : ¬7 ∣ B.index := by unfold Nat.ModEq at hmod;omega
  have he : 2 ∣ B.index := by
    by_contra ht
    apply not_coprime_of_disjoint ha
    rw [hi]
    exact ((Nat.prime_two.coprime_iff_not_dvd.mpr ht).mul_left
      ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hn)).symm
  have hl := W.low B (fun h => hC (top_unique (h.ge.trans hBC)))
  have hs (q : ℕ) (hq : q.Prime) (hb : q ∣ B.index) : q ∈ [2,3,5] := by
    have hh := W.supported i q hq (hb.trans (index_dvd_of_le hB))
    have h7 : q ≠ 7 := fun e => hn (e ▸ hb)
    simpa [h7] using hh
  obtain ⟨v,hv,hvb⟩ := reach_sound (L := [8,10,12,18]) (miss := []) (m := 7) (k := 4)
    (by decide : 0 < 2) (by decide +kernel) hs hl (by simp) he
  have hD (j : ι) : 7 ∣ (U j).index ∨ v ∣ (U j).index := by
    by_cases h : 7 ∣ (U j).index
    · exact .inl h
    exact .inr (hvb.trans (hd _ _ _ (W.disjoint (show i ≠ j from
      fun e => h (by rw [← e,hi];decide))) h))
  have finish {L : List ℕ} {u w : Tree} (hu : u.check [7] (1/2) L = true)
      (hw : w.check [49,7*v] 0 L = true)
      (ht : reach L [] [2,3,5,7] 14 4 7 = true ∧ reach L [] [2,3,5,7] 14 4 v = true) :
      Price n U β := by
    have hL (j : ι) : ByList L (U j).index := by
      rcases hD j with h|h
      · exact reach_sound (by decide : 0 < 7) ht.1 (W.factors j) (hm j) (by simp) h
      have hp := Nat.pos_of_dvd_of_pos hvb (by omega : 0 < B.index)
      exact reach_sound hp ht.2 (W.factors j) (hm j) (by simp) h
    by_cases h : Mark (U i)
    · have hβ := W.witness i h
      rw [hi] at hβ
      exact W.pay hu ((by norm_num : (1:ℚ)/2 ≤ 7 * ((14:ℕ):ℚ)⁻¹).trans hβ) hL
        (fun _ hm => ⟨7,by simp,hm.dvd⟩)
    apply W.pay hw W.nonneg hL
    intro j hj
    obtain ⟨t,ht⟩ := hj.dvd
    by_cases ht7 : 7 ∣ t
    · exact ⟨49,by simp,by omega⟩
    have he := mark_small_projection W.low (.inr hi)
      (W.missing _ (by decide) (by decide)) h hj ht
    have hij : i ≠ j := by rintro rfl;contradiction
    have hdiv := hd _ _ _ (project_disjoint (W.disjoint hij)) (fun e => ht7 (e.trans he))
    exact ⟨7*v,by simp,by rw [ht];exact mul_dvd_mul_left _ (hvb.trans (hdiv.trans he))⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact finish exact_m8 exact_u8 (by decide +kernel)
  · exact finish exact_m10 exact_u10 (by decide +kernel)
  · exact finish exact_m12 exact_u12 (by decide +kernel)
  exact finish exact_m18 exact_u18 (by decide +kernel)

end Packing
end HerzogSchonheim.Exponents.Middle

