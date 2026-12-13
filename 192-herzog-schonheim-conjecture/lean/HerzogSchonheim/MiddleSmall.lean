module

public import HerzogSchonheim.MiddlePacking
public import HerzogSchonheim.MiddleBase
public import HerzogSchonheim.MiddlePairs

/-! # Packing estimates from degrees seven and eight and from a three-prime image -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Middle
open Finset Subgroup Table
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {U : ι → Subgroup G} {g : ι → G} {n p : ℕ} {β : ℚ}

namespace Packing
variable (W : Packing n p U g β)
include W

theorem seven {i : ι} (hi : (U i).index = 7) : Price n U β := by
  have hh (j : ι) : ByList [7] (U j).index := by
    obtain ⟨q,hq,hu,hv⟩ := W.shared i j
    rw [hi] at hu
    simp at hq
    exact ⟨7,by simp,by rcases hq with rfl|rfl|rfl|rfl <;> omega⟩
  by_cases hm : Mark (U i)
  · have hb := W.witness i hm
    rw [hi] at hb
    norm_num at hb
    exact W.pay exact_marked7 hb hh (fun j _ => hh j)
  apply W.pay exact_seven W.nonneg hh
  intro j hj
  obtain ⟨t,ht⟩ := hj.dvd
  have hn := W.pair j i t hj hm ht
  rw [hi,Nat.coprime_comm,(by decide : Nat.Prime 7).coprime_iff_not_dvd] at hn
  exact ⟨49,by simp,by omega⟩

theorem affine {i : ι} (hi : (U i).index = 8) (hf : HasSevenFactor (U i)) :
    Price n U β true := by
  refine test_sound W.toLast W.data W.nonneg affExact ?_ ?_ (fun d hd => W.data.pos d (W.data.sub hd))
  · intro d hd
    obtain ⟨j,_,rfl⟩ := mem_image.mp hd
    by_cases hm : Mark (U j)
    · exact .inl ⟨rfl,mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hm⟩,rfl⟩⟩
    have hu : 8 ∣ (U j).index := by
      by_cases e : i = j
      · subst j;rw [hi]
      exact marked_eight W.low hi hf hm (W.disjoint e)
    exact .inr ⟨8,by simp,fun x => pass_dvd (by decide)
      ((by decide : 0 < 7).trans_le (W.lower _)) hu x⟩
  intro d hd
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
  have h7 := (mem_filter.mp hj).2.dvd
  obtain ⟨q,hq,hu,hv⟩ := W.shared i j
  rw [hi] at hu
  simp at hq
  exact ⟨14,by simp,by rcases hq with rfl|rfl|rfl|rfl <;> omega⟩

theorem eight {i : ι} (hi : (U i).index = 8) (hf : ¬HasSevenFactor (U i)) :
    Price n U β := by
  apply W.pay exact_eight W.nonneg
  · intro j
    by_cases e : i = j
    · subst j;exact ⟨8,by simp,by rw [hi]⟩
    simpa [ByList,or_and_right,exists_or] using full_eight_partner W.low hi hf (W.disjoint e)
  intro j hj
  obtain ⟨t,ht⟩ := hj.dvd
  have he : i ≠ j := by rintro rfl;omega
  have hh := full_eight_partner W.low hi hf (project_disjoint (W.disjoint he))
  have hd : (U j ⊔ (U i).normalCore).index ∣ t := (hj.factor_or_divides ht).resolve_left hf
  simp [ByList,or_and_right,exists_or]
  rcases hh with hh|hh|hh <;> have := hh.trans hd <;> omega

theorem pure {i : ι} (hi : ¬7 ∣ (U i).normalCore.index) : Price n U β := by
  apply W.basic exact_pure
  intro j
  let V := U j ⊔ (U i).normalCore
  have hn : V ≠ ⊤ := by
    by_cases h : i = j
    · subst j
      unfold V
      rw [sup_of_le_left (U i).normalCore_le]
      exact W.proper i
    intro ht
    exact Set.disjoint_left.mp (project_disjoint (W.disjoint h)) (mem_own U g i)
      (by change g i ∈ g j • (V : Set G);rw [ht,mem_leftCoset_iff];trivial)
  have he : V.normalCore.index ∣ (U i).normalCore.index :=
    index_dvd_of_le (normal_le_normalCore.mpr le_sup_right)
  have hs : Smooth235 V.normalCore.index := by
    intro q hq h
    have hv := W.supported i q hq (h.trans he)
    have h7 : q ≠ 7 := fun e => hi (e ▸ h.trans he)
    simpa [h7] using hv
  have hQ (q : ℕ) (hq : q.Prime) (h : q ∣ V.index) : q ∈ [2,3,5] := by
    simpa using hs q hq (h.trans (index_dvd_of_le V.normalCore_le))
  have hm : V.index ∉ [8,9,10,12,18] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (h|h|h|h|h)
    · exact hi ((eight_active W.low h).trans he)
    · exact hi ((nine_active W.low h).trans he)
    · exact W.noTen V hs h
    · have := hs 11 (by decide) (twelve_eleven W.low h);omega
    exact eighteen_active W.low h hs
  obtain ⟨a,ha,hd⟩ := reach_sound (L := [15,16,20,24,25,27,30,36]) (k := 8) (by decide : 0 < 1)
    (by decide +kernel) hQ (W.low V hn) hm (one_dvd _)
  exact ⟨a,ha,hd.trans (index_dvd_of_le le_sup_left)⟩

end Packing
end HerzogSchonheim.Exponents.Middle

