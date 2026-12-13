module

public import HerzogSchonheim.IndependentEight
import all HerzogSchonheim.SevenMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Mass bounds for the two enlarged sets of marks -/

@[expose] public section
namespace HerzogSchonheim
open Finset Subgroup
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G}

theorem chosen_98 (P : IsPartition H g)
    (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    {i k : ι} (hi : (H i).index = 8) (hk : (H k).index = 98) :
    1/2 ≤ mass H (univ.filter fun j => Chosen (H j)) := by
  let N := (H i).normalCore
  let B := H k ⊔ N
  have hik : i ≠ k := fun e => by subst k;omega
  have hd := project_disjoint (P.disjoint hik)
  have h8 := eight_active hG hi
  have hh : 8 ∣ B.index ∨ 14 ∣ B.index := eight_partner hi h8 hd
  have hf : ¬49 ∣ N.index := by
    have hd := (H i).index_normalCore_dvd_factorial_index
    rw [hi] at hd
    exact fun h => (by decide : ¬49 ∣ Nat.factorial 8) (h.trans hd)
  have hb : B.index = 14 := by
    have hb : B.index ∣ 98 := hk ▸ index_dvd_of_le le_sup_left
    have hn : ¬49 ∣ B.index := fun h => hf (h.trans (index_dvd_of_le le_sup_right))
    exact (by decide : ∀ d ∈ Icc 1 98, d ∣ 98 → ¬49 ∣ d → 8 ∣ d ∨ 14 ∣ d → d = 14) _
      (mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hb (by decide),Nat.le_of_dvd (by decide) hb⟩) hb hn hh
  have hm := Mark.of_disjoint hG hi hb hd
  have ha : HasSevenFactor (H i) := by
    obtain ⟨U,hu,h7,h5⟩ := hm
    exact ⟨U,le_sup_right.trans hu,h7,h5⟩
  refine projected_half P hG hb hm (g k) Chosen (fun _ => Or.inl) ?_
  intro j hj
  by_cases hmj : Mark (H j)
  · exact .inl hmj
  right
  have hjk : k ≠ j := by
    intro e
    subst j
    obtain ⟨U,hu,h7,h5⟩ := hm
    exact hmj ⟨U,le_sup_left.trans hu,h7,h5⟩
  obtain ⟨b,hb'⟩ := hj
  have ht : Touch H g N (g k*b.val) k := by
    rw [touch_iff,inv_mul_cancel_left]
    exact b.property
  have hn := P.fiber_not_coprime hjk ht (show Touch H g N (g k*b.val) j from ⟨1,by simpa using hb'⟩)
  have he : (H k).relIndex N = 7 := by
    have hh := normal_index_split (H k) N
    change (H k).relIndex N * B.index = _ at hh
    rw [hb,hk] at hh
    omega
  rw [he] at hn
  have h7 : 7 ∣ (H j).relIndex N := not_not.mp ((by decide : Nat.Prime 7).coprime_iff_not_dvd.not.mp hn)
  have h8' : 8 ∣ (H j ⊔ N).index := by
    by_cases hij : i = j
    · subst j
      rw [sup_of_le_left (H i).normalCore_le,hi]
    have hh := eight_partner hi h8 (project_disjoint (P.disjoint hij))
    exact hh.resolve_right (fun h => hmj (ha.mark hG hf ((by decide : 7 ∣ 14).trans h)))
  refine ⟨?_,H i,hi,ha,h8'⟩
  rw [← normal_index_split (H j) N]
  exact Nat.mul_dvd_mul h7 h8'

theorem added_70 (P : IsPartition H g)
    (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    {i k : ι} (hi : (H i).index = 8) (hk : (H k).index = 70) (hf : HasSevenFactor (H i)) :
    1/2 ≤ mass H (univ.filter fun j => Added (H j)) := by
  let N := (H i).normalCore
  let B := H k ⊔ N
  have hik : i ≠ k := fun e => by subst k;omega
  have hd := project_disjoint (P.disjoint hik)
  have h8 := eight_active hG hi
  have hh : 8 ∣ B.index ∨ 14 ∣ B.index := eight_partner hi h8 hd
  have hp := hf.no_five hG hi
  have hb : B.index = 14 := by
    have hb : B.index ∣ 70 := hk ▸ index_dvd_of_le le_sup_left
    have hn : ¬5 ∣ B.index := fun h => hp (h.trans (index_dvd_of_le le_sup_right))
    exact (by decide : ∀ d ∈ Icc 1 70, d ∣ 70 → ¬5 ∣ d → 8 ∣ d ∨ 14 ∣ d → d = 14) _
      (mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hb (by decide),Nat.le_of_dvd (by decide) hb⟩) hb hn hh
  have hm := Mark.of_disjoint hG hi hb hd
  refine projected_half P hG hb hm (g k) Added (fun _ h => .inl (.inl h)) ?_
  intro j hj
  by_cases hmj : Mark (H j)
  · exact .inl (.inl hmj)
  right
  have hjk : k ≠ j := by
    intro e
    subst j
    obtain ⟨U,hu,h7,h5⟩ := hm
    exact hmj ⟨U,le_sup_left.trans hu,h7,h5⟩
  obtain ⟨b,hb'⟩ := hj
  have ht : Touch H g N (g k*b.val) k := by
    rw [touch_iff,inv_mul_cancel_left]
    exact b.property
  have ht' : Touch H g N (g k*b.val) j := ⟨1,by simpa using hb'⟩
  have he : (H k).relIndex N = 5 := by
    have hh := normal_index_split (H k) N
    change (H k).relIndex N * B.index = _ at hh
    rw [hb,hk] at hh
    omega
  have hn : ¬7 ∣ (H j ⊔ N).index := by
    have hu := (H i).index_normalCore_dvd_factorial_index
    rw [hi] at hu
    exact fun h => hmj (hf.mark hG (fun h => (by decide : ¬49 ∣ Nat.factorial 8) (h.trans hu)) h)
  have h8' : 8 ∣ (H j ⊔ N).index := by
    by_cases hij : i = j
    · subst j
      rw [sup_of_le_left (H i).normalCore_le,hi]
    have hh := eight_partner hi h8 (project_disjoint (P.disjoint hij))
    exact hh.resolve_right (fun h => hn ((by decide : 7 ∣ 14).trans h))
  obtain ⟨r,hr⟩ := P.slice N (g k*b.val)
  have hdis := hr.disjoint (i := ⟨k,ht⟩) (j := ⟨j,ht'⟩) (fun e => hjk (congrArg Subtype.val e))
  have h25 := section_five (A := H k) (B := H j) hG hp he hb hn hdis
  rw [← normal_index_split (H j) N]
  exact Nat.mul_dvd_mul h25 h8'

end HerzogSchonheim
