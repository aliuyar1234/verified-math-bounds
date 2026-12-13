module

public import HerzogSchonheim.MarkProjection
import all HerzogSchonheim.SevenMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Charging an entire projected coset in an index-seven slice -/

@[expose] public section
namespace HerzogSchonheim
open Finset Subgroup
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G}

def Enriched (V : Subgroup G) : Prop := Mark V ∨ 56 ∣ V.index

private theorem local_mass (P : IsPartition H g) (U : Subgroup G) (x : G) :
    mass (fun j => (H j).subgroupOf U) (univ.filter (Touch H g U x)) = 1 := by
  have hp : PartitionOn univ H g := by simpa [PartitionOn,IsPartition] using P
  obtain ⟨r,hr⟩ := hp.restrict U x
  unfold mass
  rw [← sum_attach]
  exact hr.onSubtype.mass

theorem projected_half (P : IsPartition H g)
    (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    {B : Subgroup G} (hB : B.index = 14) (hm : Mark B)
    (x : G) (E : Subgroup G → Prop) (he : ∀ j, Mark (H j) → E (H j))
    (ht : ∀ j, Touch H g B x j → E (H j)) :
    1/2 ≤ mass H (univ.filter fun j => E (H j)) := by
  obtain ⟨U,hu,h7,h5⟩ := hm
  let T := univ.filter (Touch H g U x)
  let V := fun j => (H j).subgroupOf U
  let L := univ.filter (Touch H g B x)
  let S := univ.filter (fun j => ¬E (H j))
  have hh (j : ι) (hj : j ∈ S) : Touch H g U x j ∧ (V j).index = (H j).index :=
    full_slice ((unmarked_full hG h7 h5 (fun h => (mem_filter.mp hj).2 (he j h))).trans h7.symm) _
  have hs : L ∪ S ⊆ T := by
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hj with h | h
    · obtain ⟨b,hb⟩ := (mem_filter.mp h).2
      exact ⟨⟨b.val,hu b.property⟩,hb⟩
    exact (hh j h).1
  have hd : Disjoint L S := disjoint_left.mpr fun j hj hk =>
    (mem_filter.mp hk).2 (ht j (mem_filter.mp hj).2)
  have heq : mass V S = mass H S :=
    by unfold mass;exact sum_congr rfl fun j hj => by rw [(hh j hj).2]
  have h2 : B.relIndex U = 2 := by
    have := relIndex_mul_index hu
    rw [hB,h7] at this
    omega
  have lo : 1/2 ≤ mass V L := by
    have hx : mass (fun j => (H j).subgroupOf B) L = 1 := local_mass P B x
    rw [← hx,div_eq_mul_inv,mass,sum_mul]
    apply sum_le_sum
    intro j _
    have hl := relIndex_le_of_le_left (L := U) (show H j ⊓ B ≤ H j from inf_le_left)
      (by exact index_ne_zero_of_finite)
    rw [← relIndex_inf_mul_relIndex,inf_of_le_left hu,h2] at hl
    change ((H j).relIndex B:ℚ)⁻¹ * 2⁻¹ ≤ ((H j).relIndex U:ℚ)⁻¹
    rw [← mul_inv]
    exact inv_anti₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero index_ne_zero_of_finite))
      (by exact_mod_cast hl)
  have hle : mass V (L ∪ S) ≤ mass V T :=
    sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => by positivity)
  have hu' : mass V T = 1 := local_mass P U x
  have hadd : mass V (L ∪ S) = mass V L + mass V S := sum_union hd
  have ha : mass H (univ.filter fun j => E (H j)) + mass H S = 1 :=
    (sum_filter_add_sum_filter_not univ (fun j => E (H j)) (fun j => ((H j).index:ℚ)⁻¹)).trans P.mass
  linarith

theorem eight_ninety_eight (P : IsPartition H g)
    (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    {i k : ι} (hi : (H i).index = 8) (hk : (H k).index = 98) :
    1/2 ≤ mass H (univ.filter fun j => Enriched (H j)) := by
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
  refine projected_half P hG hb hm (g k) Enriched (fun _ => Or.inl) ?_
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
  rw [← normal_index_split (H j) N]
  exact Nat.mul_dvd_mul h7 h8'

end HerzogSchonheim

