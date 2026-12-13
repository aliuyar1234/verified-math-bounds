module

public import HerzogSchonheim.SevenMark
public import HerzogSchonheim.Reduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The entire marked mass is visible on each witnessing slice -/

public section
namespace HerzogSchonheim
open Finset MulAction Subgroup
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G}

omit [Fintype ι] in
private theorem full_slice {U : Subgroup G} {j : ι} (h : U.relIndex (H j) = U.index)
    (x : G) : Touch H g U x j ∧ (H j).relIndex U = (H j).index := by
  constructor
  · let o : G ⧸ U := QuotientGroup.mk (1:G)
    have he : (orbit (H j) o).ncard = Nat.card (G ⧸ U) := by
      rw [← index_stabilizer,← stabilizer_subgroupOf,show stabilizer G o = U from stabilizer_quotient U]
      exact h
    have hu : orbit (H j) o = Set.univ := by
      by_contra ht
      exact (Set.ncard_lt_card ht).ne he
    have hm : (QuotientGroup.mk ((g j)⁻¹*x) : G ⧸ U) ∈ orbit (H j) o := hu.ge (Set.mem_univ _)
    obtain ⟨k,hk⟩ := hm
    change (QuotientGroup.mk (k.val * 1) : G ⧸ U) = _ at hk
    rw [mul_one] at hk
    have hn := QuotientGroup.eq.mp hk.symm
    rw [mul_inv_rev,inv_inv, mul_assoc] at hn
    refine ⟨⟨_,hn⟩,k.val,k.property,?_⟩
    change g j * k.val = x * (x⁻¹ * (g j * k.val))
    rw [mul_inv_cancel_left]
  apply mul_right_cancel₀ (show U.index ≠ 0 from index_ne_zero_of_finite)
  rw [← index_inf,inf_comm,index_inf,h,mul_comm]

theorem mark_mass (P : IsPartition H g) (hG : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index)
    {i : ι} (hi : Mark (H i)) :
    7 * ((H i).index:ℚ)⁻¹ ≤ mass H (univ.filter fun j => Mark (H j)) := by
  obtain ⟨U,hu,h7,h5⟩ := hi
  let T := univ.filter (Touch H g U (g i))
  let V := fun j => (H j).subgroupOf U
  let S := univ.filter (fun j => ¬Mark (H j))
  have hi : i ∉ S := fun h => (mem_filter.mp h).2 ⟨U,hu,h7,h5⟩
  have hh (j : ι) (hj : j ∈ S) : Touch H g U (g i) j ∧ (V j).index = (H j).index :=
    full_slice ((unmarked_full hG h7 h5 (mem_filter.mp hj).2).trans h7.symm) _
  have hs : insert i S ⊆ T := by
    refine insert_subset (mem_filter.mpr ⟨mem_univ _,?_⟩)
      (fun j hj => mem_filter.mpr ⟨mem_univ _,(hh j hj).1⟩)
    exact ⟨1,by simpa using mem_own H g i⟩
  have ht : mass V T = 1 := by
    have hp : PartitionOn univ H g := by simpa [PartitionOn,IsPartition] using P
    obtain ⟨r,hr⟩ := hp.restrict U (g i)
    unfold mass
    rw [← T.sum_attach]
    exact hr.onSubtype.mass
  have he : mass V S = mass H S :=
    by unfold mass;exact sum_congr rfl fun j hj => by rw [(hh j hj).2]
  have hi' : ((V i).index:ℚ)⁻¹ = 7 * ((H i).index:ℚ)⁻¹ := by
    have hsplit : (V i).index * 7 = (H i).index := by
      rw [← h7]
      exact relIndex_mul_index hu
    rw [← hsplit,Nat.cast_mul,mul_inv_rev,← mul_assoc]
    norm_num
  have hle : mass V (insert i S) ≤ mass V T :=
    sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => by positivity)
  have heq : mass V (insert i S) = 7 * ((H i).index:ℚ)⁻¹ + mass H S := by
    rw [← he,← hi',mass,sum_insert hi]
    rfl
  have ha : mass H (univ.filter fun j => Mark (H j)) + mass H S = 1 :=
    (sum_filter_add_sum_filter_not univ (fun j => Mark (H j)) (fun j => ((H j).index:ℚ)⁻¹)).trans P.mass
  linarith

end HerzogSchonheim
