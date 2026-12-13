module

public import HerzogSchonheim.ThirteenPrimitive

/-! # The short orbit cannot distinguish just two points of a half -/

public section
namespace HerzogSchonheim
open MulAction Subgroup
open scoped Classical Pointwise
variable {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X]

theorem near_two [IsPretransitive G X] (hc : Nat.card X = 14 ∨ Nat.card X = 15)
    (Q : Sylow 13 G) {x : X} (hx : x ∉ fixedPoints Q X) :
    IsMultiplyPretransitive G X 2 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let H := stabilizer G x
  have hh : H.index = Nat.card X := index_stabilizer_of_transitive G x
  have ha : 13 ∣ H.normalCore.index := by
    by_contra hn
    have hu : (Q : Subgroup G) ≤ H := (sylow_le_kernel Q).trans
      ((Exponents.prime_le_residual (by decide : Nat.Prime 13) hn).trans H.normalCore_le)
    exact hx (fun q => mem_stabilizer_iff.mp (hu q.property))
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have ht := primitive_of_active (by decide : Nat.Prime 13) ha (by omega) (by omega)
  have : Nontrivial (G ⧸ H) := Finite.one_lt_card_iff_nontrivial.mp (show 1 < H.index by omega)
  have hpr : IsPreprimitive G X := by
    rw [← isCoatom_stabilizer_iff_preprimitive G x]
    rwa [← isCoatom_stabilizer_iff_preprimitive G (QuotientGroup.mk (1:G) : G ⧸ H),
      stabilizer_quotient] at ht
  have hu := long_transitive (by decide : Nat.Prime 13) hpr (Q : Subgroup G)
    Q.isPGroup' x hx (by omega) (by omega)
  exact isMultiplyPretransitive_of_le (n := Nat.card X-13+1) (by omega) (by omega)

omit [Finite G] in
theorem no_pair_slice {B : Subgroup G} {x : X} (ht : IsMultiplyPretransitive B (orbit B x) 2)
    (hc : (orbit B x).ncard = 14 ∨ (orbit B x).ncard = 15)
    (t : Set X) (hu : (stabilizer G t).index ≤ 40)
    (h : (orbit B x ∩ t).ncard = 2) : False := by
  let s := orbit B x
  let T : Set (orbit B x) := Subtype.val ⁻¹' (s ∩ t)
  have hh : T.ncard = 2 := by
    rw [show T = _ from rfl,Set.ncard_preimage_of_injective_subset_range Subtype.val_injective
      (fun z hz => ⟨⟨z,hz.1⟩,rfl⟩)]
    exact h
  have hle : stabilizer B t ≤ stabilizer B T := by
    intro g hg
    apply mem_stabilizer_iff.mpr
    ext y
    rw [← Set.smul_mem_smul_set_iff (a := g⁻¹),inv_smul_smul]
    have he : g.val⁻¹ • t = t := mem_stabilizer_iff.mp ((stabilizer B t).inv_mem hg)
    symm
    change y.val ∈ s ∩ t ↔ (g⁻¹ • y).val ∈ s ∩ t
    rw [Set.mem_inter_iff,Set.mem_inter_iff,and_iff_right y.property,and_iff_right (g⁻¹ • y).property]
    change y.val ∈ t ↔ g.val⁻¹ • y.val ∈ t
    exact (by simpa only [he] using (Set.smul_mem_smul_set_iff
      (a := g.val⁻¹) (s := t) (x := y.val)).symm)
  have hli : (stabilizer B t).index ≤ 40 := by
    rw [index_stabilizer]
    exact (Set.ncard_le_ncard (orbit_subgroup_subset _ _)).trans (by rwa [← index_stabilizer])
  have hn : (stabilizer B t).index ≠ 0 := by
    rw [index_stabilizer]
    exact ((Set.ncard_pos (Set.toFinite _)).mpr ⟨t,mem_orbit_self _⟩).ne'
  have hl := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (index_dvd_of_le hle)).trans hli
  rw [index_of_set (by rwa [hh]),hh,Nat.card_coe_set_eq] at hl
  rcases hc with h1|h1 <;> rw [h1] at hl <;> norm_num [Nat.choose] at hl

end HerzogSchonheim

