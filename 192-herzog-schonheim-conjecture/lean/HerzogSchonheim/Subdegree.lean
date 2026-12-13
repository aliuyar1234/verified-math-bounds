module

public import HerzogSchonheim.DoubleOrbit
import Mathlib.Algebra.Group.Pointwise.Set.Card

/-! # A Sylow subgroup forces large suborbits in a primitive action -/

public section
namespace HerzogSchonheim
open MulAction Subgroup
open scoped Classical Pointwise
variable {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X] {p : ℕ}

private def atPoint (G : Type*) [Group G] [MulAction G X] (p : ℕ) (x : X) :=
  {P : Sylow p G | (P : Subgroup G) ≤ stabilizer G x}

omit [Finite G] [Finite X] in
private theorem at_translate (g : G) (x : X) : g • atPoint G p x = atPoint G p (g • x) := by
  ext P
  conv_lhs => rw [← Set.smul_mem_smul_set_iff (a := g⁻¹),inv_smul_smul]
  change (↑(g⁻¹ • P) : Subgroup G) ≤ stabilizer G x ↔ (P : Subgroup G) ≤ stabilizer G (g • x)
  rw [stabilizer_smul_eq_stabilizer_map_conj]
  change (P : Subgroup G).map (MulAut.conj g⁻¹).toMonoidHom ≤ stabilizer G x ↔ _
  rw [map_le_iff_le_comap]
  apply iff_of_eq
  apply congrArg (fun U : Subgroup G => (P : Subgroup G) ≤ U)
  ext t
  rw [mem_comap,mem_map_equiv]
  change g⁻¹ * t * (g⁻¹)⁻¹ ∈ stabilizer G x ↔ g⁻¹ * t * g ∈ stabilizer G x
  rw [inv_inv]

theorem subdegree_min [IsPreprimitive G X] [Nontrivial X] (hp : p.Prime)
    {x y : X} (hxy : x ≠ y) (hx : ¬p ∣ (stabilizer G x).index)
    (ha : p ∣ (stabilizer G x).normalCore.index) :
    p ≤ (orbit (stabilizer G x) y).ncard := by
  have : Fact p.Prime := ⟨hp⟩
  let A := stabilizer G x
  let S := atPoint G p x
  by_contra! hlt
  have hs : S ⊆ atPoint G p y := by
    intro P hP
    have hu : orbit P y ⊆ orbit A y := by
      rintro _ ⟨t,rfl⟩
      exact ⟨⟨t.val,(show (P : Subgroup G) ≤ A from hP) t.property⟩,rfl⟩
    have hh := (Set.ncard_le_ncard hu).trans_lt hlt
    obtain ⟨k,hk⟩ := P.isPGroup'.card_orbit y
    rw [Nat.card_coe_set_eq] at hk
    have he : (orbit P y).ncard = 1 := by
      cases k with
      | zero => simpa using hk
      | succ k =>
        rw [hk] at hh
        exact False.elim (hh.not_ge (Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self _ (by omega))))
    let := Fintype.ofFinite (orbit P y)
    have hf : y ∈ fixedPoints P X :=
      mem_fixedPoints_iff_card_orbit_eq_one.mpr (by rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,he])
    exact fun t ht => mem_stabilizer_iff.mpr (hf (⟨t,ht⟩ : P))
  obtain ⟨g,rfl⟩ := exists_smul_eq G x y
  rw [← at_translate] at hs
  have hg : g ∈ stabilizer G S := mem_stabilizer_iff.mpr
    (Set.eq_of_subset_of_ncard_le hs (Set.ncard_smul_set g S).le).symm
  have hl : A ≤ stabilizer G S := by
    intro a ha
    apply mem_stabilizer_iff.mpr
    rw [show S = _ from rfl,at_translate,mem_stabilizer_iff.mp ha]
  have hlt : A < stabilizer G S := lt_of_le_not_ge hl (fun h => hxy (mem_stabilizer_iff.mp (h hg)).symm)
  have ht := (IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G x).2 _ hlt
  obtain ⟨P,hP⟩ := sylow_of_index hx
  have hu : (P : Subgroup G) ≤ A.normalCore := by
    intro a ha b
    have hb : b • S = S := mem_stabilizer_iff.mp (show b ∈ stabilizer G S by rw [ht];trivial)
    have hmem : b • P ∈ S := hb ▸ Set.smul_mem_smul_set (show P ∈ S from hP)
    exact (show (↑(b • P) : Subgroup G) ≤ A from hmem) ⟨a,ha,rfl⟩
  exact P.not_dvd_index (ha.trans (index_dvd_of_le hu))

end HerzogSchonheim
