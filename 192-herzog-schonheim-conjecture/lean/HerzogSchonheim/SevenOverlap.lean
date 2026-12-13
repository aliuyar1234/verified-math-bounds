module

public import HerzogSchonheim.IndependentEight
public import HerzogSchonheim.TripleExclusion

/-! # Coincident seven-point orbits force commutation in the image -/

public section
namespace HerzogSchonheim
open Subgroup MulAction
open scoped Classical Pointwise
variable {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X]
    {P Q R : Subgroup G}

omit [Finite G] [Finite X] in
theorem seven_orbit_commute (hQ : IsPGroup 7 Q) {x : X} (hx : (orbit Q x).ncard = 7)
    {a b : G} (ha : a ∈ Q) (hb : b ∈ Q) : a • b • x = b • a • x := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let f := toPermHom Q (orbit Q x)
  have hc : Nat.card (orbit Q x) = 7 := (Nat.card_coe_set_eq _).trans hx
  have : Finite (orbit Q x) := Nat.finite_of_card_ne_zero (by omega)
  have hr : IsPGroup 7 f.range := by rw [MonoidHom.range_eq_map];exact (hQ.to_subgroup ⊤).map _
  have hn : IsCyclic f.range := by
    obtain ⟨k,hk⟩ := hr.exists_card_eq
    have hu := f.range.card_subgroup_dvd_card
    rw [Nat.card_perm,hc,hk] at hu
    rcases k with _ | _ | k
    · have : Subsingleton f.range := Nat.card_eq_one_iff_unique.mp hk |>.1
      infer_instance
    · exact isCyclic_of_prime_card (p := 7) hk
    exact False.elim ((by decide : ¬7^2 ∣ Nat.factorial 7)
      ((pow_dvd_pow _ (show 2 ≤ k+2 by omega)).trans hu))
  let := IsCyclic.commGroup (α := f.range)
  have hh := congrArg Subtype.val (mul_comm (f.rangeRestrict ⟨a,ha⟩) (f.rangeRestrict ⟨b,hb⟩))
  exact congrArg Subtype.val (Equiv.congr_fun hh (⟨x,mem_orbit_self _⟩ : orbit Q x))

omit [Finite G] in
theorem seven_orbit_superset (hQ : IsPGroup 7 Q) (hPQ : P ≤ Q)
    (hc : Nat.card X < 49) {x : X} (hx : (orbit P x).ncard = 7) :
    orbit Q x = orbit P x := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hs : orbit P x ⊆ orbit Q x := by
    rintro _ ⟨u,rfl⟩
    exact ⟨⟨_,hPQ u.property⟩,rfl⟩
  refine (Set.eq_of_subset_of_ncard_le hs ?_).symm
  obtain ⟨k,hk⟩ := hQ.card_orbit x
  rw [Nat.card_coe_set_eq] at hk
  have ht := Set.ncard_le_card (orbit Q x)
  rcases k with _ | _ | k
  · rw [hk,hx];decide
  · rw [hk,hx];decide
  have hu := Nat.pow_le_pow_right (by decide : 0 < 7) (show 2 ≤ k+2 by omega)
  omega

omit [Finite G] in
theorem seven_overlap (hQ : IsPGroup 7 Q) (hR : IsPGroup 7 R)
    (hPQ : P ≤ Q) (hPR : P ≤ R) (hc : Nat.card X < 49)
    {x : X} (hx : (orbit P x).ncard = 7)
    {a b : G} (ha : a ∈ Q) (hb : b ∈ R) : a • b • x = b • a • x := by
  have hq := seven_orbit_superset hQ hPQ hc hx
  have hr := seven_orbit_superset hR hPR hc hx
  obtain ⟨u,hu⟩ := (show a • x ∈ orbit P x by rw [← hq];exact ⟨⟨a,ha⟩,rfl⟩)
  obtain ⟨v,hv⟩ := (show b • x ∈ orbit P x by rw [← hr];exact ⟨⟨b,hb⟩,rfl⟩)
  change u.val • x = a • x at hu
  change v.val • x = b • x at hv
  have hcq : (orbit Q x).ncard = 7 := by rwa [hq]
  have hcr : (orbit R x).ncard = 7 := by rwa [hr]
  rw [← hv,seven_orbit_commute hQ hcq ha (hPQ v.property),← hu,
    seven_orbit_commute hQ hcq (hPQ v.property) (hPQ u.property),
    hv,seven_orbit_commute hR hcr (hPR u.property) hb]

end HerzogSchonheim
