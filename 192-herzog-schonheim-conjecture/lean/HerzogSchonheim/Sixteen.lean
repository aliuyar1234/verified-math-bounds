module

public import HerzogSchonheim.BlockCharacters
public import HerzogSchonheim.FifteenPartner

/-! # Sylow restrictions for a primitive action of degree sixteen -/

public section
namespace HerzogSchonheim
open MulAction Subgroup
open scoped Classical Pointwise
variable {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X] {A B : Subgroup G}

private theorem sixteen_orbit (hc : Nat.card X = 16) (ht : IsMultiplyPretransitive G X 2)
    {p : ℕ} (hp : Nat.Prime p) (h : p = 3 ∨ p = 5) (hb : ¬p ∣ B.index) :
    ∃ x : X, (orbit B x).ncard ≡ 1 [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p B := Classical.arbitrary _
  let Q := (P : Subgroup B).map B.subtype
  have hn : ¬p ∣ Q.index := by
    rw [show Q = _ from rfl,index_map_subtype]
    exact hp.not_dvd_mul P.not_dvd_index hb
  obtain ⟨x,hx⟩ := P.isPGroup'.nonempty_fixed_point_of_prime_not_dvd_card X
    (by rcases h with rfl | rfl <;> rw [hc] <;> decide)
  have hf (y : X) (hy : y ∈ fixedPoints P X) : Q ≤ stabilizer G y := by
    rintro _ ⟨k,hk,rfl⟩
    exact mem_stabilizer_iff.mpr (hy ⟨k,hk⟩)
  have hu (y : X) (hy : y ∈ fixedPoints P X) : x = y := by
    by_contra he
    have hh := ht.index_of_fixingSubgroup_mul (Set.ncard_pair he)
    rw [hc,show (16-2 : ℕ).factorial = 87178291200 by decide,
      show Nat.factorial 16 = 20922789888000 by decide] at hh
    have hl : Q ≤ fixingSubgroup G ({x,y} : Set X) := by
      intro g hg
      exact (mem_fixingSubgroup_iff G).mpr (by
        intro z hz
        rcases hz with rfl | (rfl : z = y)
        · exact mem_stabilizer_iff.mp (hf _ hx hg)
        exact mem_stabilizer_iff.mp (hf _ hy hg))
    apply hn
    refine dvd_trans ?_ (index_dvd_of_le hl)
    rcases h with rfl | rfl <;> omega
  let o : orbit B x := ⟨x,mem_orbit_self _⟩
  have hfix : fixedPoints P (orbit B x) = {o} := by
    ext z
    constructor
    · intro hz
      exact Set.mem_singleton_iff.mpr (Subtype.ext (hu z.val
        (fun g => congrArg Subtype.val (hz g))).symm)
    rintro (rfl : z = o)
    exact fun g => Subtype.ext (hx g)
  have hm := P.isPGroup'.card_modEq_card_fixedPoints (orbit B x)
  rw [hfix,Nat.card_coe_set_eq,Nat.card_coe_set_eq,Set.ncard_singleton] at hm
  exact ⟨x,hm⟩

theorem primitive_sixteen (ha : A.index = 16) (h7 : 7 ∣ A.normalCore.index)
    (hpr : IsPreprimitive G (G ⧸ A)) {a b : G}
    (hd : Disjoint (a • (A : Set G)) (b • (B : Set G))) :
    8 ∣ B.index ∨ 20 ∣ B.index ∨ 30 ∣ B.index := by
  let X := G ⧸ A
  let x : X := QuotientGroup.mk (1:G)
  have he : stabilizer G x = A := stabilizer_quotient _
  have hx : Nat.card X = 16 := ha
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have ht := two_of_subdegrees (G := G) (x := x) (by decide : Nat.Prime 7)
    (by rw [he,ha];decide) (by rwa [he]) (.inr ⟨.inl hx,rfl⟩)
  have h2 : 2 ∣ B.index := by
    by_contra hn
    apply not_coprime_of_disjoint hd
    rw [ha]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr hn).pow_left 4
  by_cases h8 : 8 ∣ B.index
  · exact .inl h8
  have h5 : 5 ∣ B.index := by
    by_contra hn
    obtain ⟨y,hy⟩ := sixteen_orbit hx ht (by decide) (.inr rfl) hn
    have hl : (orbit B y).ncard < 16 := (Set.ncard_lt_card (intransitive_of_disjoint hd y)).trans_eq hx
    have hd' := orbit_multiple B y
    rw [hx] at hd'
    unfold Nat.ModEq at hy
    have hh : (orbit B y).ncard = 1 ∨ (orbit B y).ncard = 6 ∨ (orbit B y).ncard = 11 := by omega
    rcases hh with hh | hh | hh <;> rw [hh] at hd' <;> omega
  by_cases h4 : 4 ∣ B.index
  · omega
  by_cases h3 : 3 ∣ B.index
  · omega
  obtain ⟨y,hy⟩ := sixteen_orbit hx ht (by decide) (.inl rfl) h3
  have hl : (orbit B y).ncard < 16 := (Set.ncard_lt_card (intransitive_of_disjoint hd y)).trans_eq hx
  have hd' := orbit_multiple B y
  rw [hx] at hd'
  unfold Nat.ModEq at hy
  have hh : (orbit B y).ncard = 1 ∨ (orbit B y).ncard = 4 ∨ (orbit B y).ncard = 7 ∨
      (orbit B y).ncard = 10 ∨ (orbit B y).ncard = 13 := by omega
  rcases hh with hh | hh | hh | hh | hh <;> rw [hh] at hd' <;> omega

end HerzogSchonheim
