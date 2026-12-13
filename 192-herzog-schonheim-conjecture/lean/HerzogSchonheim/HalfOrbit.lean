module

public import HerzogSchonheim.DoublePartner
import all HerzogSchonheim.DoublePartner
import Mathlib.Algebra.Group.Pointwise.Set.Card

/-! # Complementary halves from the parity of the orbit -/

public section
namespace HerzogSchonheim
open MulAction Subgroup
open scoped Pointwise Classical
variable {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X] [IsPretransitive G X]

omit [Finite G] [Finite X] in
theorem orbit_multiple (B : Subgroup G) (x : X) :
    Nat.card X ∣ (orbit B x).ncard * B.index := by
  have hh := index_dvd_of_le (inf_le_left : stabilizer G x ⊓ B ≤ stabilizer G x)
  rwa [index_stabilizer_of_transitive,index_inf,relIndex,stabilizer_subgroupOf,index_stabilizer] at hh

omit [Finite G] in
theorem half_eq {r t : ℕ} (hx : Nat.card X = 2*r)
    {B : Subgroup G} (hb : B.index = 2*t) (x : X) (h : orbit B x ≠ Set.univ) :
    (orbit B x).ncard = r ∨ ¬r.Coprime t := by
  by_cases hc : r.Coprime t
  swap
  · exact .inr hc
  have hd := orbit_multiple B x
  rw [hx,hb,← mul_assoc,mul_comm _ 2,mul_assoc,Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at hd
  have hl := Set.ncard_lt_card h
  have hp : 0 < (orbit B x).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,mem_orbit_self _⟩
  obtain ⟨k,hk⟩ := hc.dvd_of_dvd_mul_right hd
  have he : k < 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left r h
    rw [mul_comm r 2] at this
    omega
  have hk1 : k = 1 := by
    by_contra! hn
    rw [show k = 0 by omega,mul_zero] at hk
    omega
  rw [hk1,mul_one] at hk
  exact .inl hk

omit [Finite G] [Finite X] [IsPretransitive G X] in
private theorem in_fixed_set {s : Set X} {B : Subgroup G}
    (hs : B ≤ stabilizer G s) {x : X} (hx : x ∈ s) : orbit B x ⊆ s := by
  rintro _ ⟨b,rfl⟩
  exact (mem_stabilizer_iff.mp (hs b.property)) ▸ Set.smul_mem_smul_set (a := b.val) hx

omit [Finite G] in
private theorem half_stabilizer {s : Set X} {B : Subgroup G} {r t : ℕ}
    (hs : B ≤ stabilizer G s) (hc : r.Coprime t)
    (hx : Nat.card X = 2*r) (hb : B.index = 2*t) (he : s.ncard = r)
    {x : X} (h : x ∈ s) : orbit B x = s := by
  have hu := in_fixed_set hs h
  have hn : orbit B x ≠ Set.univ := by
    intro hh
    rw [hh] at hu
    have := Set.ncard_le_ncard hu
    rw [Set.ncard_univ] at this
    have hp : 0 < s.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,h⟩
    omega
  exact Set.eq_of_subset_of_ncard_le hu (by rw [(half_eq hx hb x hn).resolve_right (not_not.mpr hc),he])

theorem complement_half {s : Set X} {r t : ℕ}
    (hr : r = 4 ∨ r = 8) (ht : ¬2 ∣ t) (hx : Nat.card X = 2*r)
    (he : s.ncard = r) (hb : (stabilizer G s).index = 2*t) :
    sᶜ ∈ orbit G s := by
  let B := stabilizer G s
  let P : Sylow 2 B := Classical.arbitrary _
  let Q := (P : Subgroup B).map B.subtype
  have hp : IsPGroup 2 Q := P.isPGroup'.map _
  have hq : Q ≤ B := map_subtype_le _
  have hi : Q.index = 2 * ((P : Subgroup B).index * t) := by
    rw [show Q = _ from rfl,index_map_subtype,show B.index = 2*t from hb,mul_left_comm]
  have ho : ¬2 ∣ (P : Subgroup B).index * t := Nat.prime_two.not_dvd_mul P.not_dvd_index ht
  have hc : r.Coprime ((P : Subgroup B).index * t) := by
    rcases hr with rfl | rfl
    · exact (Nat.prime_two.coprime_iff_not_dvd.mpr ho).pow_left 2
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr ho).pow_left 3
  let a : orbit G s := ⟨s,mem_orbit_self _⟩
  have ha : a ∈ fixedPoints Q (orbit G s) :=
    fun q => Subtype.ext (mem_stabilizer_iff.mp (hq q.property))
  have hd : 2 ∣ Nat.card (orbit G s) := by
    rw [Nat.card_coe_set_eq,← index_stabilizer,hb]
    exact dvd_mul_right _ _
  obtain ⟨b,hb',hne⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point (orbit G s) hd ha
  have hs : b.val.ncard = r := by
    obtain ⟨g,hg⟩ := b.property
    rw [← hg,Set.ncard_smul_set,he]
  have hle : Q ≤ stabilizer G b.val := fun q h =>
    mem_stabilizer_iff.mpr (congrArg Subtype.val (hb' (⟨q,h⟩ : Q)))
  have hsub : b.val ⊆ sᶜ := by
    intro x h h'
    have h1 := half_stabilizer hq hc hx hi he h'
    have h2 := half_stabilizer hle hc hx hi hs h
    exact hne (Subtype.ext (h1.symm.trans h2))
  have hh := Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_compl,hx,he,hs];omega)
  exact hh ▸ b.property

end HerzogSchonheim
