module

public import HerzogSchonheim.ClassThree
public import HerzogSchonheim.CoreFive
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.GroupAction.ConjAct

/-! # Solvability for orders supported on two and three -/

public section
namespace HerzogSchonheim
open MulAction Subgroup ConjAct
open scoped Classical
universe u
variable {G : Type u} [Group G] [Finite G] {a b : ℕ}

private theorem simple_two_three [IsSimpleGroup G] (hd : Nat.card G ∣ 2^a*3^b) :
    Group.IsSolvable G := by
  let := Fintype.ofFinite G
  by_cases h2 : 2 ∣ Nat.card G
  swap
  · have hu := ((Nat.prime_two.coprime_iff_not_dvd.mpr h2).pow_left a).symm.dvd_of_dvd_mul_left hd
    obtain ⟨k,_,he⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hu
    have := (IsPGroup.of_card he).isNilpotent
    infer_instance
  let P : Sylow 2 G := Classical.arbitrary _
  have hp : 2 ∣ Nat.card P :=
    (Nat.prime_two.dvd_mul.mp (show 2 ∣ (P : Subgroup G).index * Nat.card P by
      rwa [index_mul_card])).resolve_left P.not_dvd_index
  have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp
    (Nat.le_of_dvd Nat.card_pos hp)
  have hc := P.isPGroup'.center_nontrivial
  obtain ⟨k,hk,hk'⟩ := ((P.isPGroup'.to_subgroup (center P)).nontrivial_iff_card).mp hc
  obtain ⟨t,ht⟩ := exists_prime_orderOf_dvd_card' 2 (G := center P)
    (by rw [hk'];exact dvd_pow_self _ hk.ne')
  let z : G := t.val.val
  have ho : orderOf z = 2 := by rw [show z = _ from rfl,orderOf_coe,orderOf_coe,ht]
  have hz : z*z = 1 := by rw [← sq,← ho,pow_orderOf_eq_one]
  by_cases h : z ∈ center G
  · have hb : center G ≠ ⊥ := by
      intro he
      rw [he,mem_bot] at h
      rw [h,orderOf_one] at ho
      contradiction
    have he := (IsSimpleGroup.eq_bot_or_eq_top_of_normal (center G)).resolve_left hb
    exact IsSimpleGroup.comm_iff_isSolvable.mp fun x y =>
      mem_center_iff.mp (show y ∈ center G by rw [he];trivial) x
  have hn : ∃ x, x*z*x⁻¹ ≠ z := by
    by_contra! hh
    exact h (mem_center_iff.mpr fun x => mul_inv_eq_iff_eq_mul.mp (hh x))
  let S := orbit (ConjAct G) z
  let s := (Set.toFinite S).toFinset
  have hs : Involution.ClassOf s z := by
    intro y
    rw [show s = _ from rfl,Set.Finite.mem_toFinset,mem_orbit_iff]
    exact ⟨fun ⟨g,hg⟩ => ⟨ofConjAct g,hg⟩,fun ⟨g,hg⟩ => ⟨toConjAct g,hg⟩⟩
  have hle : (P : Subgroup G) ≤ (stabilizer (ConjAct G) z).comap (toConjAct (G := G)).toMonoidHom := by
    intro x hx
    have hzx : x*z = z*x := congrArg Subtype.val (mem_center_iff.mp t.property (⟨x,hx⟩ : P))
    exact mem_stabilizer_iff.mpr (show x*z*x⁻¹ = z by rw [hzx,mul_inv_cancel_right])
  have hi := index_dvd_of_le hle
  rw [index_comap_of_surjective _ (toConjAct (G := G)).surjective,index_stabilizer,Set.ncard_eq_toFinset_card] at hi
  have hodd : ¬2 ∣ s.card := fun h => P.not_dvd_index (h.trans hi)
  have hv := ((Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_left a).symm.dvd_of_dvd_mul_left
    (hi.trans ((P : Subgroup G).index_dvd_card.trans hd))
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hv
  exact False.elim (Involution.no_class_three hs hz hn hj)

theorem solvable_two_three (hd : Nat.card G ∣ 2^a*3^b) : Group.IsSolvable G := by
  suffices hh : ∀ n : ℕ, ∀ {A : Type u} [Group A] [Finite A],
      Nat.card A = n → Nat.card A ∣ 2^a*3^b → Group.IsSolvable A from hh _ rfl hd
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A _ _ he hd
    cases subsingleton_or_nontrivial A with
    | inl h => infer_instance
    | inr h =>
      by_cases hs : ∀ N : Subgroup A, N.Normal → N = ⊥ ∨ N = ⊤
      · have : IsSimpleGroup A := ⟨fun N hN => hs N hN⟩
        exact simple_two_three hd
      push Not at hs
      obtain ⟨N,hN,hb,ht⟩ := hs
      rw [Group.isSolvable_iff_subgroup_quotient N]
      have h1 : Nat.card N < n := by
        rw [← he,← N.index_mul_card]
        exact lt_mul_of_one_lt_left Nat.card_pos (one_lt_index_of_ne_top ht)
      have h2 : N.index < n := by
        rw [← he,← N.index_mul_card]
        exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero index_ne_zero_of_finite)
          (Finite.one_lt_card_iff_nontrivial.mpr (N.nontrivial_iff_ne_bot.mpr hb))
      exact ⟨ih _ h1 rfl (N.card_subgroup_dvd_card.trans hd),
        ih _ h2 (A := A ⧸ N) rfl (N.index_dvd_card.trans hd)⟩

end HerzogSchonheim
