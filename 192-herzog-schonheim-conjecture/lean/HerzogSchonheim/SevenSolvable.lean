module

public import HerzogSchonheim.SevenIndex
public import HerzogSchonheim.List2520
public import HerzogSchonheim.TwoThree
import all HerzogSchonheim.SolvableLift

/-! # Prime extensions suffice for the subgroup orders in the incidence tests -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7
open Subgroup
open scoped Classical

def small := [1,2,3,4,5,6,7,8,9,10,12,18,20,21,24,36]

private theorem large_sylow {H : Subgroup Alt7} {p : ℕ} [Fact p.Prime]
    (hp : p = 5 ∨ p = 7) (hd : p ∣ Nat.card H) (htu : Nat.card H ≤ 4*p)
    (hu : Nat.card H ∣ 12*p) : Group.IsSolvable H := by
  let P : Sylow p H := Classical.arbitrary _
  have hs := sylow_size hp hd P
  have he := (P : Subgroup H).index_mul_card
  rw [hs] at he
  have hm : (P : Subgroup H).index ≤ 4 :=
    Nat.le_of_mul_le_mul_right (he.trans_le htu) (Fact.out : p.Prime).pos
  have hl : Nat.card (Sylow p H) ≤ 4 :=
    (Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite) P.card_dvd_index).trans hm
  have hc := card_sylow_modEq_one p H
  have hn : Nat.card (Sylow p H) = 1 := by
    change Nat.card (Sylow p H) % p = 1 % p at hc
    rcases hp with rfl|rfl <;> omega
  have : (P : Subgroup H).Normal := normalizer_eq_top_iff.mp
    (index_eq_one.mp (P.card_eq_index_normalizer.symm.trans hn))
  rw [Group.isSolvable_iff_subgroup_quotient (P : Subgroup H)]
  have := P.isPGroup'.isNilpotent
  refine ⟨inferInstance,solvable_two_three (a := 2) (b := 1) ?_⟩
  exact Nat.dvd_of_mul_dvd_mul_right (Fact.out : p.Prime).pos ((dvd_of_eq he).trans hu)

theorem small_solvable {H : Subgroup Alt7} (hs : Nat.card H ∈ small) :
    Group.IsSolvable H := by
  have test : ∀ a ∈ small, a ∣ 72 ∨ (5 ∣ a ∧ a ≤ 4*5 ∧ a ∣ 12*5) ∨
      (7 ∣ a ∧ a ≤ 4*7 ∧ a ∣ 12*7) := by decide +kernel
  rcases test _ hs with h|⟨h,h',h''⟩|⟨h,h',h''⟩
  · exact solvable_two_three (a := 3) (b := 2) h
  · have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact large_sylow (.inl rfl) h h' h''
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact large_sylow (.inr rfl) h h' h''

theorem small_step {H : Subgroup Alt7} (hs : Nat.card H ∈ small) (hn : Nat.card H ≠ 1) :
    ∃ B : Subgroup H, B.Normal ∧ B.index.Prime := by
  have := small_solvable hs
  obtain ⟨B,hb,hp,_⟩ := solvable_step (MonoidHom.id H) (by
    intro he
    have hu := congrArg Subgroup.index he
    rw [MonoidHom.ker_id,index_bot,index_top] at hu
    exact hn hu)
  exact ⟨B,hb,hp⟩

end HerzogSchonheim.Exponents.Alt7
