module

public import HerzogSchonheim.Contacts
import all HerzogSchonheim.Contacts
import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Tactic.NormNum

/-! # A common normalizer limits contacts with cosets of order five or ten -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Fintype G]

def NoHalf (G : Type*) [Group G] : Prop :=
  ∀ A : Subgroup G, Nat.card A = 12 → ∀ B : Subgroup A, B.index ≠ 2

private theorem normal_three {A : Type*} [Group A] [Finite A]
    (h : ∀ B : Subgroup A, B.index ≠ 2) (B : Subgroup A) (he : B.index = 3) : B.Normal := by
  let f := MulAction.toPermHom A (A ⧸ B)
  have hc : Nat.card f.range = B.normalCore.index := by
    rw [B.normalCore_eq_ker,Subgroup.index_ker]
  have hd := B.index_normalCore_dvd_factorial_index
  rw [he,show Nat.factorial 3 = 6 by decide] at hd
  have hh : 3 ∣ B.normalCore.index := he ▸ Subgroup.index_dvd_of_le B.normalCore_le
  have hk : B.normalCore.index ≤ 6 := Nat.le_of_dvd (by decide) hd
  have h3 : B.normalCore.index = 3 := by
    by_contra ht
    have hpos : 0 < B.normalCore.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have h6 : B.normalCore.index = 6 := by omega
    let := Fintype.ofFinite (A ⧸ B)
    let := Classical.typeDecidableEq (A ⧸ B)
    have h6' : Nat.card (Equiv.Perm (A ⧸ B)) = 6 := by rw [Nat.card_perm];change B.index.factorial = 6;rw [he];decide
    have hf : Function.Surjective f := MonoidHom.range_eq_top.mp
      (Subgroup.eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top,hc,h6,h6']))
    let L := alternatingGroup (A ⧸ B)
    apply h (L.comap f)
    rw [Subgroup.index_comap_of_surjective L hf]
    have hn : Nontrivial (A ⧸ B) := Finite.one_lt_card_iff_nontrivial.mp
      (by change 1 < B.index;omega)
    exact alternatingGroup.index_eq_two
  have hle : B.normalCore = B := Subgroup.eq_of_le_of_card_ge B.normalCore_le (by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3)
    exact le_of_eq ((show 3 * Nat.card B = Nat.card A from he ▸ B.index_mul_card).trans
      (show Nat.card A = 3 * Nat.card B.normalCore from h3 ▸ B.normalCore.index_mul_card.symm)))
  exact hle ▸ B.normalCore_normal

namespace Piece
variable {A B C D : Piece G}

theorem no_six_meet (h : NoHalf G) (ha : A.size = 12) (hb : B.size = 18) : A.meet B ≤ 3 := by
  have hu := meet_le A B
  rw [ha,hb,show Nat.gcd 12 18 = 6 by decide] at hu
  by_cases he : A.meet B = 6
  · have hm := index_meet (A := A) (B := B) (by omega)
    rw [ha,he] at hm
    exact False.elim (h A.group ha _ hm)
  have hh := meet_gap (A := A) (B := B) (m := 6) (by rw [ha,hb];decide) (by omega)
  omega

theorem normal_contact [IsSimpleGroup G] (hg : Nat.card G = 360) (h : NoHalf G)
    (pair : (A.size = 12 ∧ B.size = 8 ∧ A.meet B = 4) ∨
      (A.size = 6 ∧ B.size = 9 ∧ A.meet B = 3))
    (hd : D.size = 5 ∨ D.size = 10) :
    (D.set ∩ (A.set ∪ B.set)).ncard ≤ D.size / 5 := by
  have hab : 0 < A.meet B := by omega
  have hba : B.meet A = A.meet B := by rw [meet,meet,Set.inter_comm]
  let L := A.group ⊓ B.group
  let K := Subgroup.normalizer (L : Set G)
  have hA : A.group ≤ K := by
    unfold K L
    rw [inf_comm,← Subgroup.normal_subgroupOf_iff_le_normalizer_inf]
    have hx := index_meet hab
    rcases pair with ⟨ha,_,hm⟩ | ⟨ha,_,hm⟩
    · rw [ha,hm] at hx
      exact normal_three (h _ ha) _ hx
    rw [ha,hm] at hx
    exact Subgroup.normal_of_index_eq_two hx
  have hB : B.group ≤ K := by
    apply Subgroup.normal_subgroupOf_iff_le_normalizer_inf.mp
    have hx := index_meet (A := B) (B := A) (by omega)
    rw [hba] at hx
    apply Subgroup.normal_of_index_eq_minFac_card
    change _ = B.size.minFac
    rcases pair with ⟨_,hb,hm⟩ | ⟨_,hb,hm⟩ <;> rw [hx,hb,hm] <;> decide +kernel
  have hk : K ≠ ⊤ := by
    intro ht
    have hn : L.Normal := Subgroup.normalizer_eq_top_iff.mp ht
    have hl : Nat.card L = A.meet B := (meet_eq hab).symm
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal L with h0 | h0
    · rw [h0,Subgroup.card_bot] at hl; omega
    rw [h0,Subgroup.card_top,hg] at hl
    omega
  have hmin : 6 ≤ K.index := by
    have he := (IsSimpleGroup.eq_bot_or_eq_top_of_normal K.normalCore).resolve_right
      (fun he => hk (top_unique (he.ge.trans K.normalCore_le)))
    have hh := K.index_normalCore_dvd_factorial_index
    rw [he,Subgroup.index_bot,hg] at hh
    by_contra! hlt
    exact (by decide : ¬360 ∣ Nat.factorial 5) (hh.trans (Nat.factorial_dvd_factorial (by omega)))
  have hb : Nat.card K ≤ 60 := by
    have hu := Nat.mul_le_mul_right (Nat.card K) hmin
    rw [K.index_mul_card,hg] at hu
    omega
  have hk5 : ¬5 ∣ Nat.card K := by
    have ha' : A.size ∣ Nat.card K := Subgroup.card_dvd_of_le hA
    have hb' : B.size ∣ Nat.card K := Subgroup.card_dvd_of_le hB
    have hpos : 0 < Nat.card K := Nat.card_pos
    rcases pair with ⟨ha,hb,_⟩ | ⟨ha,hb,_⟩ <;> rw [ha] at ha' <;> rw [hb] at hb' <;> omega
  obtain ⟨x,hx,hy⟩ := Set.nonempty_of_ncard_ne_zero hab.ne'
  let Q : Piece G := ⟨K,x⟩
  have hu : A.set ∪ B.set ⊆ Q.set := by
    rw [translate hx,translate hy]
    exact Set.union_subset (fun _ ⟨a,ha,he⟩ => ⟨a,hA ha,he⟩) (fun _ ⟨b,hb,he⟩ => ⟨b,hB hb,he⟩)
  refine (Set.ncard_le_ncard (Set.inter_subset_inter_right D.set hu)).trans
    ((meet_le D Q).trans ?_)
  have ha := Nat.gcd_dvd_left D.size Q.size
  have hh : ¬5 ∣ D.size.gcd Q.size := fun h => hk5 (h.trans (Nat.gcd_dvd_right _ _))
  have hl := Nat.le_of_dvd (by omega : 0 < D.size) ha
  have hu : ∀ t ∈ ({5,10} : Finset ℕ), ∀ u ∈ range (t+1), u ∣ t → ¬5 ∣ u → u ≤ t/5 := by decide
  exact hu D.size (by simpa using hd) _ (mem_range.mpr (Nat.lt_succ_of_le hl)) ha hh

end Piece
end HerzogSchonheim.Exponents
