module

public import HerzogSchonheim.UnionIncrement

/-! # The pair and triple intersections of translated subgroups -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Fintype G]

structure Piece (G : Type*) [Group G] where
  group : Subgroup G
  rep : G

namespace Piece

def set (A : Piece G) : Set G := A.rep • (A.group : Set G)
noncomputable def size (A : Piece G) := Nat.card A.group
noncomputable def meet (A B : Piece G) := (A.set ∩ B.set).ncard

variable {A B C : Piece G}

omit [Fintype G] in
theorem translate {x : G} (h : x ∈ A.set) : A.set = x • (A.group : Set G) :=
  (leftCoset_eq_iff _).mpr ((mem_leftCoset_iff _).mp h)

omit [Fintype G] in
theorem size_set (A : Piece G) : A.set.ncard = A.size := by
  rw [set,← Nat.card_coe_set_eq]
  exact Nat.card_congr (Subgroup.leftCosetEquivSubgroup A.rep)

omit [Fintype G] in
theorem meet_eq (h : 0 < A.meet B) : A.meet B = Nat.card (A.group ⊓ B.group : Subgroup G) := by
  obtain ⟨x,hx,hy⟩ := Set.nonempty_of_ncard_ne_zero h.ne'
  have he : A.set ∩ B.set = x • ((A.group ⊓ B.group : Subgroup G) : Set G) := by
    rw [translate hx,translate hy]
    ext y
    simp [mem_leftCoset_iff]
  rw [meet,he,← Nat.card_coe_set_eq]
  exact Nat.card_congr (Subgroup.leftCosetEquivSubgroup x)

theorem meet_le (A B : Piece G) : A.meet B ≤ A.size.gcd B.size := by
  by_cases h : 0 < A.meet B
  · rw [meet_eq h]
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ Nat.card_pos)
      (Nat.dvd_gcd (Subgroup.card_dvd_of_le inf_le_left) (Subgroup.card_dvd_of_le inf_le_right))
  omega

omit [Fintype G] in
theorem meet_gap {m : ℕ} (hm : A.size.gcd B.size = m) (h : A.meet B < m) :
    2 * A.meet B ≤ m := by
  by_cases h0 : 0 < A.meet B
  · have hd : A.meet B ∣ m := by
      rw [← hm,meet_eq h0]
      exact Nat.dvd_gcd (Subgroup.card_dvd_of_le inf_le_left) (Subgroup.card_dvd_of_le inf_le_right)
    obtain ⟨t,ht⟩ := hd
    have hu : 2 ≤ t := by
      by_contra! hle
      exact h.not_ge (ht.trans_le (by simpa using Nat.mul_le_mul_left (A.meet B) (show t ≤ 1 by omega)))
    exact (Nat.mul_le_mul_right _ hu).trans_eq ((mul_comm _ _).trans ht.symm)
  omega

omit [Fintype G] in
private theorem index_meet (h : 0 < A.meet B) :
    (B.group.subgroupOf A.group).index = A.size / A.meet B := by
  have he : (B.group.subgroupOf A.group).index * A.meet B = A.size := by
    rw [meet_eq h,inf_comm]
    exact Subgroup.relIndex_mul_card _ _
  rw [← he,Nat.mul_div_cancel _ h]

theorem triple (hab : 0 < A.meet B) (hac : 0 < A.meet C)
    (hc : Nat.Coprime (A.size / A.meet B) (A.size / A.meet C)) :
    1 ≤ (A.set ∩ B.set ∩ C.set).ncard := by
  obtain ⟨x,hx,hb⟩ := Set.nonempty_of_ncard_ne_zero hab.ne'
  obtain ⟨y,hy,hd⟩ := Set.nonempty_of_ncard_ne_zero hac.ne'
  let u : A.group := ⟨x⁻¹*y,(mem_leftCoset_iff _).mp ((translate hx) ▸ hy : y ∈ x • (A.group : Set G))⟩
  let V := B.group.subgroupOf A.group
  let W := C.group.subgroupOf A.group
  have h : ¬Disjoint ((1 : A.group) • (V : Set A.group)) (u • (W : Set A.group)) :=
    fun e => not_coprime_of_disjoint e (by rw [show V.index = _ from index_meet hab,
      show W.index = _ from index_meet hac];exact hc)
  obtain ⟨z,hz,hz'⟩ := Set.not_disjoint_iff.mp h
  have h1 : z.val ∈ B.group := by
    rw [mem_leftCoset_iff,inv_one,one_mul] at hz
    exact hz
  have h2 : y⁻¹ * (x * z.val) ∈ C.group := by
    rw [mem_leftCoset_iff] at hz'
    change (x⁻¹ * y)⁻¹ * z.val ∈ C.group at hz'
    simpa [mul_assoc] using hz'
  apply (Set.ncard_pos (s := A.set ∩ B.set ∩ C.set)).mpr
  refine ⟨x * z.val,⟨?_,?_⟩,?_⟩
  · rw [translate hx]
    exact ⟨_,z.property,rfl⟩
  · rw [translate hb]
    exact ⟨_,h1,rfl⟩
  rw [translate hd,mem_leftCoset_iff]
  exact h2

end Piece
end HerzogSchonheim.Exponents
