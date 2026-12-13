module

public import HerzogSchonheim.All2520
import all HerzogSchonheim.ThreeFour
import all HerzogSchonheim.Contacts

/-! # Exact savings from intersections through a common coset -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Piece
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Fintype G] {A B C : Piece G}

theorem triple_count (hab : 0 < A.meet B) (hac : 0 < A.meet C)
    (hc : Nat.Coprime (A.size / A.meet B) (A.size / A.meet C)) :
    A.meet B ≤ (A.size / A.meet C) * (A.set ∩ B.set ∩ C.set).ncard := by
  obtain ⟨x,⟨ha,hb⟩,hd⟩ := Set.nonempty_of_ncard_ne_zero
    (Nat.ne_of_gt (triple hab hac hc))
  let L := A.group ⊓ B.group
  have he : A.set ∩ B.set ∩ C.set = x • ((C.group ⊓ L : Subgroup G) : Set G) := by
    rw [translate ha,translate hb,translate hd]
    ext y
    simp [mem_leftCoset_iff,L,and_comm]
  have ht : (A.set ∩ B.set ∩ C.set).ncard = Nat.card (C.group ⊓ L : Subgroup G) := by
    rw [he,← Nat.card_coe_set_eq]
    exact Nat.card_congr (Subgroup.leftCosetEquivSubgroup x)
  rw [ht,meet_eq hab,← index_meet hac]
  have hu : C.group.relIndex L ≤ C.group.relIndex A.group :=
    Subgroup.relIndex_le_of_le_right inf_le_left Subgroup.index_ne_zero_of_finite
  exact (C.group.relIndex_mul_card L).symm.trans_le (Nat.mul_le_mul_right _ hu)

theorem triple_savings {a b c d : ℕ} (ha : A.size = a) (hb : B.size = b) (hc : C.size = c)
    (hs : 2*d ≤ a.gcd b ∧ 2*d ≤ a.gcd c ∧ 0 < d ∧
      (a/a.gcd b).Coprime (a/a.gcd c) ∧ 0 < a/a.gcd c ∧
      (a/a.gcd c)*d ≤ a.gcd b) :
    a + b + c + d ≤ (Trio A B C).ncard + a.gcd b + a.gcd c + B.meet C := by
  have h := three_identity A B C
  have h1 := meet_le A B
  have h2 := meet_le A C
  rw [ha,hb,hc] at h
  rw [ha,hb] at h1
  rw [ha,hc] at h2
  by_cases hab : A.meet B = a.gcd b
  swap
  · have := meet_gap (A := A) (B := B) (m := a.gcd b) (by rw [ha,hb]) (by omega)
    omega
  by_cases hac : A.meet C = a.gcd c
  swap
  · have := meet_gap (A := A) (B := C) (m := a.gcd c) (by rw [ha,hc]) (by omega)
    omega
  have ht := triple_count (A := A) (B := B) (C := C) (by omega) (by omega)
    (by rw [ha,hab,hac];exact hs.2.2.2.1)
  rw [ha,hab,hac] at ht
  have := Nat.le_of_mul_le_mul_left (hs.2.2.2.2.2.trans ht) hs.2.2.2.2.1
  omega

end HerzogSchonheim.Exponents.Piece

namespace HerzogSchonheim.Exponents.Alt7
open Piece

def Enough (l : List ℕ) (n : ℕ) := ∀ F : ℕ → Piece Alt7, (∀ a ∈ l, (F a).size = a) →
  n ≤ (pile F l).ncard

theorem triple_bound {l : List ℕ} {a b c d n : ℕ}
    (hs : 2*d ≤ a.gcd b ∧ 2*d ≤ a.gcd c ∧ 0 < d ∧
      (a/a.gcd b).Coprime (a/a.gcd c) ∧ 0 < a/a.gcd c ∧
      (a/a.gcd c)*d ≤ a.gcd b)
    (hm : a ∈ l ∧ b ∈ l ∧ c ∈ l)
    (hn : n + a.gcd b + a.gcd c + b.gcd c ≤ a + b + c + d) : Enough l n := by
  intro F hf
  obtain ⟨ha,hb,hc⟩ := hm
  have h := triple_savings (hf a ha) (hf b hb) (hf c hc) hs
  have hu := meet_le (F b) (F c)
  rw [hf b hb,hf c hc] at hu
  have ht : Trio (F a) (F b) (F c) ⊆ pile F l := by
    rintro x ((hx | hx) | hx)
    · exact ⟨a,ha,hx⟩
    · exact ⟨b,hb,hx⟩
    exact ⟨c,hc,hx⟩
  have := Set.ncard_le_ncard ht
  omega

theorem triple_rows : ∀ z ∈ manual, z.1.length = 3 → Enough z.1 z.2 := by
  have he : manual.filter (fun z => z.1.length = 3) =
      [([12,18,20],40),([9,12,20],34),([8,12,18],28),([8,9,12],22),
       ([6,9,20],30),([6,9,10],20),([6,8,9],18),([4,6,9],14)] := by decide +kernel
  intro z hz h
  have hu : z ∈ manual.filter (fun z => z.1.length = 3) := List.mem_filter.mpr ⟨hz,decide_eq_true h⟩
  rw [he] at hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact triple_bound (a := 12) (b := 20) (c := 18) (d := 2) (by decide) (by decide) (by decide)
  · exact triple_bound (a := 12) (b := 20) (c := 9) (d := 1) (by decide) (by decide) (by decide)
  · exact triple_bound (a := 12) (b := 8) (c := 18) (d := 2) (by decide) (by decide) (by decide)
  · exact triple_bound (a := 12) (b := 8) (c := 9) (d := 1) (by decide) (by decide) (by decide)
  · exact triple_bound (a := 6) (b := 9) (c := 20) (d := 1) (by decide) (by decide) (by decide)
  · exact triple_bound (a := 6) (b := 9) (c := 10) (d := 1) (by decide) (by decide) (by decide)
  · exact triple_bound (a := 6) (b := 9) (c := 8) (d := 1) (by decide) (by decide) (by decide)
  · exact triple_bound (a := 6) (b := 9) (c := 4) (d := 1) (by decide) (by decide) (by decide)

end HerzogSchonheim.Exponents.Alt7

