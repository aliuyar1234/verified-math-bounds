module

public import HerzogSchonheim.Contact360
import Mathlib.Tactic.NormNum

/-! # The only triples and quadruples needing more than a pairwise estimate -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Piece
open Finset
variable {G : Type*} [Group G] [Fintype G]
    {A B C D : Piece G}

def Shape (a b c : ℕ) : Prop :=
  (a = 12 ∧ b = 8 ∧ (c = 9 ∨ c = 18)) ∨
    (a = 6 ∧ b = 9 ∧ (c = 4 ∨ c = 8 ∨ c = 10))

def Trio (A B C : Piece G) := A.set ∪ B.set ∪ C.set

private theorem three_identity (A B C : Piece G) :
    (Trio A B C).ncard + A.meet B + A.meet C + B.meet C =
      A.size + B.size + C.size + (A.set ∩ B.set ∩ C.set).ncard := by
  have ha := Set.ncard_union_add_ncard_inter A.set B.set
  have hb := Set.ncard_union_add_ncard_inter (A.set ∪ B.set) C.set
  have hc := Set.ncard_union_add_ncard_inter (A.set ∩ C.set) (B.set ∩ C.set)
  rw [← Set.union_inter_distrib_right,show (A.set ∩ C.set) ∩ (B.set ∩ C.set) =
    A.set ∩ B.set ∩ C.set by ext; simp;tauto] at hc
  rw [size_set,size_set] at ha
  rw [size_set] at hb
  unfold Trio meet
  omega

private theorem savings (A B C : Piece G) (hh : Shape A.size B.size C.size) (h : NoHalf G) :
    A.size + B.size + C.size +
      (if A.meet B = A.size.gcd B.size then 0 else if C.size = 18 then 2 else 1) ≤
    (Trio A B C).ncard + A.size.gcd B.size + A.size.gcd C.size := by
  have hid := three_identity A B C
  have hab := A.meet_le B
  have hac := A.meet_le C
  have hbc := B.meet_le C
  have hs : A.meet B < A.size.gcd B.size → 2 * A.meet B ≤ A.size.gcd B.size := meet_gap rfl
  by_cases he : C.size = 18
  · have ha : A.size = 12 := by unfold Shape at hh;omega
    have hb : B.size = 8 := by unfold Shape at hh;omega
    have hu := no_six_meet h ha he
    simp only [ha,hb,he] at hid hab hac hbc hs ⊢
    simp only [show Nat.gcd 12 8 = 4 by decide,show Nat.gcd 12 18 = 6 by decide,show Nat.gcd 8 18 = 2 by decide,ite_true] at hab hac hbc hs ⊢
    split <;> omega
  have hg : B.size.gcd C.size = 1 ∧ 3 ≤ A.size.gcd B.size ∧
      (A.size / A.size.gcd B.size).Coprime (A.size / A.size.gcd C.size) ∧
      0 < A.size.gcd C.size := by
    rcases hh with ⟨ha,hb,hc | hc⟩ | ⟨ha,hb,hc | hc | hc⟩ <;>
      rw [ha,hb,hc] <;> first | decide | contradiction
  have hu : A.meet B = A.size.gcd B.size → A.meet C = A.size.gcd C.size →
      1 ≤ (A.set ∩ B.set ∩ C.set).ncard := by
    intro h1 h2
    exact triple (by omega) (by omega) (by rw [h1,h2];exact hg.2.2.1)
  split_ifs <;> omega

theorem three (A B C : Piece G) (hh : Shape A.size B.size C.size) (h : NoHalf G) :
    A.size + B.size + C.size ≤ (Trio A B C).ncard + A.size.gcd B.size + A.size.gcd C.size :=
  (Nat.le_add_right _ _).trans (savings A B C hh h)

theorem four [IsSimpleGroup G] (hg : Nat.card G = 360) (h : NoHalf G)
    (hh : Shape A.size B.size C.size) (hc : C.size ≠ 10) (hd : D.size = 5 ∨ D.size = 10) :
    A.size + B.size + C.size + D.size ≤ (Trio A B C ∪ D.set).ncard +
      A.size.gcd B.size + A.size.gcd C.size + 2*(D.size / 5) := by
  have hs := savings A B C hh h
  have he := Set.ncard_union_add_ncard_inter (Trio A B C) D.set
  rw [size_set,Set.inter_comm] at he
  have hv : (D.set ∩ Trio A B C).ncard ≤
      (D.set ∩ (A.set ∪ B.set)).ncard + D.meet C := by
    rw [Trio,Set.inter_union_distrib_left]
    exact Set.ncard_union_le _ _
  have hx : (D.set ∩ (A.set ∪ B.set)).ncard ≤ D.meet A + D.meet B := by
    rw [Set.inter_union_distrib_left]
    exact Set.ncard_union_le _ _
  have ha := D.meet_le A
  have hb := D.meet_le B
  have hdc := D.meet_le C
  have hw : D.size.gcd C.size ≤ D.size/5 ∧
      D.size.gcd A.size + D.size.gcd B.size + D.size.gcd C.size ≤
        2*(D.size/5) + (if C.size = 18 then 2 else 1) := by
    rcases hh with ⟨ha,hb,hc'|hc'⟩ | ⟨ha,hb,hc'|hc'|hc'⟩ <;>
      first | contradiction | (rcases hd with hd|hd <;> rw [hd,ha,hb,hc'] <;> decide)
  by_cases hq : A.meet B = A.size.gcd B.size
  · have hu := normal_contact (A := A) (B := B) hg h (by
      rcases hh with ⟨ha,hb,_⟩ | ⟨ha,hb,_⟩
      · exact .inl ⟨ha,hb,by rw [hq,ha,hb];decide⟩
      exact .inr ⟨ha,hb,by rw [hq,ha,hb];decide⟩) hd
    omega
  rw [ite_eq_right hq] at hs
  omega

end HerzogSchonheim.Exponents.Piece
