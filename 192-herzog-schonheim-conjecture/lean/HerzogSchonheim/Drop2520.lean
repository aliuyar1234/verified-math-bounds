module

public import HerzogSchonheim.Steps2520
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # On each encoded antichain it suffices to cover the rounded price -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7
open Finset
open scoped Classical Pointwise
universe v

noncomputable def fee (A : Subgroup Alt7) : ℚ := if Nat.card A = 5 then 2/3 else 1

theorem fee_index (A : Subgroup Alt7) : fee A = if A.index = 504 then 2/3 else 1 := by
  have he := A.index_mul_card.trans seven_card
  have h : Nat.card A = 5 ↔ A.index = 504 := by
    constructor <;> intro hh <;> rw [hh] at he <;> omega
  simp only [fee,h]

def pile (F : ℕ → Piece Alt7) (l : List ℕ) := {x : Alt7 | ∃ a ∈ l, x ∈ (F a).set}
def Bound (l : List ℕ) := ∀ F : ℕ → Piece Alt7, (∀ a ∈ l, (F a).size = a) →
  target l ≤ ((pile F l).ncard:ℚ)

theorem chain_sub {l : List ℕ} {S : Finset ℕ}
    (hs : ∀ i ∈ S, i ∈ l) (ha : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → apart7 i j) :
    ∃ t ∈ chains l, t.toFinset = S := by
  induction l generalizing S with
  | nil =>
    have he : S = ∅ := eq_empty_iff_forall_notMem.mpr (by simpa using hs)
    exact ⟨[],by simp [chains],by simp [he]⟩
  | cons i l ih =>
    rw [chains]
    by_cases h : i ∈ S
    · obtain ⟨t,ht,he⟩ := ih (S := S.erase i) (fun j hj =>
        (List.mem_cons.mp (hs j (mem_of_mem_erase hj))).resolve_left (mem_erase.mp hj).1)
        (fun a ha' b hb => ha _ (mem_of_mem_erase ha') _ (mem_of_mem_erase hb))
      refine ⟨i::t,List.mem_append_right _ (List.mem_map.mpr
        ⟨t,List.mem_filter.mpr ⟨ht,decide_eq_true ?_⟩,rfl⟩),by simp [he,h]⟩
      intro a h'
      have hu : a ∈ S.erase i := by rw [← he];exact List.mem_toFinset.mpr h'
      exact ha i h _ (mem_of_mem_erase hu) (Ne.symm (mem_erase.mp hu).1)
    obtain ⟨t,ht,he⟩ := ih (S := S) (fun j hj =>
      (List.mem_cons.mp (hs j hj)).resolve_left fun e => h (e ▸ hj)) ha
    exact ⟨t,List.mem_append_left _ ht,he⟩

private theorem pile_contacts (F : ℕ → Piece Alt7) (l : List ℕ) (a : ℕ)
    (hl : ∀ b ∈ l, (F b).size = b) (ha : (F a).size = a) :
    ((F a).set ∩ pile F l).ncard ≤ (l.map (Nat.gcd a)).sum := by
  induction l with
  | nil => simp [pile]
  | cons b l ih =>
    have he : pile F (b::l) = (F b).set ∪ pile F l := by
      ext x
      simp [pile]
    rw [he,Set.inter_union_distrib_left,List.map_cons,List.sum_cons]
    refine (Set.ncard_union_le _ _).trans (Nat.add_le_add ?_
      (ih (List.forall_mem_cons.mp hl).2))
    simpa only [Piece.meet,ha,(List.forall_mem_cons.mp hl).1] using (F a).meet_le (F b)

theorem CanDrop.bound {l : List ℕ} {a z : ℕ} (h : CanDrop l a z)
    (ih : Bound (l.erase a)) : Bound l := by
  intro F hf
  have hl : ∀ b ∈ l.erase a, (F b).size = b := fun b hb => hf b (List.mem_of_mem_erase hb)
  have hc := ih F hl
  have hz : z ≤ (pile F (l.erase a)).ncard := by
    have hu : (z:ℚ) < ((pile F (l.erase a)).ncard:ℚ)+1 := h.2.1.trans_le (by linarith)
    exact Nat.le_of_lt_succ (by exact_mod_cast hu)
  have he : (F a).set ∪ pile F (l.erase a) = pile F l := by
    ext x
    constructor
    · rintro (ha | ⟨b,hb,hx⟩)
      · exact ⟨a,h.1,ha⟩
      exact ⟨b,List.mem_of_mem_erase hb,hx⟩
    rintro ⟨b,hb,hx⟩
    by_cases e : b = a
    · exact .inl (e ▸ hx)
    exact .inr ⟨b,(List.mem_erase_of_ne e).mpr hb,hx⟩
  rcases h.2.2 with h' | h'
  · refine h'.trans (Nat.cast_le.mpr (hz.trans (Set.ncard_le_ncard ?_)))
    rw [← he]
    exact Set.subset_union_right
  have hu := Set.ncard_union_add_ncard_inter (F a).set (pile F (l.erase a))
  rw [he,Piece.size_set,hf a h.1] at hu
  have hh := pile_contacts F (l.erase a) a hl (hf a h.1)
  have hl' : (z:ℚ) + a ≤ (pile F l).ncard + (((l.erase a).map (Nat.gcd a)).sum : ℚ) := by
    exact_mod_cast (show z+a ≤ (pile F l).ncard + ((l.erase a).map (Nat.gcd a)).sum by omega)
  linarith only [h',hl']

end HerzogSchonheim.Exponents.Alt7