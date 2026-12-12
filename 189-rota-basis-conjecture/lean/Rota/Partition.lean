module

public import Rota.Occurrence
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The finite matroid partition principle used for the doubled assignment.
We contract exactly the entries allocated to each slot. On a tight set, diminishing
returns bounds the remaining capacity from below by contraction of the entire set. -/

@[expose] public section
open Finset
namespace Rota

structure RankFn (α : Type*) [DecidableEq α] where
  r : Finset α → ℕ
  bound : ∀ X, r X ≤ X.card
  mono : ∀ {X Y}, X ⊆ Y → r X ≤ r Y
  submod : ∀ X Y, r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y

namespace RankFn
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable (R : RankFn α)

@[simp] theorem empty : R.r ∅ = 0 := Nat.eq_zero_of_le_zero ((card_empty ▸ R.bound ∅))

def contract (A : Finset α) : RankFn α where
  r X := R.r (A ∪ X) - R.r A
  bound X := by
    have := R.submod A X
    have := R.bound X
    omega
  mono := by
    intro X Y h
    exact Nat.sub_le_sub_right (R.mono (union_subset subset_union_left (h.trans subset_union_right))) _
  submod X Y := by
    have h := R.submod (A ∪ X) (A ∪ Y)
    rw [← union_inter_distrib_left, ← union_union_distrib_left] at h
    have h1 := R.mono (subset_union_left (s₁ := A) (s₂ := X ∪ Y))
    have h2 := R.mono (subset_union_left (s₁ := A) (s₂ := X ∩ Y))
    omega

theorem contract_add (A X : Finset α) : (R.contract A).r X + R.r A = R.r (A ∪ X) :=
  Nat.sub_add_cancel (R.mono subset_union_left)

theorem contract_anti {A B : Finset α} (ha : A ⊆ B) (X : Finset α) :
    (R.contract B).r X ≤ (R.contract A).r X := by
  have h := R.submod B (A ∪ X)
  rw [← union_assoc, union_eq_left.mpr ha] at h
  have h' := R.mono (subset_inter ha (subset_union_left (s₁ := A) (s₂ := X)))
  unfold contract; dsimp; omega

def fiber (f : α → ι) (V : Finset α) (j : ι) := V.filter (fun x => f x = j)

variable [Fintype ι] (q : ι → RankFn α)

def Fits (V : Finset α) (f : α → ι) : Prop :=
  ∀ j, (q j).r (fiber f V j) = (fiber f V j).card

def Capacity (V : Finset α) : Prop :=
  ∀ X ⊆ V, X.card ≤ ∑ j, (q j).r X

omit [DecidableEq α] in
theorem sum_fibers (V : Finset α) (f : α → ι) : ∑ j, (fiber f V j).card = V.card := by
  unfold fiber
  rw [sum_card_fiberwise_eq_card_filter]
  simp

omit [Fintype ι] in
theorem combine {V S : Finset α} (h : S ⊆ V) {f g : α → ι} (hf : Fits q S f)
    (hg : Fits (fun j => (q j).contract (fiber f S j)) (V \ S) g) :
    ∃ k, Fits q V k := by
  let k := fun x => if x ∈ S then f x else g x
  refine ⟨k,fun j => ?_⟩
  have he : fiber k V j = fiber f S j ∪ fiber g (V \ S) j := by
    ext x; simp [fiber,k]; grind
  have hd : Disjoint (fiber f S j) (fiber g (V \ S) j) :=
    disjoint_sdiff.mono (filter_subset _ _) (filter_subset _ _)
  rw [he,card_union_of_disjoint hd,← contract_add, hg j, hf j, Nat.add_comm]

/-- Matroid partition for an arbitrary finite family of rank functions. -/
theorem partition [Nonempty ι] (V : Finset α) (cap : Capacity q V) : ∃ f, Fits q V f := by
  classical
  induction V using Finset.strongInductionOn generalizing q with
  | _ V ih =>
    by_cases tight : ∃ S : Finset α, S ⊂ V ∧ S.Nonempty ∧ S.card = ∑ j, (q j).r S
    · obtain ⟨S,hS,hne,he⟩ := tight
      obtain ⟨f,hf⟩ := ih S hS q (fun X h => cap X (h.trans hS.1))
      have c : Capacity (fun j => (q j).contract (fiber f S j)) (V \ S) := by
        intro X hX
        have h := cap (S ∪ X) (union_subset hS.1 (hX.trans sdiff_subset))
        rw [card_union_of_disjoint (disjoint_sdiff.mono_right hX),he,Nat.add_comm] at h
        have h' : X.card ≤ ∑ j, ((q j).contract S).r X := by
          apply Nat.le_of_add_le_add_right (b := ∑ j, (q j).r S)
          rw [← sum_add_distrib]
          simpa only [contract_add] using h
        exact h'.trans (sum_le_sum fun j _ => (q j).contract_anti (filter_subset _ _) X)
      obtain ⟨g,hg⟩ := ih _ (sdiff_ssubset hS.1 hne) _ c
      exact combine q hS.1 hf hg
    by_cases emp : V = ∅
    · subst V
      exact ⟨fun _ => Classical.arbitrary ι, fun j => by simp [fiber]⟩
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr emp
    have sub : ({x} : Finset α) ⊆ V := singleton_subset_iff.mpr hx
    have aux := cap {x} sub
    rw [card_singleton] at aux
    obtain ⟨i,hi⟩ : ∃ j, (q j).r {x} ≠ 0 := by
      by_contra! h
      rw [sum_eq_zero (fun j _ => h j)] at aux
      omega
    let f := fun _ : α => i
    have hf : Fits q {x} f := by
      intro j
      by_cases hj : i = j
      · subst j
        have h := (q i).bound {x}
        rw [card_singleton] at h
        simp [fiber,f]; omega
      simp [fiber,f,hj]
    have c : Capacity (fun j => (q j).contract (fiber f {x} j)) (V \ {x}) := by
      intro X hX
      by_cases em : X = ∅
      · simp [em]
      have hsub : X ⊂ V := Finset.ssubset_iff_subset_ne.mpr
        ⟨hX.trans sdiff_subset, fun e => (mem_sdiff.mp (hX (e.symm ▸ hx))).2 (mem_singleton_self _)⟩
      have strict : X.card < ∑ j, (q j).r X :=
        lt_of_le_of_ne (cap _ hsub.1) (fun e => tight ⟨X,hsub,nonempty_iff_ne_empty.mpr em,e⟩)
      have le : (∑ j, (q j).r X) ≤ ∑ j, (((q j).contract (fiber f {x} j)).r X +
          (fiber f {x} j).card) := by
        apply sum_le_sum
        intro j _
        rw [← hf j, contract_add]
        exact (q j).mono subset_union_right
      rw [sum_add_distrib,sum_fibers,card_singleton] at le
      exact Nat.le_of_lt_succ (strict.trans_le le)
    obtain ⟨g,hg⟩ := ih _ (sdiff_ssubset sub (singleton_nonempty x)) _ c
    exact combine q sub hf hg

end RankFn
end Rota
