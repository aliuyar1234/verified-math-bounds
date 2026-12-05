import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Union

namespace AcyclicIndex.Codegree
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def common (x y : V) := G.neighborFinset x ∩ G.neighborFinset y
def maxCommon := (univ : Finset V).sup fun x =>
  (univ.erase x).sup fun y => (common G x y).card
def capped := min (G.maxDegree-1) (maxCommon G)

theorem common_le {x y : V} (hne : x ≠ y) : (common G x y).card ≤ maxCommon G := by
  apply le_trans (Finset.le_sup (f := fun y => (common G x y).card) (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩))
  exact Finset.le_sup (f := fun x => (univ.erase x).sup fun y => (common G x y).card) (mem_univ x)

def forward (prev here : V) := (G.neighborFinset here).erase prev

theorem forward_bound {prev here : V} (adj : G.Adj prev here) :
    (forward G prev here).card ≤ G.maxDegree-1 := by
  rw [forward, card_erase_of_mem (by simpa using adj.symm), G.card_neighborFinset_eq_degree]
  exact Nat.sub_le_sub_right (G.degree_le_maxDegree _) _

/-- All candidate internal-vertex lists from here to goal. The final two
edges are chosen together. Earlier steps exclude the immediate predecessor.
This superset of simple paths allows other repetitions. -/
def completions (prev here goal : V) : Nat → Finset (List V)
  | 0 =>
    if here = goal then ∅ else
      ((forward G prev here ∩ G.neighborFinset goal).image (fun x => [x]))
  | n+1 =>
    (forward G prev here).biUnion fun x =>
      (completions here x goal n).image (x :: ·)

theorem completion_bound {prev here : V} (goal : V) (adj : G.Adj prev here) (n : Nat) :
    (completions G prev here goal n).card ≤ (G.maxDegree-1)^n * capped G := by
  induction n generalizing prev here with
  | zero =>
    simp only [completions, pow_zero, one_mul]
    split_ifs with h
    · simp
    · apply Finset.card_image_le.trans
      apply le_min
      · exact (card_le_card inter_subset_left).trans (forward_bound G adj)
      · apply le_trans _ (common_le G h)
        apply card_le_card
        intro x hx
        exact mem_inter.mpr ⟨(mem_erase.mp (mem_inter.mp hx).1).2,(mem_inter.mp hx).2⟩
  | succ n ih =>
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _x ∈ forward G prev here, (G.maxDegree-1)^n * capped G := by
        apply sum_le_sum
        intro x hx
        exact card_image_le.trans (ih ((G.mem_neighborFinset _ _).mp (mem_erase.mp hx).2))
      _ = (forward G prev here).card * ((G.maxDegree-1)^n * capped G) := by simp
      _ ≤ (G.maxDegree-1) * ((G.maxDegree-1)^n * capped G) :=
        Nat.mul_le_mul_right _ (forward_bound G adj)
      _ = _ := by rw [pow_succ]; ac_rfl

theorem completion_length {prev here goal : V} {xs : List V} (n : Nat)
    (h : xs ∈ completions G prev here goal n) : xs.length = n+1 := by
  induction n generalizing prev here xs with
  | zero =>
    simp only [completions] at h
    split_ifs at h
    · simp at h
    · obtain ⟨x,_,rfl⟩ := mem_image.mp h
      rfl
  | succ n ih =>
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp h
    obtain ⟨ys,hy,rfl⟩ := mem_image.mp hx
    simp [ih hy]

end AcyclicIndex.Codegree
