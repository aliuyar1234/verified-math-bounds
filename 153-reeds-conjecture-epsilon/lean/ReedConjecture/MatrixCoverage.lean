import ReedConjecture.Matrix
namespace Reed.Bitmap
open Flags
def flagPairs (t : Nat) := (flagAlphabet t).flatMap (fun x => (flagAlphabet t).map (x,·))
def squareTypes : List (Nat × Nat) := [(0,0),(2,0),(2,1),(4,1),(4,3),(4,7),(4,12),(4,13),(4,15),(4,30),(4,31),(4,63)]

theorem flagMatrixShape : squareTypes.all (fun (t,rt) =>
    (gramTable t rt).map (fun q => (q.1,q.2.1)) == flagPairs t) = true := by
  set_option maxRecDepth 8192 in decide +kernel

private theorem reconstruct (xs : List (Nat × Nat × Nat)) (f : Nat → Nat → Nat)
    (h : ∀ q ∈ xs, q.2.2 = f q.1 q.2.1) :
    xs = (xs.map (fun q => (q.1,q.2.1))).map (fun (x,y) => (x,y,f x y)) := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    obtain ⟨x,y,v⟩ := q
    simp only [List.map_cons]
    congr 1
    · exact congrArg (fun z => (x,y,z)) (h _ (.head _))
    · exact ih (fun q hq => h q (.tail _ hq))

theorem completeGram (t rt : Nat) (used : (t,rt) ∈ squareTypes) :
    gramTable t rt = (flagPairs t).map (fun (x,y) => (x,y,gram t rt x y)) := by
  have shape := List.all_eq_true.mp flagMatrixShape (t,rt) used
  change ((gramTable t rt).map (fun q => (q.1,q.2.1)) == flagPairs t) = true at shape
  have H := reconstruct (gramTable t rt) (gram t rt) (fun q hq =>
    beq_iff_eq.mp (List.all_eq_true.mp (gramTable_valid t rt) q hq))
  rw [beq_iff_eq.mp shape] at H
  exact H
end Reed.Bitmap
