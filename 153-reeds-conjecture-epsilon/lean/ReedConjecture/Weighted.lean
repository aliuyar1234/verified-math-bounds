import ReedConjecture.Prefix
namespace Reed.Pairing
open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
variable {V K : Type} [DecidableEq V] [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K]

def maximum (a : V → K) : List V → K
  | [] => 0
  | v::xs => if a v ≤ maximum a xs then maximum a xs else a v

omit [DecidableEq V] in
private theorem maxBounds (a : V → K) (xs : List V) :
    0 ≤ maximum a xs ∧ ∀ v ∈ xs, a v ≤ maximum a xs := by
  induction xs with
  | nil => simp only [maximum,List.not_mem_nil,false_implies,implies_true,and_true]; grind
  | cons v xs ih =>
    simp only [maximum,List.mem_cons]
    split <;> grind

def history (a : V → K) (vs : List V) := vs.mergeSort (fun v w => decide (a v ≤ a w))
def weightedGreedy (adj : V → V → Bool) (a : V → K) (vs : List V) := greedy adj (history a vs)

omit [DecidableEq V] [DecidableLE K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem permMass (a : V → K) {xs ys : List V} (h : xs.Perm ys) : mass a xs = mass a ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [mass,ih]
  | swap x y xs => simp only [mass]; grind
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- H1 on the actual greedy output for an arbitrary finite enumeration. The caller
supplies only distinct vertices, nonnegative weights, and the independence bound. -/
theorem H1 (adj : V → V → Bool) (a : V → K) (vs : List V) {W : Nat}
    (alpha : IndependenceBound adj W) (distinct : vs.Nodup) (pos : ∀ v ∈ vs, 0 ≤ a v) :
    let p := weightedGreedy adj a vs
    2*(mass a p.singles+mass (fun q : V × V => if a q.2 ≤ a q.1 then a q.1 else a q.2) p.pairs)
      ≤ mass a vs + (W:K)*maximum a vs := by
  let le := fun v w => decide (a v ≤ a w)
  have trans : ∀ x y z, le x y → le y z → le x z := by dsimp [le]; intro x y z; simp; grind
  have total : ∀ x y, le x y || le y x := by dsimp [le]; intro x y; simp; grind
  have sorted : (history a vs).Pairwise (fun v w => a v ≤ a w) := by
    simpa [history,le] using List.pairwise_mergeSort trans total vs
  have perm : (history a vs).Perm vs := List.mergeSort_perm .. 
  have ⟨min,max⟩ := maxBounds a vs
  have h := weightedPairing a alpha (greedy_trace adj (history a vs))
    (perm.nodup_iff.mpr distinct) sorted _ min (fun v hv => ⟨pos v (perm.mem_iff.mp hv),max v (perm.mem_iff.mp hv)⟩)
  rw [permMass a perm] at h
  exact h
end Reed.Pairing
