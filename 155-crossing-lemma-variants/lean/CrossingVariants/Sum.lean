import CrossingVariants.RatTools
namespace CrossingVariants

theorem total_swap (xs : List α) (ys : List β) (f : α → β → Q) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs fun x => f x y) := by
  induction xs with
  | nil => simp [total_const]
  | cons x xs ih =>
    simp only [total_cons]; rw [ih]
    have := total_linear ys 1 1 (f x) (fun y => total xs fun z => f z y)
    simpa [Rat.one_mul] using this.symm

end CrossingVariants
