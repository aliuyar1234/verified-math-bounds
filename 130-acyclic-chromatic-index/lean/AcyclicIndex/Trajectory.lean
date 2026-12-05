import AcyclicIndex.Hexagon
import Mathlib.Algebra.BigOperators.Fin

namespace AcyclicIndex.Tree

private theorem sum_branches {n : Nat} (f : Fin n → ℚ) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]

private theorem sum_flat (xs : List α) (f : α → List ℚ) :
    (xs.flatMap f).sum = (xs.map (fun x => (f x).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem weightedLeaves_mean (t : Tree α) (r : α → ℚ) :
    (t.weightedLeaves.map (fun (_,a,w) => w*r a)).sum = t.mean r := by
  induction t with
  | leaf a => simp [weightedLeaves, mean]
  | draw n child ih =>
    simp only [weightedLeaves, List.map_flatMap, List.map_map, Function.comp_def,
      sum_flat, sum_branches, mean, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    change (((child i).weightedLeaves.map (fun z => z.2.2 / ((n:ℚ)+1) * r z.2.1))).sum = _
    simp_rw [div_mul_eq_mul_div, div_eq_mul_inv]
    rw [List.sum_map_mul_right]
    exact congrArg (· * _) (ih i)

theorem total_weight (t : Tree α) :
    (t.weightedLeaves.map (fun z => z.2.2)).sum = 1 := by
  simpa [mean_const] using weightedLeaves_mean t (fun _ => 1)

end AcyclicIndex.Tree
