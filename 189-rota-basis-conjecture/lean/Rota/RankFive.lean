import Rota.EndReduction
import Rota.Ends.Split

/-! Rota's basis conjecture in rank five for arbitrary matroids. -/
namespace Rota

theorem Reduction.end_split : Reduction.EndSplit :=
  Ends.end_split_of_completion Residual.finite_completion

theorem rank_five (α : Type*) : Rota.Square 5 α :=
  Reduction.rank_five_of_end_split Reduction.end_split α

end Rota
