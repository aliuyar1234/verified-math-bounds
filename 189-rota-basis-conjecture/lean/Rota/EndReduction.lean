import Rota.Mix.Complete
import Rota.SparseLift

namespace Rota.Reduction

theorem rank_five_of_end_split (ends : EndSplit) (α : Type*) : Square 5 α :=
  rank_five_of_two_steps Residual.finite_completion ends α

end Rota.Reduction
