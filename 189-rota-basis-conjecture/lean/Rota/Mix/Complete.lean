import Rota.Mix.Residual127
import Rota.Mix.Residual133
import Rota.Mix.Residual134
import Rota.Mix.Residual137
import Rota.Mix.Residual140
import Rota.Mix.Residual164
import Rota.Mix.Residual227
import Rota.Mix.Residual231
import Rota.Mix.Residual261

namespace Rota.Residual
open Mix

/-- Two-row completion on ten labelled occurrences. -/
theorem finite_completion : FiniteCompletion := by
  apply finite_of_exclusion
  intro w hw
  simp only [representatives,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Residual127.impossible
  · exact Residual133.impossible
  · exact Residual134.impossible
  · exact Residual137.impossible
  · exact Residual140.impossible
  · exact Residual164.impossible
  · exact Residual227.impossible
  · exact Residual231.impossible
  exact Residual261.impossible

end Rota.Residual

namespace Rota
open Set Matroid

/-- Three designated rows span a common set of rank two or three. -/
theorem rank_five_common_three {α : Type*} {M : Matroid α} {H : Set α} (hr : M.eRank = 5)
    (A : Fin 5 → Set α) (ha : ∀ i, M.IsBase (A i))
    (hH : M.eRk H = 2 ∨ M.eRk H = 3)
    (sat : ∀ i, i < 3 → M.IsBasis (A i ∩ H) H) :
    ∃ b : Fin 5 → Fin 5 → α, (∀ i, BijOn (b i) univ (A i)) ∧
      ∀ j, M.IsBase (range fun i => b i j) :=
  common_three_of_completion Residual.finite_completion hr A ha hH sat

end Rota
