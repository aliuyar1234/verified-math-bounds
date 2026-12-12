import Rota.Initialize
import Rota.TwoDefects
import Rota.Repair.ThreeChoice

/-! Composition of the verified steps on the sparse branch. -/
namespace Rota.Reduction
open Initial

theorem sparse_near {M : Board} (h : Input M) (hs : Sparse M) :
    ∃ p, Stage M p 4 ∧ Quality M p 3 := by
  obtain ⟨T,ht,rt⟩ := first h.1 h.2
  obtain ⟨U,hu,ru,dis⟩ := second h.1 h.2 (no_full_hyperplane h hs) ht rt
  obtain ⟨a,ha⟩ := initialization M h hs T U ht rt hu ru dis
  obtain ⟨b,hb⟩ := two_defects M h hs 2 (by decide) (by decide) a ha
  obtain ⟨c,hc⟩ := two_defects M h hs 3 (by decide) (by decide) b hb
  exact parallel_pair h hs hc

def MiddleRepair := ∀ M : Board, Input M → Sparse M →
  ∀ d, 3 ≤ d → d ≤ 4 → ∀ p, Stage M p 4 → Quality M p d →
    ∃ p', Stage M p' 4 ∧ Quality M p' (d+1)

theorem last_of_repair (repair : MiddleRepair) : LastColumn := by
  intro M h hs d lo hi p st q
  rcases lo.eq_or_lt with e|lt
  · subst d; exact parallel_pair h hs st
  by_cases many : d = 5
  · subst d; exact repair_five h hs st q
  exact repair M h hs d lt (by omega) p st q

theorem rank_five_of_three_steps (mix : Residual.FiniteCompletion) (ends : EndSplit)
    (repair : MiddleRepair) (α : Type*) : Square 5 α :=
  rank_five_of_steps mix ends initialization two_defects (last_of_repair repair) α

theorem middle_repair : MiddleRepair := by
  intro M h hs d lo hi p st q
  rcases (show d = 3 ∨ d = 4 by omega) with rfl|rfl
  · exact Fifteen.Repair.repair_three h hs st q
  exact Fifteen.Repair.repair_four h hs st q

theorem last_column : LastColumn := last_of_repair middle_repair

theorem sparse_square {M : Board} (h : Input M) (hs : Sparse M) : ∃ p, Solves M p :=
  improve initialization two_defects last_column h hs

theorem rank_five_of_two_steps (mix : Residual.FiniteCompletion) (ends : EndSplit)
    (α : Type*) : Square 5 α :=
  rank_five_of_steps mix ends initialization two_defects last_column α

end Rota.Reduction
