import ES7.TerminalModel
import ES7.T24

namespace ES7
theorem terminal_bound {S : Finset Point} (F : Frame S) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) : F.Terminal := by
  apply Frame.terminal_of_exact
  intro K W c x pat
  obtain ⟨D⟩ := to_window gp avoid pat
  obtain ⟨B⟩ := D.board
  exact T24.unsat (T24.meaning B) (T24.satisfies B)

theorem convex_seven_of_75 (S : Finset (ℝ × ℝ)) (size : 75 ≤ S.card)
    (gp : GeneralPosition S) : HasHeptagon S := by
  obtain ⟨F⟩ := makeFrame gp (Finset.card_pos.mp (by omega))
  by_contra no
  have bound := F.avoiding_bound_of_terminal gp no (terminal_bound F gp no)
  omega
end ES7
