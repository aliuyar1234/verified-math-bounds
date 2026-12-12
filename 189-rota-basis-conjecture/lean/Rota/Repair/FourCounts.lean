import Rota.Repair.FourGates
import Rota.Repair.FiveSpecial

namespace Rota.Fifteen.Repair
open Initial Four
open Two (tally ob oz tally_eq swapTotal countB th4891 th4899 th4905 th4907)

structure FourSelected (I : Test) : Prop where
  low : 2 ≤ tally (ob I 30)
  high : tally (oz I 30) ≤ tally (ob I 30)
  away : 3 ≤ tally (ob I 14)
  clear : ∀ i j : Color, i ≠ j → ((i.val < 4 ∧ j.val < 4) ∨ 3 ≤ tally (ob I 30)) →
    clearLine I i j

theorem four_special {I : Test} (f : Frame 4 I) (h : FourSelected I) : Four.Special I := by
  have ob2 : g4843 I ↔ 2 ≤ tally (ob I 30) := by
    rw [tally_eq,swapTotal]; exact th4891 (I 94) (I 62) (I 158) (I 286) (I 542)
  have ob3 : g4849 I ↔ 3 ≤ tally (ob I 30) := by
    rw [tally_eq,swapTotal]; exact th4899 (I 94) (I 62) (I 158) (I 286) (I 542)
  have ob4 : g4868 I ↔ 4 ≤ tally (ob I 30) := by
    rw [tally_eq,swapTotal]; exact th4905 (I 94) (I 62) (I 158) (I 286) (I 542)
  have ob5 : ¬ g4872 I ↔ 5 ≤ tally (ob I 30) := by
    rw [tally_eq,swapTotal]; exact th4907 (I 94) (I 62) (I 158) (I 286) (I 542)
  have oz2 : g4864 I ↔ 2 ≤ tally (oz I 30) := by
    rw [tally_eq,swapTotal]; exact th4891 (I 2078) (I 1054) (I 4126) (I 8222) (I 16414)
  have oz3 : g4862 I ↔ 3 ≤ tally (oz I 30) := by
    rw [tally_eq,swapTotal]; exact th4899 (I 2078) (I 1054) (I 4126) (I 8222) (I 16414)
  have oz4 : g4871 I ↔ 4 ≤ tally (oz I 30) := by
    rw [tally_eq,swapTotal]; exact th4905 (I 2078) (I 1054) (I 4126) (I 8222) (I 16414)
  have oz5 : ¬ g4873 I ↔ 5 ≤ tally (oz I 30) := by
    rw [tally_eq,swapTotal]; exact th4907 (I 2078) (I 1054) (I 4126) (I 8222) (I 16414)
  have le := h.high
  refine ⟨Or.inl f.circuit,Or.inl f.bad,Or.inl (ob2.mpr h.low),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold e3; rw [ob3,oz3]; omega
  · unfold e4; rw [ob4,oz4]; omega
  · unfold e5; rw [ob5]
    by_cases hz : g4873 I
    · exact .inr (.inl hz)
    exact .inl ((oz5.mp hz).trans le)
  · exact .inl (countB h.away)
  · rcases h.clear 0 1 (by decide) (.inl (by decide)) with a|b
    · exact .inl a
    exact .inr (.inl b)
  · rcases h.clear 0 2 (by decide) (.inl (by decide)) with a|b
    · exact .inl a
    exact .inr (.inl b)
  · rcases h.clear 0 3 (by decide) (.inl (by decide)) with a|b
    · exact .inl a
    exact .inr (.inl b)
  · by_cases g : g4849 I
    · rcases h.clear 0 4 (by decide) (.inr (ob3.mp g)) with a|b
      · exact .inr (.inl a)
      exact .inr (.inr (.inl b))
    exact .inl g
  · rcases h.clear 1 0 (by decide) (.inl (by decide)) with a|b
    · exact .inl a
    exact .inr (.inl b)
  · rcases h.clear 1 2 (by decide) (.inl (by decide)) with a|b
    · exact .inl a
    exact .inr (.inl b)
  · rcases h.clear 1 3 (by decide) (.inl (by decide)) with a|b
    · exact .inl a
    exact .inr (.inl b)
  · by_cases g : g4849 I
    · rcases h.clear 1 4 (by decide) (.inr (ob3.mp g)) with a|b
      · exact .inr (.inl a)
      exact .inr (.inr (.inl b))
    exact .inl g
  · rcases h.clear 2 0 (by decide) (.inl (by decide)) with a|b
    · exact .inl a
    exact .inr (.inl b)
  · rcases h.clear 2 1 (by decide) (.inl (by decide)) with a|b
    · exact .inl a
    exact .inr (.inl b)
  · rcases h.clear 2 3 (by decide) (.inl (by decide)) with a|b
    · exact .inl a
    exact .inr (.inl b)
  · by_cases g : g4849 I
    · rcases h.clear 2 4 (by decide) (.inr (ob3.mp g)) with a|b
      · exact .inr (.inl a)
      exact .inr (.inr (.inl b))
    exact .inl g
  · rcases h.clear 3 0 (by decide) (.inl (by decide)) with a|b
    · exact .inl a
    exact .inr (.inl b)
  · rcases h.clear 3 1 (by decide) (.inl (by decide)) with a|b
    · exact .inl a
    exact .inr (.inl b)
  · rcases h.clear 3 2 (by decide) (.inl (by decide)) with a|b
    · exact .inl a
    exact .inr (.inl b)
  · by_cases g : g4849 I
    · rcases h.clear 3 4 (by decide) (.inr (ob3.mp g)) with a|b
      · exact .inr (.inl a)
      exact .inr (.inr (.inl b))
    exact .inl g
  · by_cases g : g4849 I
    · rcases h.clear 4 0 (by decide) (.inr (ob3.mp g)) with a|b
      · exact .inr (.inl a)
      exact .inr (.inr (.inl b))
    exact .inl g
  · by_cases g : g4849 I
    · rcases h.clear 4 1 (by decide) (.inr (ob3.mp g)) with a|b
      · exact .inr (.inl a)
      exact .inr (.inr (.inl b))
    exact .inl g
  · by_cases g : g4849 I
    · rcases h.clear 4 2 (by decide) (.inr (ob3.mp g)) with a|b
      · exact .inr (.inl a)
      exact .inr (.inr (.inl b))
    exact .inl g
  · by_cases g : g4849 I
    · rcases h.clear 4 3 (by decide) (.inr (ob3.mp g)) with a|b
      · exact .inr (.inl a)
      exact .inr (.inr (.inl b))
    exact .inl g

end Rota.Fifteen.Repair
