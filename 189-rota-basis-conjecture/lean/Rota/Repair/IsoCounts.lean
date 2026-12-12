import Rota.Repair.IsolatedThreeGates
import Rota.Repair.IsolatedFourGates
import Rota.TwoSpecial

namespace Rota.Fifteen.Repair
open Initial Two

structure IsoSelected (d : Nat) (I : Test) : Prop where
  avoid : ∀ i, ob I (bit d - 2) i
  lonely : ∀ i, ob I 30 i ↔ i.val = d
  many : 3 ≤ tally (oz I 30)
  sorted : ∀ i j : Color, i ≤ j → j.val < d → oz I 30 j → oz I 30 i

theorem iso_three {I : Test} (f : Frame 3 I) (s : IsoSelected 3 I) : IsolatedThree.Special I := by
  have c := s.many
  rw [tally_eq,swapTotal] at c
  have big : IsolatedThree.g5062 I := (th4899 _ _ _ _ _).mpr c
  refine ⟨.inl f.circuit,.inl f.bad,.inl (s.avoid 0),.inl ?_,.inl (s.avoid 1),.inl ?_,
    .inl (s.avoid 2),.inl ?_,.inl (s.avoid 3),.inl ((s.lonely 3).mpr rfl),.inl (s.avoid 4),
    .inl ?_,.inl big,?_,?_⟩
  · exact mt (s.lonely 0).mp (by decide)
  · exact mt (s.lonely 1).mp (by decide)
  · exact mt (s.lonely 2).mp (by decide)
  · exact mt (s.lonely 4).mp (by decide)
  · by_cases a : oz I 30 1
    · exact .inr (.inl (s.sorted 0 1 (by decide) (by decide) a))
    exact .inl a
  by_cases a : oz I 30 2
  · exact .inr (.inl (s.sorted 1 2 (by decide) (by decide) a))
  exact .inl a

theorem iso_four {I : Test} (f : Frame 4 I) (s : IsoSelected 4 I) : IsolatedFour.Special I := by
  have c := s.many
  rw [tally_eq,swapTotal] at c
  have big : IsolatedFour.g4846 I := (th4899 _ _ _ _ _).mpr c
  refine ⟨.inl f.circuit,.inl f.bad,.inl (s.avoid 0),.inl ?_,.inl (s.avoid 1),.inl ?_,
    .inl (s.avoid 2),.inl ?_,.inl (s.avoid 3),.inl ?_,.inl (s.avoid 4),.inl ((s.lonely 4).mpr rfl),
    .inl big,?_,?_,?_⟩
  · exact mt (s.lonely 0).mp (by decide)
  · exact mt (s.lonely 1).mp (by decide)
  · exact mt (s.lonely 2).mp (by decide)
  · exact mt (s.lonely 3).mp (by decide)
  · by_cases a : oz I 30 1
    · exact .inr (.inl (s.sorted 0 1 (by decide) (by decide) a))
    exact .inl a
  · by_cases a : oz I 30 2
    · exact .inr (.inl (s.sorted 1 2 (by decide) (by decide) a))
    exact .inl a
  by_cases a : oz I 30 3
  · exact .inr (.inl (s.sorted 2 3 (by decide) (by decide) a))
  exact .inl a

end Rota.Fifteen.Repair
