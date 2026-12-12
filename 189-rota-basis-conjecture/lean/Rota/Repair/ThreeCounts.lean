import Rota.Repair.ThreeGates
import Rota.Repair.TenCounts

namespace Rota.Fifteen.Repair
open Initial Three
open Two (tally ob oz tally_eq swapTotal th4891 th4899 th4905 th4907)

structure ThreeSelected (I : Test) : Prop where
  low : 2 ≤ tally (ob I 30)
  high : tally (oz I 30) ≤ tally (ob I 30)
  away : 8 ≤ tally (ob I 6) + tally (oz I 6)
  plane : 5 ≤ tally (ob I 14) + tally (oz I 14)
  plane' : 5 ≤ tally (ob I 22) + tally (oz I 22)
  outside : 4 ≤ tally (ob I 30) + tally (oz I 30)

theorem three_special {I : Test} (f : Frame 3 I) (h : ThreeSelected I) : Three.Special I := by
  have ob2 : g5059 I ↔ 2 ≤ tally (ob I 30) := by
    rw [tally_eq,swapTotal]; exact th4891 (I 94) (I 62) (I 158) (I 286) (I 542)
  have ob3 : g5065 I ↔ 3 ≤ tally (ob I 30) := by
    rw [tally_eq,swapTotal]; exact th4899 (I 94) (I 62) (I 158) (I 286) (I 542)
  have ob4 : g5084 I ↔ 4 ≤ tally (ob I 30) := by
    rw [tally_eq,swapTotal]; exact th4905 (I 94) (I 62) (I 158) (I 286) (I 542)
  have ob5 : ¬ g5088 I ↔ 5 ≤ tally (ob I 30) := by
    rw [tally_eq,swapTotal]; exact th4907 (I 94) (I 62) (I 158) (I 286) (I 542)
  have oz2 : g5080 I ↔ 2 ≤ tally (oz I 30) := by
    rw [tally_eq,swapTotal]; exact th4891 (I 2078) (I 1054) (I 4126) (I 8222) (I 16414)
  have oz3 : g5078 I ↔ 3 ≤ tally (oz I 30) := by
    rw [tally_eq,swapTotal]; exact th4899 (I 2078) (I 1054) (I 4126) (I 8222) (I 16414)
  have oz4 : g5087 I ↔ 4 ≤ tally (oz I 30) := by
    rw [tally_eq,swapTotal]; exact th4905 (I 2078) (I 1054) (I 4126) (I 8222) (I 16414)
  have oz5 : ¬ g5089 I ↔ 5 ≤ tally (oz I 30) := by
    rw [tally_eq,swapTotal]; exact th4907 (I 2078) (I 1054) (I 4126) (I 8222) (I 16414)
  have le := h.high
  refine ⟨Or.inl f.circuit,Or.inl f.bad,Or.inl (ob2.mpr h.low),?_,?_,?_,?_,?_,?_,?_⟩
  · unfold e3; rw [ob3,oz3]; omega
  · unfold e4; rw [ob4,oz4]; omega
  · unfold e5; rw [ob5]
    by_cases hz : g5089 I
    · exact .inr (.inl hz)
    exact .inl ((oz5.mp hz).trans le)
  · exact .inl (check6 I h.away)
  · exact .inl (check14 I h.plane)
  · exact .inl (check22 I h.plane')
  exact .inl (check30 I h.outside)

end Rota.Fifteen.Repair
