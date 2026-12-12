import Rota.Repair.FiveGates
import Rota.TwoSpecial

namespace Rota.Fifteen.Repair
open Initial Two

def clearLine (I : Test) (i j : Color) :=
  I (bit i.val ||| bit j.val ||| bit (5+j.val)) ∨
  I (bit i.val ||| bit j.val ||| bit (10+i.val))

structure FiveSelected (I : Test) : Prop where
  low : 2 ≤ tally (ob I 30)
  high : tally (oz I 30) ≤ tally (ob I 30)
  few : tally (ob I 30) < 3 → 2 ≤ tally (oz I 30) ∧ ∀ i, ¬ (ob I 30 i ∧ oz I 30 i)
  many : 3 ≤ tally (ob I 30) → ∀ i j, i ≠ j → clearLine I i j

namespace Five
theorem special {I : Test} (f : Frame 5 I) (h : FiveSelected I) : Special I := by
  have ob2 : g4842 I ↔ 2 ≤ tally (ob I 30) := by
    rw [tally_eq,swapTotal]; exact th4891 (I 94) (I 62) (I 158) (I 286) (I 542)
  have ob3 : g4848 I ↔ 3 ≤ tally (ob I 30) := by
    rw [tally_eq,swapTotal]; exact th4899 (I 94) (I 62) (I 158) (I 286) (I 542)
  have ob4 : g4867 I ↔ 4 ≤ tally (ob I 30) := by
    rw [tally_eq,swapTotal]; exact th4905 (I 94) (I 62) (I 158) (I 286) (I 542)
  have ob5 : ¬ g4871 I ↔ 5 ≤ tally (ob I 30) := by
    rw [tally_eq,swapTotal]; exact th4907 (I 94) (I 62) (I 158) (I 286) (I 542)
  have oz2 : g4863 I ↔ 2 ≤ tally (oz I 30) := by
    rw [tally_eq,swapTotal]; exact th4891 (I 2078) (I 1054) (I 4126) (I 8222) (I 16414)
  have oz3 : g4861 I ↔ 3 ≤ tally (oz I 30) := by
    rw [tally_eq,swapTotal]; exact th4899 (I 2078) (I 1054) (I 4126) (I 8222) (I 16414)
  have oz4 : g4870 I ↔ 4 ≤ tally (oz I 30) := by
    rw [tally_eq,swapTotal]; exact th4905 (I 2078) (I 1054) (I 4126) (I 8222) (I 16414)
  have oz5 : ¬ g4872 I ↔ 5 ≤ tally (oz I 30) := by
    rw [tally_eq,swapTotal]; exact th4907 (I 2078) (I 1054) (I 4126) (I 8222) (I 16414)
  have le := h.high
  refine ⟨Or.inl f.bad,Or.inl (ob2.mpr h.low),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold e2; rw [ob3,oz3]; omega
  · unfold e3; rw [ob4,oz4]; omega
  · unfold e4; rw [ob5]
    by_cases hz : g4872 I
    · exact .inr (.inl hz)
    exact .inl ((oz5.mp hz).trans le)
  · rcases lt_or_ge (tally (ob I 30)) 3 with lt|ge
    · exact .inr (.inl (oz2.mpr (h.few lt).1))
    exact .inl (ob3.mpr ge)
  · by_cases g : g4848 I
    · exact .inl g
    have ne := (h.few (lt_of_not_ge (mt ob3.mpr g))).2 0
    by_cases b : ob I 30 0
    · exact .inr (.inr (.inl (fun c => ne ⟨b,c⟩)))
    exact .inr (.inl b)
  · by_cases g : g4848 I
    · exact .inl g
    have ne := (h.few (lt_of_not_ge (mt ob3.mpr g))).2 1
    by_cases b : ob I 30 1
    · exact .inr (.inr (.inl (fun c => ne ⟨b,c⟩)))
    exact .inr (.inl b)
  · by_cases g : g4848 I
    · exact .inl g
    have ne := (h.few (lt_of_not_ge (mt ob3.mpr g))).2 2
    by_cases b : ob I 30 2
    · exact .inr (.inr (.inl (fun c => ne ⟨b,c⟩)))
    exact .inr (.inl b)
  · by_cases g : g4848 I
    · exact .inl g
    have ne := (h.few (lt_of_not_ge (mt ob3.mpr g))).2 3
    by_cases b : ob I 30 3
    · exact .inr (.inr (.inl (fun c => ne ⟨b,c⟩)))
    exact .inr (.inl b)
  · by_cases g : g4848 I
    · exact .inl g
    have ne := (h.few (lt_of_not_ge (mt ob3.mpr g))).2 4
    by_cases b : ob I 30 4
    · exact .inr (.inr (.inl (fun c => ne ⟨b,c⟩)))
    exact .inr (.inl b)
  · by_cases g : g4848 I
    · rcases h.many (ob3.mp g) 0 1 (by decide) with a|b
      · exact .inr (.inl a)
      exact .inr (.inr (.inl b))
    exact .inl g
  · by_cases g : g4848 I
    · rcases h.many (ob3.mp g) 0 2 (by decide) with a|b
      · exact .inr (.inl a)
      exact .inr (.inr (.inl b))
    exact .inl g
  · by_cases g : g4848 I
    · rcases h.many (ob3.mp g) 0 3 (by decide) with a|b
      · exact .inr (.inl a)
      exact .inr (.inr (.inl b))
    exact .inl g
  · by_cases g : g4848 I
    · rcases h.many (ob3.mp g) 0 4 (by decide) with a|b
      · exact .inr (.inl a)
      exact .inr (.inr (.inl b))
    exact .inl g
  · by_cases g : g4848 I
    · rcases h.many (ob3.mp g) 1 0 (by decide) with a|b
      · exact .inr (.inl a)
      exact .inr (.inr (.inl b))
    exact .inl g
  · by_cases g : g4848 I
    · rcases h.many (ob3.mp g) 1 2 (by decide) with a|b
      · exact .inr (.inl a)
      exact .inr (.inr (.inl b))
    exact .inl g
  · by_cases g : g4848 I
    · rcases h.many (ob3.mp g) 1 3 (by decide) with a|b
      · exact .inr (.inl a)
      exact .inr (.inr (.inl b))
    exact .inl g
  · by_cases g : g4848 I
    · rcases h.many (ob3.mp g) 1 4 (by decide) with a|b
      · exact .inr (.inl a)
      exact .inr (.inr (.inl b))
    exact .inl g
  · by_cases g : g4848 I
    · rcases h.many (ob3.mp g) 2 0 (by decide) with a|b
      · exact .inr (.inl a)
      exact .inr (.inr (.inl b))
    exact .inl g
  · by_cases g : g4848 I
    · rcases h.many (ob3.mp g) 2 1 (by decide) with a|b
      · exact .inr (.inl a)
      exact .inr (.inr (.inl b))
    exact .inl g
  · by_cases g : g4848 I
    · rcases h.many (ob3.mp g) 2 3 (by decide) with a|b
      · exact .inr (.inl a)
      exact .inr (.inr (.inl b))
    exact .inl g
  · by_cases g : g4848 I
    · rcases h.many (ob3.mp g) 2 4 (by decide) with a|b
      · exact .inr (.inl a)
      exact .inr (.inr (.inl b))
    exact .inl g
  · by_cases g : g4848 I
    · rcases h.many (ob3.mp g) 3 0 (by decide) with a|b
      · exact .inr (.inl a)
      exact .inr (.inr (.inl b))
    exact .inl g
  · by_cases g : g4848 I
    · rcases h.many (ob3.mp g) 3 1 (by decide) with a|b
      · exact .inr (.inl a)
      exact .inr (.inr (.inl b))
    exact .inl g
  · by_cases g : g4848 I
    · rcases h.many (ob3.mp g) 3 4 (by decide) with a|b
      · exact .inr (.inl a)
      exact .inr (.inr (.inl b))
    exact .inl g
  · by_cases g : g4848 I
    · rcases h.many (ob3.mp g) 4 0 (by decide) with a|b
      · exact .inr (.inl a)
      exact .inr (.inr (.inl b))
    exact .inl g
end Five
end Rota.Fifteen.Repair
