import Rota.TwoCounts

namespace Rota.Fifteen.Two
open Initial

theorem swapTotal (a b c d e : Prop) : total a b c d e = total b a c d e := by
  unfold total; rw [Nat.add_comm (wt a) (wt b)]

theorem countB {I : Test} {s : Nat} (h : 3 ≤ tally (ob I s)) :
    let a := ob I s 1
    let b := ob I s 0
    let c := ob I s 2
    let d := ob I s 3
    let e := ob I s 4
    (¬ (¬ (¬ (¬ (c ∨ (b ∨ a)) ∨ ¬ d) ∨ (¬ (¬ (b ∨ a) ∨ ¬ c) ∨ ¬ (¬ a ∨ ¬ b))) ∨ ¬ e) ∨
     (¬ (¬ (¬ (¬ (b ∨ a) ∨ ¬ c) ∨ ¬ (¬ a ∨ ¬ b)) ∨ ¬ d) ∨ ¬ (¬ c ∨ (¬ a ∨ ¬ b)))) := by
  rw [tally_eq,swapTotal] at h
  exact (th4899 _ _ _ _ _).mpr h

theorem countZ {I : Test} {s : Nat} (h : 2 ≤ tally (oz I s)) :
    let a := oz I s 1
    let b := oz I s 0
    let c := oz I s 2
    let d := oz I s 3
    let e := oz I s 4
    (¬ (¬ (d ∨ (c ∨ (b ∨ a))) ∨ ¬ e) ∨ (¬ (¬ (c ∨ (b ∨ a)) ∨ ¬ d) ∨
      (¬ (¬ (b ∨ a) ∨ ¬ c) ∨ ¬ (¬ a ∨ ¬ b)))) := by
  rw [tally_eq,swapTotal] at h
  exact (th4891 _ _ _ _ _).mpr h

theorem special {I : Test} (h : Conditions I) : Special I := by
  have y0 := h.y0
  have y1 := h.y1
  have yd : tally (dy I) = wt (I 27) + wt (I 23) + wt (I 15) + 2 := by
    rw [tally_eq,total]
    change wt (I 30) + wt (I 29) + wt (I 27) + wt (I 23) + wt (I 15) = _
    rw [show wt (I 30) = 1 by simp [wt,y0],show wt (I 29) = 1 by simp [wt,y1]]
    omega
  have z2 : g4891 I ↔ 2 ≤ tally (dz I) := by
    rw [tally_eq]; exact th4891 (I 30720) (I 29696) (I 27648) (I 23552) (I 15360)
  have z3 : g4899 I ↔ 3 ≤ tally (dz I) := by
    rw [tally_eq]; exact th4899 (I 30720) (I 29696) (I 27648) (I 23552) (I 15360)
  have z4 : g4905 I ↔ 4 ≤ tally (dz I) := by
    rw [tally_eq]; exact th4905 (I 30720) (I 29696) (I 27648) (I 23552) (I 15360)
  have z5 : ¬ g4907 I ↔ 5 ≤ tally (dz I) := by
    rw [tally_eq]; exact th4907 (I 30720) (I 29696) (I 27648) (I 23552) (I 15360)
  have y3 : g4894 I ↔ 3 ≤ tally (dy I) := by rw [yd]; exact th4894 _ _ _
  have y4 : g4902 I ↔ 4 ≤ tally (dy I) := by rw [yd]; exact th4902 _ _ _
  have y5 : ¬ g4906 I ↔ 5 ≤ tally (dy I) := by rw [yd]; exact th4906 _ _ _
  have s1 := (h.sort (by decide : (0 : Color) ≤ 1))
  have s2 := (h.sort (by decide : (1 : Color) ≤ 2))
  have s3 := (h.sort (by decide : (2 : Color) ≤ 3))
  have s4 := (h.sort (by decide : (3 : Color) ≤ 4))
  have le := h.order
  refine ⟨Or.inl h.y,Or.inl h.z,?_,Or.inl (z2.mpr h.big),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rcases h.hyp with ⟨i,hi⟩|hb
    · fin_cases i
      · exact Or.inl hi
      · exact Or.inr (.inl hi)
      · exact Or.inr (.inr (.inl hi))
      · exact Or.inr (.inr (.inr (.inl hi)))
      · exact Or.inr (.inr (.inr (.inr (.inl hi))))
    exact Or.inr (.inr (.inr (.inr (.inr (.inl (countB hb))))))
  · unfold e4; rw [y3,z3]; omega
  · unfold e5; rw [y4,z4]; omega
  · unfold e6; rw [y5]
    by_cases hz : g4907 I
    · exact .inr (.inl hz)
    exact .inl ((z5.mp hz).trans le)
  · rcases h.planes 2 (by decide) with a|b|c
    · exact .inl a
    · exact .inr (.inl (countB b))
    exact .inr (.inr (.inl (countZ c)))
  · rcases h.planes 3 (by decide) with a|b|c
    · exact .inl a
    · exact .inr (.inl (countB b))
    exact .inr (.inr (.inl (countZ c)))
  · rcases h.planes 4 (by decide) with a|b|c
    · exact .inl a
    · exact .inr (.inl (countB b))
    exact .inr (.inr (.inl (countZ c)))
  · simp only [e10]
    have s := s1
    change score (I 29) (I 29696) (I 94) (I 2078) ≤ score (I 30) (I 30720) (I 62) (I 1054) at s
    have c := compare s
    clear s
    grind
  · simp only [e11, g4989]
    have s := s1
    change score (I 29) (I 29696) (I 94) (I 2078) ≤ score (I 30) (I 30720) (I 62) (I 1054) at s
    have c := compare s
    clear s
    grind
  · simp only [e12, g4989, g4990, g4991]
    have s := s1
    change score (I 29) (I 29696) (I 94) (I 2078) ≤ score (I 30) (I 30720) (I 62) (I 1054) at s
    have c := compare s
    clear s
    grind
  · simp only [e13]
    have s := s2
    change score (I 27) (I 27648) (I 158) (I 4126) ≤ score (I 29) (I 29696) (I 94) (I 2078) at s
    have c := compare s
    clear s
    grind
  · simp only [e14, g4994, g4995]
    have s := s2
    change score (I 27) (I 27648) (I 158) (I 4126) ≤ score (I 29) (I 29696) (I 94) (I 2078) at s
    have c := compare s
    clear s
    grind
  · simp only [e15, g4994, g4995, g4996, g4997]
    have s := s2
    change score (I 27) (I 27648) (I 158) (I 4126) ≤ score (I 29) (I 29696) (I 94) (I 2078) at s
    have c := compare s
    clear s
    grind
  · simp only [e16]
    have s := s3
    change score (I 23) (I 23552) (I 286) (I 8222) ≤ score (I 27) (I 27648) (I 158) (I 4126) at s
    have c := compare s
    clear s
    grind
  · simp only [e17, g5000]
    have s := s3
    change score (I 23) (I 23552) (I 286) (I 8222) ≤ score (I 27) (I 27648) (I 158) (I 4126) at s
    have c := compare s
    clear s
    grind
  · simp only [e18, g5000, g5001, g5002]
    have s := s3
    change score (I 23) (I 23552) (I 286) (I 8222) ≤ score (I 27) (I 27648) (I 158) (I 4126) at s
    have c := compare s
    clear s
    grind
  · simp only [e19, g5000, g5001, g5002, g5003, g5004]
    have s := s3
    change score (I 23) (I 23552) (I 286) (I 8222) ≤ score (I 27) (I 27648) (I 158) (I 4126) at s
    have c := compare s
    clear s
    grind
  · simp only [e20]
    have s := s4
    change score (I 15) (I 15360) (I 542) (I 16414) ≤ score (I 23) (I 23552) (I 286) (I 8222) at s
    have c := compare s
    clear s
    grind
  · simp only [e21, g5007]
    have s := s4
    change score (I 15) (I 15360) (I 542) (I 16414) ≤ score (I 23) (I 23552) (I 286) (I 8222) at s
    have c := compare s
    clear s
    grind
  · simp only [e22, g5007, g5008, g5009]
    have s := s4
    change score (I 15) (I 15360) (I 542) (I 16414) ≤ score (I 23) (I 23552) (I 286) (I 8222) at s
    have c := compare s
    clear s
    grind
  · simp only [e23, g5007, g5008, g5009, g5010, g5011]
    have s := s4
    change score (I 15) (I 15360) (I 542) (I 16414) ≤ score (I 23) (I 23552) (I 286) (I 8222) at s
    have c := compare s
    clear s
    grind

end Rota.Fifteen.Two
