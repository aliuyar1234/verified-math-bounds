import Rota.Repair.ThreeGates
import Rota.TwoSpecial

/- Counter verification by induction along the gate graph.
Each auxiliary value has a numerical bound or its complement. -/
namespace Rota.Fifteen.Repair
open Three
open Two (wt total tally ob oz tally_eq)

theorem unit_le (p : Prop) : wt p ≤ 1 := by unfold wt; split <;> decide

noncomputable def v6_1 (I : Test) := wt (I 38)
theorem b6_1 (I : Test) : v6_1 I ≤ 1 := by
  exact unit_le _
theorem p6_1_1 (I : Test) : I 38 ↔ 1 ≤ v6_1 I := by
  by_cases a : I 38 <;> simp [v6_1,wt,a]
noncomputable def v6_2 (I : Test) := v6_1 I + wt (I 70)
theorem b6_2 (I : Test) : v6_2 I ≤ 2 := by
  exact Nat.add_le_add (b6_1 I) (unit_le _)
theorem p6_2_1 (I : Test) : g5091 I ↔ 1 ≤ v6_2 I := by
  simp only [g5091, p6_1_1, v6_2]
  by_cases h : I 70
  · rw [show wt (I 70) = 1 by simp [wt,h]]; grind
  rw [show wt (I 70) = 0 by simp [wt,h]]; grind
theorem p6_2_2 (I : Test) : g5090 I ↔ v6_2 I < 2 := by
  have bound := b6_1 I
  simp only [g5090, p6_1_1, v6_2]
  by_cases h : I 70
  · rw [show wt (I 70) = 1 by simp [wt,h]]; grind
  rw [show wt (I 70) = 0 by simp [wt,h]]; grind
noncomputable def v6_3 (I : Test) := v6_2 I + wt (I 134)
theorem b6_3 (I : Test) : v6_3 I ≤ 3 := by
  exact Nat.add_le_add (b6_2 I) (unit_le _)
theorem p6_3_1 (I : Test) : g5095 I ↔ 1 ≤ v6_3 I := by
  simp only [g5095, p6_2_1, v6_3]
  by_cases h : I 134
  · rw [show wt (I 134) = 1 by simp [wt,h]]; grind
  rw [show wt (I 134) = 0 by simp [wt,h]]; grind
theorem p6_3_2 (I : Test) : g5094 I ↔ 2 ≤ v6_3 I := by
  simp only [g5094, g5093, p6_2_2, p6_2_1, v6_3]
  by_cases h : I 134
  · rw [show wt (I 134) = 1 by simp [wt,h]]; grind
  rw [show wt (I 134) = 0 by simp [wt,h]]; grind
theorem p6_3_3 (I : Test) : g5092 I ↔ v6_3 I < 3 := by
  have bound := b6_2 I
  simp only [g5092, p6_2_2, v6_3]
  by_cases h : I 134
  · rw [show wt (I 134) = 1 by simp [wt,h]]; grind
  rw [show wt (I 134) = 0 by simp [wt,h]]; grind
noncomputable def v6_4 (I : Test) := v6_3 I + wt (I 262)
theorem b6_4 (I : Test) : v6_4 I ≤ 4 := by
  exact Nat.add_le_add (b6_3 I) (unit_le _)
theorem p6_4_2 (I : Test) : g5100 I ↔ 2 ≤ v6_4 I := by
  simp only [g5100, g5099, p6_3_2, p6_3_1, v6_4]
  by_cases h : I 262
  · rw [show wt (I 262) = 1 by simp [wt,h]]; grind
  rw [show wt (I 262) = 0 by simp [wt,h]]; grind
theorem p6_4_3 (I : Test) : g5098 I ↔ 3 ≤ v6_4 I := by
  simp only [g5098, g5097, p6_3_3, p6_3_2, v6_4]
  by_cases h : I 262
  · rw [show wt (I 262) = 1 by simp [wt,h]]; grind
  rw [show wt (I 262) = 0 by simp [wt,h]]; grind
theorem p6_4_4 (I : Test) : g5096 I ↔ v6_4 I < 4 := by
  have bound := b6_3 I
  simp only [g5096, p6_3_3, v6_4]
  by_cases h : I 262
  · rw [show wt (I 262) = 1 by simp [wt,h]]; grind
  rw [show wt (I 262) = 0 by simp [wt,h]]; grind
noncomputable def v6_5 (I : Test) := v6_4 I + wt (I 518)
theorem b6_5 (I : Test) : v6_5 I ≤ 5 := by
  exact Nat.add_le_add (b6_4 I) (unit_le _)
theorem p6_5_3 (I : Test) : g5106 I ↔ 3 ≤ v6_5 I := by
  simp only [g5106, g5105, p6_4_3, p6_4_2, v6_5]
  by_cases h : I 518
  · rw [show wt (I 518) = 1 by simp [wt,h]]; grind
  rw [show wt (I 518) = 0 by simp [wt,h]]; grind
theorem p6_5_4 (I : Test) : g5104 I ↔ 4 ≤ v6_5 I := by
  simp only [g5104, g5103, p6_4_4, p6_4_3, v6_5]
  by_cases h : I 518
  · rw [show wt (I 518) = 1 by simp [wt,h]]; grind
  rw [show wt (I 518) = 0 by simp [wt,h]]; grind
theorem p6_5_5 (I : Test) : g5102 I ↔ v6_5 I < 5 := by
  have bound := b6_4 I
  simp only [g5102, p6_4_4, v6_5]
  by_cases h : I 518
  · rw [show wt (I 518) = 1 by simp [wt,h]]; grind
  rw [show wt (I 518) = 0 by simp [wt,h]]; grind
noncomputable def v6_6 (I : Test) := v6_5 I + wt (I 1030)
theorem b6_6 (I : Test) : v6_6 I ≤ 6 := by
  exact Nat.add_le_add (b6_5 I) (unit_le _)
theorem p6_6_4 (I : Test) : g5114 I ↔ 4 ≤ v6_6 I := by
  simp only [g5114, g5113, p6_5_4, p6_5_3, v6_6]
  by_cases h : I 1030
  · rw [show wt (I 1030) = 1 by simp [wt,h]]; grind
  rw [show wt (I 1030) = 0 by simp [wt,h]]; grind
theorem p6_6_5 (I : Test) : g5112 I ↔ 5 ≤ v6_6 I := by
  simp only [g5112, g5111, p6_5_5, p6_5_4, v6_6]
  by_cases h : I 1030
  · rw [show wt (I 1030) = 1 by simp [wt,h]]; grind
  rw [show wt (I 1030) = 0 by simp [wt,h]]; grind
theorem p6_6_6 (I : Test) : g5110 I ↔ v6_6 I < 6 := by
  have bound := b6_5 I
  simp only [g5110, p6_5_5, v6_6]
  by_cases h : I 1030
  · rw [show wt (I 1030) = 1 by simp [wt,h]]; grind
  rw [show wt (I 1030) = 0 by simp [wt,h]]; grind
noncomputable def v6_7 (I : Test) := v6_6 I + wt (I 2054)
theorem b6_7 (I : Test) : v6_7 I ≤ 7 := by
  exact Nat.add_le_add (b6_6 I) (unit_le _)
theorem p6_7_5 (I : Test) : g5124 I ↔ 5 ≤ v6_7 I := by
  simp only [g5124, g5123, p6_6_5, p6_6_4, v6_7]
  by_cases h : I 2054
  · rw [show wt (I 2054) = 1 by simp [wt,h]]; grind
  rw [show wt (I 2054) = 0 by simp [wt,h]]; grind
theorem p6_7_6 (I : Test) : g5122 I ↔ 6 ≤ v6_7 I := by
  simp only [g5122, g5121, p6_6_6, p6_6_5, v6_7]
  by_cases h : I 2054
  · rw [show wt (I 2054) = 1 by simp [wt,h]]; grind
  rw [show wt (I 2054) = 0 by simp [wt,h]]; grind
theorem p6_7_7 (I : Test) : g5120 I ↔ v6_7 I < 7 := by
  have bound := b6_6 I
  simp only [g5120, p6_6_6, v6_7]
  by_cases h : I 2054
  · rw [show wt (I 2054) = 1 by simp [wt,h]]; grind
  rw [show wt (I 2054) = 0 by simp [wt,h]]; grind
noncomputable def v6_8 (I : Test) := v6_7 I + wt (I 4102)
theorem b6_8 (I : Test) : v6_8 I ≤ 8 := by
  exact Nat.add_le_add (b6_7 I) (unit_le _)
theorem p6_8_6 (I : Test) : g5136 I ↔ 6 ≤ v6_8 I := by
  simp only [g5136, g5135, p6_7_6, p6_7_5, v6_8]
  by_cases h : I 4102
  · rw [show wt (I 4102) = 1 by simp [wt,h]]; grind
  rw [show wt (I 4102) = 0 by simp [wt,h]]; grind
theorem p6_8_7 (I : Test) : g5134 I ↔ 7 ≤ v6_8 I := by
  simp only [g5134, g5133, p6_7_7, p6_7_6, v6_8]
  by_cases h : I 4102
  · rw [show wt (I 4102) = 1 by simp [wt,h]]; grind
  rw [show wt (I 4102) = 0 by simp [wt,h]]; grind
theorem p6_8_8 (I : Test) : g5132 I ↔ v6_8 I < 8 := by
  have bound := b6_7 I
  simp only [g5132, p6_7_7, v6_8]
  by_cases h : I 4102
  · rw [show wt (I 4102) = 1 by simp [wt,h]]; grind
  rw [show wt (I 4102) = 0 by simp [wt,h]]; grind
noncomputable def v6_9 (I : Test) := v6_8 I + wt (I 8198)
theorem b6_9 (I : Test) : v6_9 I ≤ 9 := by
  exact Nat.add_le_add (b6_8 I) (unit_le _)
theorem p6_9_7 (I : Test) : g5149 I ↔ 7 ≤ v6_9 I := by
  simp only [g5149, g5148, p6_8_7, p6_8_6, v6_9]
  by_cases h : I 8198
  · rw [show wt (I 8198) = 1 by simp [wt,h]]; grind
  rw [show wt (I 8198) = 0 by simp [wt,h]]; grind
theorem p6_9_8 (I : Test) : g5147 I ↔ 8 ≤ v6_9 I := by
  simp only [g5147, g5146, p6_8_8, p6_8_7, v6_9]
  by_cases h : I 8198
  · rw [show wt (I 8198) = 1 by simp [wt,h]]; grind
  rw [show wt (I 8198) = 0 by simp [wt,h]]; grind
noncomputable def v6_10 (I : Test) := v6_9 I + wt (I 16390)
theorem b6_10 (I : Test) : v6_10 I ≤ 10 := by
  exact Nat.add_le_add (b6_9 I) (unit_le _)
theorem p6_10_8 (I : Test) : g5162 I ↔ 8 ≤ v6_10 I := by
  simp only [g5162, g5161, p6_9_8, p6_9_7, v6_10]
  by_cases h : I 16390
  · rw [show wt (I 16390) = 1 by simp [wt,h]]; grind
  rw [show wt (I 16390) = 0 by simp [wt,h]]; grind
theorem check6 (I : Test)
    (h : 8 ≤ tally (ob I 6) + tally (oz I 6)) : g5162 I := by
  apply (p6_10_8 I).mpr
  rw [tally_eq,tally_eq] at h
  simp only [total,Nat.add_assoc] at h
  simp only [v6_1,v6_2,v6_3,v6_4,v6_5,v6_6,v6_7,v6_8,v6_9,v6_10,Nat.add_assoc]
  exact h

noncomputable def v14_1 (I : Test) := wt (I 46)
theorem b14_1 (I : Test) : v14_1 I ≤ 1 := by
  exact unit_le _
theorem p14_1_1 (I : Test) : I 46 ↔ 1 ≤ v14_1 I := by
  by_cases a : I 46 <;> simp [v14_1,wt,a]
noncomputable def v14_2 (I : Test) := v14_1 I + wt (I 78)
theorem b14_2 (I : Test) : v14_2 I ≤ 2 := by
  exact Nat.add_le_add (b14_1 I) (unit_le _)
theorem p14_2_1 (I : Test) : g5177 I ↔ 1 ≤ v14_2 I := by
  simp only [g5177, p14_1_1, v14_2]
  by_cases h : I 78
  · rw [show wt (I 78) = 1 by simp [wt,h]]; grind
  rw [show wt (I 78) = 0 by simp [wt,h]]; grind
theorem p14_2_2 (I : Test) : g5176 I ↔ v14_2 I < 2 := by
  have bound := b14_1 I
  simp only [g5176, p14_1_1, v14_2]
  by_cases h : I 78
  · rw [show wt (I 78) = 1 by simp [wt,h]]; grind
  rw [show wt (I 78) = 0 by simp [wt,h]]; grind
noncomputable def v14_3 (I : Test) := v14_2 I + wt (I 142)
theorem b14_3 (I : Test) : v14_3 I ≤ 3 := by
  exact Nat.add_le_add (b14_2 I) (unit_le _)
theorem p14_3_1 (I : Test) : g5181 I ↔ 1 ≤ v14_3 I := by
  simp only [g5181, p14_2_1, v14_3]
  by_cases h : I 142
  · rw [show wt (I 142) = 1 by simp [wt,h]]; grind
  rw [show wt (I 142) = 0 by simp [wt,h]]; grind
theorem p14_3_2 (I : Test) : g5180 I ↔ 2 ≤ v14_3 I := by
  simp only [g5180, g5179, p14_2_2, p14_2_1, v14_3]
  by_cases h : I 142
  · rw [show wt (I 142) = 1 by simp [wt,h]]; grind
  rw [show wt (I 142) = 0 by simp [wt,h]]; grind
theorem p14_3_3 (I : Test) : g5178 I ↔ v14_3 I < 3 := by
  have bound := b14_2 I
  simp only [g5178, p14_2_2, v14_3]
  by_cases h : I 142
  · rw [show wt (I 142) = 1 by simp [wt,h]]; grind
  rw [show wt (I 142) = 0 by simp [wt,h]]; grind
noncomputable def v14_4 (I : Test) := v14_3 I + wt (I 270)
theorem b14_4 (I : Test) : v14_4 I ≤ 4 := by
  exact Nat.add_le_add (b14_3 I) (unit_le _)
theorem p14_4_1 (I : Test) : g5187 I ↔ 1 ≤ v14_4 I := by
  simp only [g5187, p14_3_1, v14_4]
  by_cases h : I 270
  · rw [show wt (I 270) = 1 by simp [wt,h]]; grind
  rw [show wt (I 270) = 0 by simp [wt,h]]; grind
theorem p14_4_2 (I : Test) : g5186 I ↔ 2 ≤ v14_4 I := by
  simp only [g5186, g5185, p14_3_2, p14_3_1, v14_4]
  by_cases h : I 270
  · rw [show wt (I 270) = 1 by simp [wt,h]]; grind
  rw [show wt (I 270) = 0 by simp [wt,h]]; grind
theorem p14_4_3 (I : Test) : g5184 I ↔ 3 ≤ v14_4 I := by
  simp only [g5184, g5183, p14_3_3, p14_3_2, v14_4]
  by_cases h : I 270
  · rw [show wt (I 270) = 1 by simp [wt,h]]; grind
  rw [show wt (I 270) = 0 by simp [wt,h]]; grind
theorem p14_4_4 (I : Test) : g5182 I ↔ v14_4 I < 4 := by
  have bound := b14_3 I
  simp only [g5182, p14_3_3, v14_4]
  by_cases h : I 270
  · rw [show wt (I 270) = 1 by simp [wt,h]]; grind
  rw [show wt (I 270) = 0 by simp [wt,h]]; grind
noncomputable def v14_5 (I : Test) := v14_4 I + wt (I 526)
theorem b14_5 (I : Test) : v14_5 I ≤ 5 := by
  exact Nat.add_le_add (b14_4 I) (unit_le _)
theorem p14_5_1 (I : Test) : g5195 I ↔ 1 ≤ v14_5 I := by
  simp only [g5195, p14_4_1, v14_5]
  by_cases h : I 526
  · rw [show wt (I 526) = 1 by simp [wt,h]]; grind
  rw [show wt (I 526) = 0 by simp [wt,h]]; grind
theorem p14_5_2 (I : Test) : g5194 I ↔ 2 ≤ v14_5 I := by
  simp only [g5194, g5193, p14_4_2, p14_4_1, v14_5]
  by_cases h : I 526
  · rw [show wt (I 526) = 1 by simp [wt,h]]; grind
  rw [show wt (I 526) = 0 by simp [wt,h]]; grind
theorem p14_5_3 (I : Test) : g5192 I ↔ 3 ≤ v14_5 I := by
  simp only [g5192, g5191, p14_4_3, p14_4_2, v14_5]
  by_cases h : I 526
  · rw [show wt (I 526) = 1 by simp [wt,h]]; grind
  rw [show wt (I 526) = 0 by simp [wt,h]]; grind
theorem p14_5_4 (I : Test) : g5190 I ↔ 4 ≤ v14_5 I := by
  simp only [g5190, g5189, p14_4_4, p14_4_3, v14_5]
  by_cases h : I 526
  · rw [show wt (I 526) = 1 by simp [wt,h]]; grind
  rw [show wt (I 526) = 0 by simp [wt,h]]; grind
theorem p14_5_5 (I : Test) : g5188 I ↔ v14_5 I < 5 := by
  have bound := b14_4 I
  simp only [g5188, p14_4_4, v14_5]
  by_cases h : I 526
  · rw [show wt (I 526) = 1 by simp [wt,h]]; grind
  rw [show wt (I 526) = 0 by simp [wt,h]]; grind
noncomputable def v14_6 (I : Test) := v14_5 I + wt (I 1038)
theorem b14_6 (I : Test) : v14_6 I ≤ 6 := by
  exact Nat.add_le_add (b14_5 I) (unit_le _)
theorem p14_6_1 (I : Test) : g5204 I ↔ 1 ≤ v14_6 I := by
  simp only [g5204, p14_5_1, v14_6]
  by_cases h : I 1038
  · rw [show wt (I 1038) = 1 by simp [wt,h]]; grind
  rw [show wt (I 1038) = 0 by simp [wt,h]]; grind
theorem p14_6_2 (I : Test) : g5203 I ↔ 2 ≤ v14_6 I := by
  simp only [g5203, g5202, p14_5_2, p14_5_1, v14_6]
  by_cases h : I 1038
  · rw [show wt (I 1038) = 1 by simp [wt,h]]; grind
  rw [show wt (I 1038) = 0 by simp [wt,h]]; grind
theorem p14_6_3 (I : Test) : g5201 I ↔ 3 ≤ v14_6 I := by
  simp only [g5201, g5200, p14_5_3, p14_5_2, v14_6]
  by_cases h : I 1038
  · rw [show wt (I 1038) = 1 by simp [wt,h]]; grind
  rw [show wt (I 1038) = 0 by simp [wt,h]]; grind
theorem p14_6_4 (I : Test) : g5199 I ↔ 4 ≤ v14_6 I := by
  simp only [g5199, g5198, p14_5_4, p14_5_3, v14_6]
  by_cases h : I 1038
  · rw [show wt (I 1038) = 1 by simp [wt,h]]; grind
  rw [show wt (I 1038) = 0 by simp [wt,h]]; grind
theorem p14_6_5 (I : Test) : g5197 I ↔ 5 ≤ v14_6 I := by
  simp only [g5197, g5196, p14_5_5, p14_5_4, v14_6]
  by_cases h : I 1038
  · rw [show wt (I 1038) = 1 by simp [wt,h]]; grind
  rw [show wt (I 1038) = 0 by simp [wt,h]]; grind
noncomputable def v14_7 (I : Test) := v14_6 I + wt (I 2062)
theorem b14_7 (I : Test) : v14_7 I ≤ 7 := by
  exact Nat.add_le_add (b14_6 I) (unit_le _)
theorem p14_7_2 (I : Test) : g5212 I ↔ 2 ≤ v14_7 I := by
  simp only [g5212, g5211, p14_6_2, p14_6_1, v14_7]
  by_cases h : I 2062
  · rw [show wt (I 2062) = 1 by simp [wt,h]]; grind
  rw [show wt (I 2062) = 0 by simp [wt,h]]; grind
theorem p14_7_3 (I : Test) : g5210 I ↔ 3 ≤ v14_7 I := by
  simp only [g5210, g5209, p14_6_3, p14_6_2, v14_7]
  by_cases h : I 2062
  · rw [show wt (I 2062) = 1 by simp [wt,h]]; grind
  rw [show wt (I 2062) = 0 by simp [wt,h]]; grind
theorem p14_7_4 (I : Test) : g5208 I ↔ 4 ≤ v14_7 I := by
  simp only [g5208, g5207, p14_6_4, p14_6_3, v14_7]
  by_cases h : I 2062
  · rw [show wt (I 2062) = 1 by simp [wt,h]]; grind
  rw [show wt (I 2062) = 0 by simp [wt,h]]; grind
theorem p14_7_5 (I : Test) : g5206 I ↔ 5 ≤ v14_7 I := by
  simp only [g5206, g5205, p14_6_5, p14_6_4, v14_7]
  by_cases h : I 2062
  · rw [show wt (I 2062) = 1 by simp [wt,h]]; grind
  rw [show wt (I 2062) = 0 by simp [wt,h]]; grind
noncomputable def v14_8 (I : Test) := v14_7 I + wt (I 4110)
theorem b14_8 (I : Test) : v14_8 I ≤ 8 := by
  exact Nat.add_le_add (b14_7 I) (unit_le _)
theorem p14_8_3 (I : Test) : g5219 I ↔ 3 ≤ v14_8 I := by
  simp only [g5219, g5218, p14_7_3, p14_7_2, v14_8]
  by_cases h : I 4110
  · rw [show wt (I 4110) = 1 by simp [wt,h]]; grind
  rw [show wt (I 4110) = 0 by simp [wt,h]]; grind
theorem p14_8_4 (I : Test) : g5217 I ↔ 4 ≤ v14_8 I := by
  simp only [g5217, g5216, p14_7_4, p14_7_3, v14_8]
  by_cases h : I 4110
  · rw [show wt (I 4110) = 1 by simp [wt,h]]; grind
  rw [show wt (I 4110) = 0 by simp [wt,h]]; grind
theorem p14_8_5 (I : Test) : g5215 I ↔ 5 ≤ v14_8 I := by
  simp only [g5215, g5214, p14_7_5, p14_7_4, v14_8]
  by_cases h : I 4110
  · rw [show wt (I 4110) = 1 by simp [wt,h]]; grind
  rw [show wt (I 4110) = 0 by simp [wt,h]]; grind
noncomputable def v14_9 (I : Test) := v14_8 I + wt (I 8206)
theorem b14_9 (I : Test) : v14_9 I ≤ 9 := by
  exact Nat.add_le_add (b14_8 I) (unit_le _)
theorem p14_9_4 (I : Test) : g5226 I ↔ 4 ≤ v14_9 I := by
  simp only [g5226, g5225, p14_8_4, p14_8_3, v14_9]
  by_cases h : I 8206
  · rw [show wt (I 8206) = 1 by simp [wt,h]]; grind
  rw [show wt (I 8206) = 0 by simp [wt,h]]; grind
theorem p14_9_5 (I : Test) : g5224 I ↔ 5 ≤ v14_9 I := by
  simp only [g5224, g5223, p14_8_5, p14_8_4, v14_9]
  by_cases h : I 8206
  · rw [show wt (I 8206) = 1 by simp [wt,h]]; grind
  rw [show wt (I 8206) = 0 by simp [wt,h]]; grind
noncomputable def v14_10 (I : Test) := v14_9 I + wt (I 16398)
theorem b14_10 (I : Test) : v14_10 I ≤ 10 := by
  exact Nat.add_le_add (b14_9 I) (unit_le _)
theorem p14_10_5 (I : Test) : g5233 I ↔ 5 ≤ v14_10 I := by
  simp only [g5233, g5232, p14_9_5, p14_9_4, v14_10]
  by_cases h : I 16398
  · rw [show wt (I 16398) = 1 by simp [wt,h]]; grind
  rw [show wt (I 16398) = 0 by simp [wt,h]]; grind
theorem check14 (I : Test)
    (h : 5 ≤ tally (ob I 14) + tally (oz I 14)) : g5233 I := by
  apply (p14_10_5 I).mpr
  rw [tally_eq,tally_eq] at h
  simp only [total,Nat.add_assoc] at h
  simp only [v14_1,v14_2,v14_3,v14_4,v14_5,v14_6,v14_7,v14_8,v14_9,v14_10,Nat.add_assoc]
  exact h

noncomputable def v22_1 (I : Test) := wt (I 54)
theorem b22_1 (I : Test) : v22_1 I ≤ 1 := by
  exact unit_le _
theorem p22_1_1 (I : Test) : I 54 ↔ 1 ≤ v22_1 I := by
  by_cases a : I 54 <;> simp [v22_1,wt,a]
noncomputable def v22_2 (I : Test) := v22_1 I + wt (I 86)
theorem b22_2 (I : Test) : v22_2 I ≤ 2 := by
  exact Nat.add_le_add (b22_1 I) (unit_le _)
theorem p22_2_1 (I : Test) : g5242 I ↔ 1 ≤ v22_2 I := by
  simp only [g5242, p22_1_1, v22_2]
  by_cases h : I 86
  · rw [show wt (I 86) = 1 by simp [wt,h]]; grind
  rw [show wt (I 86) = 0 by simp [wt,h]]; grind
theorem p22_2_2 (I : Test) : g5241 I ↔ v22_2 I < 2 := by
  have bound := b22_1 I
  simp only [g5241, p22_1_1, v22_2]
  by_cases h : I 86
  · rw [show wt (I 86) = 1 by simp [wt,h]]; grind
  rw [show wt (I 86) = 0 by simp [wt,h]]; grind
noncomputable def v22_3 (I : Test) := v22_2 I + wt (I 150)
theorem b22_3 (I : Test) : v22_3 I ≤ 3 := by
  exact Nat.add_le_add (b22_2 I) (unit_le _)
theorem p22_3_1 (I : Test) : g5246 I ↔ 1 ≤ v22_3 I := by
  simp only [g5246, p22_2_1, v22_3]
  by_cases h : I 150
  · rw [show wt (I 150) = 1 by simp [wt,h]]; grind
  rw [show wt (I 150) = 0 by simp [wt,h]]; grind
theorem p22_3_2 (I : Test) : g5245 I ↔ 2 ≤ v22_3 I := by
  simp only [g5245, g5244, p22_2_2, p22_2_1, v22_3]
  by_cases h : I 150
  · rw [show wt (I 150) = 1 by simp [wt,h]]; grind
  rw [show wt (I 150) = 0 by simp [wt,h]]; grind
theorem p22_3_3 (I : Test) : g5243 I ↔ v22_3 I < 3 := by
  have bound := b22_2 I
  simp only [g5243, p22_2_2, v22_3]
  by_cases h : I 150
  · rw [show wt (I 150) = 1 by simp [wt,h]]; grind
  rw [show wt (I 150) = 0 by simp [wt,h]]; grind
noncomputable def v22_4 (I : Test) := v22_3 I + wt (I 278)
theorem b22_4 (I : Test) : v22_4 I ≤ 4 := by
  exact Nat.add_le_add (b22_3 I) (unit_le _)
theorem p22_4_1 (I : Test) : g5252 I ↔ 1 ≤ v22_4 I := by
  simp only [g5252, p22_3_1, v22_4]
  by_cases h : I 278
  · rw [show wt (I 278) = 1 by simp [wt,h]]; grind
  rw [show wt (I 278) = 0 by simp [wt,h]]; grind
theorem p22_4_2 (I : Test) : g5251 I ↔ 2 ≤ v22_4 I := by
  simp only [g5251, g5250, p22_3_2, p22_3_1, v22_4]
  by_cases h : I 278
  · rw [show wt (I 278) = 1 by simp [wt,h]]; grind
  rw [show wt (I 278) = 0 by simp [wt,h]]; grind
theorem p22_4_3 (I : Test) : g5249 I ↔ 3 ≤ v22_4 I := by
  simp only [g5249, g5248, p22_3_3, p22_3_2, v22_4]
  by_cases h : I 278
  · rw [show wt (I 278) = 1 by simp [wt,h]]; grind
  rw [show wt (I 278) = 0 by simp [wt,h]]; grind
theorem p22_4_4 (I : Test) : g5247 I ↔ v22_4 I < 4 := by
  have bound := b22_3 I
  simp only [g5247, p22_3_3, v22_4]
  by_cases h : I 278
  · rw [show wt (I 278) = 1 by simp [wt,h]]; grind
  rw [show wt (I 278) = 0 by simp [wt,h]]; grind
noncomputable def v22_5 (I : Test) := v22_4 I + wt (I 534)
theorem b22_5 (I : Test) : v22_5 I ≤ 5 := by
  exact Nat.add_le_add (b22_4 I) (unit_le _)
theorem p22_5_1 (I : Test) : g5260 I ↔ 1 ≤ v22_5 I := by
  simp only [g5260, p22_4_1, v22_5]
  by_cases h : I 534
  · rw [show wt (I 534) = 1 by simp [wt,h]]; grind
  rw [show wt (I 534) = 0 by simp [wt,h]]; grind
theorem p22_5_2 (I : Test) : g5259 I ↔ 2 ≤ v22_5 I := by
  simp only [g5259, g5258, p22_4_2, p22_4_1, v22_5]
  by_cases h : I 534
  · rw [show wt (I 534) = 1 by simp [wt,h]]; grind
  rw [show wt (I 534) = 0 by simp [wt,h]]; grind
theorem p22_5_3 (I : Test) : g5257 I ↔ 3 ≤ v22_5 I := by
  simp only [g5257, g5256, p22_4_3, p22_4_2, v22_5]
  by_cases h : I 534
  · rw [show wt (I 534) = 1 by simp [wt,h]]; grind
  rw [show wt (I 534) = 0 by simp [wt,h]]; grind
theorem p22_5_4 (I : Test) : g5255 I ↔ 4 ≤ v22_5 I := by
  simp only [g5255, g5254, p22_4_4, p22_4_3, v22_5]
  by_cases h : I 534
  · rw [show wt (I 534) = 1 by simp [wt,h]]; grind
  rw [show wt (I 534) = 0 by simp [wt,h]]; grind
theorem p22_5_5 (I : Test) : g5253 I ↔ v22_5 I < 5 := by
  have bound := b22_4 I
  simp only [g5253, p22_4_4, v22_5]
  by_cases h : I 534
  · rw [show wt (I 534) = 1 by simp [wt,h]]; grind
  rw [show wt (I 534) = 0 by simp [wt,h]]; grind
noncomputable def v22_6 (I : Test) := v22_5 I + wt (I 1046)
theorem b22_6 (I : Test) : v22_6 I ≤ 6 := by
  exact Nat.add_le_add (b22_5 I) (unit_le _)
theorem p22_6_1 (I : Test) : g5269 I ↔ 1 ≤ v22_6 I := by
  simp only [g5269, p22_5_1, v22_6]
  by_cases h : I 1046
  · rw [show wt (I 1046) = 1 by simp [wt,h]]; grind
  rw [show wt (I 1046) = 0 by simp [wt,h]]; grind
theorem p22_6_2 (I : Test) : g5268 I ↔ 2 ≤ v22_6 I := by
  simp only [g5268, g5267, p22_5_2, p22_5_1, v22_6]
  by_cases h : I 1046
  · rw [show wt (I 1046) = 1 by simp [wt,h]]; grind
  rw [show wt (I 1046) = 0 by simp [wt,h]]; grind
theorem p22_6_3 (I : Test) : g5266 I ↔ 3 ≤ v22_6 I := by
  simp only [g5266, g5265, p22_5_3, p22_5_2, v22_6]
  by_cases h : I 1046
  · rw [show wt (I 1046) = 1 by simp [wt,h]]; grind
  rw [show wt (I 1046) = 0 by simp [wt,h]]; grind
theorem p22_6_4 (I : Test) : g5264 I ↔ 4 ≤ v22_6 I := by
  simp only [g5264, g5263, p22_5_4, p22_5_3, v22_6]
  by_cases h : I 1046
  · rw [show wt (I 1046) = 1 by simp [wt,h]]; grind
  rw [show wt (I 1046) = 0 by simp [wt,h]]; grind
theorem p22_6_5 (I : Test) : g5262 I ↔ 5 ≤ v22_6 I := by
  simp only [g5262, g5261, p22_5_5, p22_5_4, v22_6]
  by_cases h : I 1046
  · rw [show wt (I 1046) = 1 by simp [wt,h]]; grind
  rw [show wt (I 1046) = 0 by simp [wt,h]]; grind
noncomputable def v22_7 (I : Test) := v22_6 I + wt (I 2070)
theorem b22_7 (I : Test) : v22_7 I ≤ 7 := by
  exact Nat.add_le_add (b22_6 I) (unit_le _)
theorem p22_7_2 (I : Test) : g5277 I ↔ 2 ≤ v22_7 I := by
  simp only [g5277, g5276, p22_6_2, p22_6_1, v22_7]
  by_cases h : I 2070
  · rw [show wt (I 2070) = 1 by simp [wt,h]]; grind
  rw [show wt (I 2070) = 0 by simp [wt,h]]; grind
theorem p22_7_3 (I : Test) : g5275 I ↔ 3 ≤ v22_7 I := by
  simp only [g5275, g5274, p22_6_3, p22_6_2, v22_7]
  by_cases h : I 2070
  · rw [show wt (I 2070) = 1 by simp [wt,h]]; grind
  rw [show wt (I 2070) = 0 by simp [wt,h]]; grind
theorem p22_7_4 (I : Test) : g5273 I ↔ 4 ≤ v22_7 I := by
  simp only [g5273, g5272, p22_6_4, p22_6_3, v22_7]
  by_cases h : I 2070
  · rw [show wt (I 2070) = 1 by simp [wt,h]]; grind
  rw [show wt (I 2070) = 0 by simp [wt,h]]; grind
theorem p22_7_5 (I : Test) : g5271 I ↔ 5 ≤ v22_7 I := by
  simp only [g5271, g5270, p22_6_5, p22_6_4, v22_7]
  by_cases h : I 2070
  · rw [show wt (I 2070) = 1 by simp [wt,h]]; grind
  rw [show wt (I 2070) = 0 by simp [wt,h]]; grind
noncomputable def v22_8 (I : Test) := v22_7 I + wt (I 4118)
theorem b22_8 (I : Test) : v22_8 I ≤ 8 := by
  exact Nat.add_le_add (b22_7 I) (unit_le _)
theorem p22_8_3 (I : Test) : g5284 I ↔ 3 ≤ v22_8 I := by
  simp only [g5284, g5283, p22_7_3, p22_7_2, v22_8]
  by_cases h : I 4118
  · rw [show wt (I 4118) = 1 by simp [wt,h]]; grind
  rw [show wt (I 4118) = 0 by simp [wt,h]]; grind
theorem p22_8_4 (I : Test) : g5282 I ↔ 4 ≤ v22_8 I := by
  simp only [g5282, g5281, p22_7_4, p22_7_3, v22_8]
  by_cases h : I 4118
  · rw [show wt (I 4118) = 1 by simp [wt,h]]; grind
  rw [show wt (I 4118) = 0 by simp [wt,h]]; grind
theorem p22_8_5 (I : Test) : g5280 I ↔ 5 ≤ v22_8 I := by
  simp only [g5280, g5279, p22_7_5, p22_7_4, v22_8]
  by_cases h : I 4118
  · rw [show wt (I 4118) = 1 by simp [wt,h]]; grind
  rw [show wt (I 4118) = 0 by simp [wt,h]]; grind
noncomputable def v22_9 (I : Test) := v22_8 I + wt (I 8214)
theorem b22_9 (I : Test) : v22_9 I ≤ 9 := by
  exact Nat.add_le_add (b22_8 I) (unit_le _)
theorem p22_9_4 (I : Test) : g5291 I ↔ 4 ≤ v22_9 I := by
  simp only [g5291, g5290, p22_8_4, p22_8_3, v22_9]
  by_cases h : I 8214
  · rw [show wt (I 8214) = 1 by simp [wt,h]]; grind
  rw [show wt (I 8214) = 0 by simp [wt,h]]; grind
theorem p22_9_5 (I : Test) : g5289 I ↔ 5 ≤ v22_9 I := by
  simp only [g5289, g5288, p22_8_5, p22_8_4, v22_9]
  by_cases h : I 8214
  · rw [show wt (I 8214) = 1 by simp [wt,h]]; grind
  rw [show wt (I 8214) = 0 by simp [wt,h]]; grind
noncomputable def v22_10 (I : Test) := v22_9 I + wt (I 16406)
theorem b22_10 (I : Test) : v22_10 I ≤ 10 := by
  exact Nat.add_le_add (b22_9 I) (unit_le _)
theorem p22_10_5 (I : Test) : g5298 I ↔ 5 ≤ v22_10 I := by
  simp only [g5298, g5297, p22_9_5, p22_9_4, v22_10]
  by_cases h : I 16406
  · rw [show wt (I 16406) = 1 by simp [wt,h]]; grind
  rw [show wt (I 16406) = 0 by simp [wt,h]]; grind
theorem check22 (I : Test)
    (h : 5 ≤ tally (ob I 22) + tally (oz I 22)) : g5298 I := by
  apply (p22_10_5 I).mpr
  rw [tally_eq,tally_eq] at h
  simp only [total,Nat.add_assoc] at h
  simp only [v22_1,v22_2,v22_3,v22_4,v22_5,v22_6,v22_7,v22_8,v22_9,v22_10,Nat.add_assoc]
  exact h

noncomputable def v30_1 (I : Test) := wt (I 62)
theorem b30_1 (I : Test) : v30_1 I ≤ 1 := by
  exact unit_le _
theorem p30_1_1 (I : Test) : I 62 ↔ 1 ≤ v30_1 I := by
  by_cases a : I 62 <;> simp [v30_1,wt,a]
noncomputable def v30_2 (I : Test) := v30_1 I + wt (I 94)
theorem b30_2 (I : Test) : v30_2 I ≤ 2 := by
  exact Nat.add_le_add (b30_1 I) (unit_le _)
theorem p30_2_1 (I : Test) : g5051 I ↔ 1 ≤ v30_2 I := by
  simp only [g5051, p30_1_1, v30_2]
  by_cases h : I 94
  · rw [show wt (I 94) = 1 by simp [wt,h]]; grind
  rw [show wt (I 94) = 0 by simp [wt,h]]; grind
theorem p30_2_2 (I : Test) : g5050 I ↔ v30_2 I < 2 := by
  have bound := b30_1 I
  simp only [g5050, p30_1_1, v30_2]
  by_cases h : I 94
  · rw [show wt (I 94) = 1 by simp [wt,h]]; grind
  rw [show wt (I 94) = 0 by simp [wt,h]]; grind
noncomputable def v30_3 (I : Test) := v30_2 I + wt (I 158)
theorem b30_3 (I : Test) : v30_3 I ≤ 3 := by
  exact Nat.add_le_add (b30_2 I) (unit_le _)
theorem p30_3_1 (I : Test) : g5054 I ↔ 1 ≤ v30_3 I := by
  simp only [g5054, p30_2_1, v30_3]
  by_cases h : I 158
  · rw [show wt (I 158) = 1 by simp [wt,h]]; grind
  rw [show wt (I 158) = 0 by simp [wt,h]]; grind
theorem p30_3_2 (I : Test) : g5053 I ↔ 2 ≤ v30_3 I := by
  simp only [g5053, g5052, p30_2_2, p30_2_1, v30_3]
  by_cases h : I 158
  · rw [show wt (I 158) = 1 by simp [wt,h]]; grind
  rw [show wt (I 158) = 0 by simp [wt,h]]; grind
theorem p30_3_3 (I : Test) : g5061 I ↔ v30_3 I < 3 := by
  have bound := b30_2 I
  simp only [g5061, p30_2_2, v30_3]
  by_cases h : I 158
  · rw [show wt (I 158) = 1 by simp [wt,h]]; grind
  rw [show wt (I 158) = 0 by simp [wt,h]]; grind
noncomputable def v30_4 (I : Test) := v30_3 I + wt (I 286)
theorem b30_4 (I : Test) : v30_4 I ≤ 4 := by
  exact Nat.add_le_add (b30_3 I) (unit_le _)
theorem p30_4_1 (I : Test) : g5057 I ↔ 1 ≤ v30_4 I := by
  simp only [g5057, p30_3_1, v30_4]
  by_cases h : I 286
  · rw [show wt (I 286) = 1 by simp [wt,h]]; grind
  rw [show wt (I 286) = 0 by simp [wt,h]]; grind
theorem p30_4_2 (I : Test) : g5056 I ↔ 2 ≤ v30_4 I := by
  simp only [g5056, g5055, p30_3_2, p30_3_1, v30_4]
  by_cases h : I 286
  · rw [show wt (I 286) = 1 by simp [wt,h]]; grind
  rw [show wt (I 286) = 0 by simp [wt,h]]; grind
theorem p30_4_3 (I : Test) : g5063 I ↔ 3 ≤ v30_4 I := by
  simp only [g5063, g5062, p30_3_3, p30_3_2, v30_4]
  by_cases h : I 286
  · rw [show wt (I 286) = 1 by simp [wt,h]]; grind
  rw [show wt (I 286) = 0 by simp [wt,h]]; grind
theorem p30_4_4 (I : Test) : g5082 I ↔ v30_4 I < 4 := by
  have bound := b30_3 I
  simp only [g5082, p30_3_3, v30_4]
  by_cases h : I 286
  · rw [show wt (I 286) = 1 by simp [wt,h]]; grind
  rw [show wt (I 286) = 0 by simp [wt,h]]; grind
noncomputable def v30_5 (I : Test) := v30_4 I + wt (I 542)
theorem b30_5 (I : Test) : v30_5 I ≤ 5 := by
  exact Nat.add_le_add (b30_4 I) (unit_le _)
theorem p30_5_1 (I : Test) : g5060 I ↔ 1 ≤ v30_5 I := by
  simp only [g5060, p30_4_1, v30_5]
  by_cases h : I 542
  · rw [show wt (I 542) = 1 by simp [wt,h]]; grind
  rw [show wt (I 542) = 0 by simp [wt,h]]; grind
theorem p30_5_2 (I : Test) : g5059 I ↔ 2 ≤ v30_5 I := by
  simp only [g5059, g5058, p30_4_2, p30_4_1, v30_5]
  by_cases h : I 542
  · rw [show wt (I 542) = 1 by simp [wt,h]]; grind
  rw [show wt (I 542) = 0 by simp [wt,h]]; grind
theorem p30_5_3 (I : Test) : g5065 I ↔ 3 ≤ v30_5 I := by
  simp only [g5065, g5064, p30_4_3, p30_4_2, v30_5]
  by_cases h : I 542
  · rw [show wt (I 542) = 1 by simp [wt,h]]; grind
  rw [show wt (I 542) = 0 by simp [wt,h]]; grind
theorem p30_5_4 (I : Test) : g5084 I ↔ 4 ≤ v30_5 I := by
  simp only [g5084, g5083, p30_4_4, p30_4_3, v30_5]
  by_cases h : I 542
  · rw [show wt (I 542) = 1 by simp [wt,h]]; grind
  rw [show wt (I 542) = 0 by simp [wt,h]]; grind
noncomputable def v30_6 (I : Test) := v30_5 I + wt (I 1054)
theorem b30_6 (I : Test) : v30_6 I ≤ 6 := by
  exact Nat.add_le_add (b30_5 I) (unit_le _)
theorem p30_6_1 (I : Test) : g5312 I ↔ 1 ≤ v30_6 I := by
  simp only [g5312, p30_5_1, v30_6]
  by_cases h : I 1054
  · rw [show wt (I 1054) = 1 by simp [wt,h]]; grind
  rw [show wt (I 1054) = 0 by simp [wt,h]]; grind
theorem p30_6_2 (I : Test) : g5311 I ↔ 2 ≤ v30_6 I := by
  simp only [g5311, g5310, p30_5_2, p30_5_1, v30_6]
  by_cases h : I 1054
  · rw [show wt (I 1054) = 1 by simp [wt,h]]; grind
  rw [show wt (I 1054) = 0 by simp [wt,h]]; grind
theorem p30_6_3 (I : Test) : g5309 I ↔ 3 ≤ v30_6 I := by
  simp only [g5309, g5308, p30_5_3, p30_5_2, v30_6]
  by_cases h : I 1054
  · rw [show wt (I 1054) = 1 by simp [wt,h]]; grind
  rw [show wt (I 1054) = 0 by simp [wt,h]]; grind
theorem p30_6_4 (I : Test) : g5307 I ↔ 4 ≤ v30_6 I := by
  simp only [g5307, g5306, p30_5_4, p30_5_3, v30_6]
  by_cases h : I 1054
  · rw [show wt (I 1054) = 1 by simp [wt,h]]; grind
  rw [show wt (I 1054) = 0 by simp [wt,h]]; grind
noncomputable def v30_7 (I : Test) := v30_6 I + wt (I 2078)
theorem b30_7 (I : Test) : v30_7 I ≤ 7 := by
  exact Nat.add_le_add (b30_6 I) (unit_le _)
theorem p30_7_1 (I : Test) : g5319 I ↔ 1 ≤ v30_7 I := by
  simp only [g5319, p30_6_1, v30_7]
  by_cases h : I 2078
  · rw [show wt (I 2078) = 1 by simp [wt,h]]; grind
  rw [show wt (I 2078) = 0 by simp [wt,h]]; grind
theorem p30_7_2 (I : Test) : g5318 I ↔ 2 ≤ v30_7 I := by
  simp only [g5318, g5317, p30_6_2, p30_6_1, v30_7]
  by_cases h : I 2078
  · rw [show wt (I 2078) = 1 by simp [wt,h]]; grind
  rw [show wt (I 2078) = 0 by simp [wt,h]]; grind
theorem p30_7_3 (I : Test) : g5316 I ↔ 3 ≤ v30_7 I := by
  simp only [g5316, g5315, p30_6_3, p30_6_2, v30_7]
  by_cases h : I 2078
  · rw [show wt (I 2078) = 1 by simp [wt,h]]; grind
  rw [show wt (I 2078) = 0 by simp [wt,h]]; grind
theorem p30_7_4 (I : Test) : g5314 I ↔ 4 ≤ v30_7 I := by
  simp only [g5314, g5313, p30_6_4, p30_6_3, v30_7]
  by_cases h : I 2078
  · rw [show wt (I 2078) = 1 by simp [wt,h]]; grind
  rw [show wt (I 2078) = 0 by simp [wt,h]]; grind
noncomputable def v30_8 (I : Test) := v30_7 I + wt (I 4126)
theorem b30_8 (I : Test) : v30_8 I ≤ 8 := by
  exact Nat.add_le_add (b30_7 I) (unit_le _)
theorem p30_8_2 (I : Test) : g5325 I ↔ 2 ≤ v30_8 I := by
  simp only [g5325, g5324, p30_7_2, p30_7_1, v30_8]
  by_cases h : I 4126
  · rw [show wt (I 4126) = 1 by simp [wt,h]]; grind
  rw [show wt (I 4126) = 0 by simp [wt,h]]; grind
theorem p30_8_3 (I : Test) : g5323 I ↔ 3 ≤ v30_8 I := by
  simp only [g5323, g5322, p30_7_3, p30_7_2, v30_8]
  by_cases h : I 4126
  · rw [show wt (I 4126) = 1 by simp [wt,h]]; grind
  rw [show wt (I 4126) = 0 by simp [wt,h]]; grind
theorem p30_8_4 (I : Test) : g5321 I ↔ 4 ≤ v30_8 I := by
  simp only [g5321, g5320, p30_7_4, p30_7_3, v30_8]
  by_cases h : I 4126
  · rw [show wt (I 4126) = 1 by simp [wt,h]]; grind
  rw [show wt (I 4126) = 0 by simp [wt,h]]; grind
noncomputable def v30_9 (I : Test) := v30_8 I + wt (I 8222)
theorem b30_9 (I : Test) : v30_9 I ≤ 9 := by
  exact Nat.add_le_add (b30_8 I) (unit_le _)
theorem p30_9_3 (I : Test) : g5330 I ↔ 3 ≤ v30_9 I := by
  simp only [g5330, g5329, p30_8_3, p30_8_2, v30_9]
  by_cases h : I 8222
  · rw [show wt (I 8222) = 1 by simp [wt,h]]; grind
  rw [show wt (I 8222) = 0 by simp [wt,h]]; grind
theorem p30_9_4 (I : Test) : g5328 I ↔ 4 ≤ v30_9 I := by
  simp only [g5328, g5327, p30_8_4, p30_8_3, v30_9]
  by_cases h : I 8222
  · rw [show wt (I 8222) = 1 by simp [wt,h]]; grind
  rw [show wt (I 8222) = 0 by simp [wt,h]]; grind
noncomputable def v30_10 (I : Test) := v30_9 I + wt (I 16414)
theorem b30_10 (I : Test) : v30_10 I ≤ 10 := by
  exact Nat.add_le_add (b30_9 I) (unit_le _)
theorem p30_10_4 (I : Test) : g5335 I ↔ 4 ≤ v30_10 I := by
  simp only [g5335, g5334, p30_9_4, p30_9_3, v30_10]
  by_cases h : I 16414
  · rw [show wt (I 16414) = 1 by simp [wt,h]]; grind
  rw [show wt (I 16414) = 0 by simp [wt,h]]; grind
theorem check30 (I : Test)
    (h : 4 ≤ tally (ob I 30) + tally (oz I 30)) : g5335 I := by
  apply (p30_10_4 I).mpr
  rw [tally_eq,tally_eq] at h
  simp only [total,Nat.add_assoc] at h
  simp only [v30_1,v30_2,v30_3,v30_4,v30_5,v30_6,v30_7,v30_8,v30_9,v30_10,Nat.add_assoc]
  exact h

end Rota.Fifteen.Repair
