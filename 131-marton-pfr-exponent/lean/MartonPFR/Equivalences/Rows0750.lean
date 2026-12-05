import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows0750

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨8, #[152,88,56],
   #[5,6,7,4,3],
   #[28,26,25],
   #[25,5,3],
   #[[2],[0,2],[1,2]],
   #[[0,1],[0,2],[0]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨8, #[152,88,57],
   #[0,5,3,4,7,6],
   #[28,44,15],
   #[35,19,15],
   #[[1,2],[0,2],[2]],
   #[[1,2],[0,2],[2]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨8, #[152,94,57],
   #[0,5,1,2,6,3,4,7],
   #[224,124,99],
   #[131,99,31],
   #[[0,2],[2],[1,2]],
   #[[0,1],[1,2],[1]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨8, #[153,3],
   #[3,4,7,1,0],
   #[23,24],
   #[23,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨8, #[153,5,3],
   #[3,4,7,2,1,0],
   #[39,40,48],
   #[39,23,15],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨8, #[153,48,3],
   #[3,7,5,4,1,0],
   #[43,12,48],
   #[39,23,12],
   #[[0,1],[0,1,2],[1]],
   #[[0,2],[2],[0,1]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨8, #[153,48,5,3],
   #[0,1,2,4,5,7,3],
   #[105,24,5,3],
   #[105,24,5,3],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨8, #[153,80,48,3],
   #[4,5,6,0,1,7,3],
   #[105,5,3,24],
   #[105,24,5,3],
   #[[0],[3],[1],[2]],
   #[[0],[2],[3],[1]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨8, #[153,80,48,5,3],
   #[4,5,6,0,1,2,7,3],
   #[201,5,3,40,24],
   #[201,40,24,5,3],
   #[[0],[3],[4],[1],[2]],
   #[[0],[3],[4],[1],[2]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨8, #[153,89,57],
   #[0,3,4,7,6,5],
   #[15,23,39],
   #[39,23,15],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨8, #[153,89,57,5,3],
   #[5,6,7,0,1,2,4,3],
   #[204,202,201,40,24],
   #[201,40,24,5,3],
   #[[2],[3],[4],[0,2],[1,2]],
   #[[0,3],[0,4],[0],[1],[2]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨8, #[153,112,7],
   #[3,7,5,6,4,1,2,0],
   #[147,28,224],
   #[143,111,28],
   #[[0,1],[0,1,2],[1]],
   #[[0,2],[2],[0,1]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨8, #[154,90,58],
   #[1,3,4,7,6,5],
   #[15,23,39],
   #[39,23,15],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨8, #[155,91,58,6],
   #[0,3,4,5,7,6,2,1],
   #[151,167,142,192],
   #[142,78,41,25],
   #[[2],[2,3],[1,2],[0,2]],
   #[[0,3],[0,2],[0],[0,1]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨8, #[155,91,59,5],
   #[0,1,3,4,2,7,6,5],
   #[47,79,143,17],
   #[143,79,47,17],
   #[[2],[1],[0],[3]],
   #[[2],[1],[0],[3]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨8, #[156,92,60],
   #[2,3,4,7,6,5],
   #[15,23,39],
   #[39,23,15],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨8, #[157,88,56,3],
   #[2,7,3,4,1,0,6,5],
   #[47,76,140,48],
   #[140,76,47,31],
   #[[2],[1],[0],[0,3]],
   #[[2],[1],[0],[2,3]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨8, #[158,71],
   #[0,6,3,4,7,1,2],
   #[124,99],
   #[99,31],
   #[[1],[0,1]],
   #[[0,1],[0]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨8, #[158,71,38],
   #[0,6,3,4,7,1,2,5],
   #[124,99,224],
   #[131,99,31],
   #[[1,2],[1],[0,1]],
   #[[1,2],[1],[0,1]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨8, #[158,94,62],
   #[1,2,3,4,7,6,5],
   #[31,47,79],
   #[79,47,31],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨8, #[158,94,63],
   #[0,5,1,2,3,4,7,6],
   #[124,188,63],
   #[131,67,63],
   #[[1,2],[0,2],[2]],
   #[[1,2],[0,2],[2]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨8, #[159],
   #[0,1,2,3,4,7],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨8, #[159,81,48],
   #[0,1,2,3,7,6,5,4],
   #[159,161,192],
   #[159,95,62],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨8, #[159,94,62],
   #[0,7,1,2,3,4,6,5],
   #[63,124,188],
   #[131,67,63],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨8, #[159,95,33],
   #[0,1,2,3,4,5,7,6],
   #[95,159,33],
   #[159,95,33],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨8, #[159,95,63],
   #[0,1,2,3,4,7,6,5],
   #[63,95,159],
   #[159,95,63],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨8, #[159,127],
   #[0,1,2,3,4,5,6,7],
   #[159,127],
   #[159,127],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨8, #[160],
   #[5,7],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨8, #[160,96],
   #[5,6,7],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨8, #[160,96],
   #[5,7,6],
   #[3,5],
   #[5,3],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows0750
