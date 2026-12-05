import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows0840

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨8, #[195,10,6],
   #[0,6,7,3,2,1],
   #[39,40,48],
   #[39,23,15],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨8, #[195,18,10,6],
   #[1,2,3,4,7,6,0],
   #[113,9,5,3],
   #[113,9,5,3],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨8, #[195,19],
   #[0,1,6,7,4],
   #[15,19],
   #[19,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨8, #[195,19,11,6],
   #[0,3,4,1,2,7,6],
   #[105,13,11,24],
   #[98,19,11,6],
   #[[0,2],[2,3],[2],[1,2]],
   #[[0,2],[2,3],[2],[1,2]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨8, #[195,21,13],
   #[0,1,6,7,2,4,3],
   #[15,49,81],
   #[81,49,15],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨8, #[195,27],
   #[0,1,6,7,3,4],
   #[15,51],
   #[51,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨8, #[195,34,18,10,6],
   #[0,1,2,3,4,5,7,6],
   #[195,34,18,10,6],
   #[195,34,18,10,6],
   #[[0],[1],[2],[3],[4]],
   #[[0],[1],[2],[3],[4]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨8, #[195,51,14],
   #[0,6,7,4,5,2,3,1],
   #[135,153,224],
   #[135,103,30],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨8, #[196,20,12],
   #[2,3,4,7,6],
   #[25,5,3],
   #[25,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨8, #[197,3],
   #[0,2,6,7,1],
   #[15,17],
   #[17,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨8, #[197,3],
   #[2,6,7,1,0],
   #[23,24],
   #[23,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨8, #[197,28,3],
   #[0,6,7,1,3,4,2],
   #[71,112,9],
   #[71,55,9],
   #[[0],[0,1],[2]],
   #[[0],[0,1],[2]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨8, #[197,33,20,12,3],
   #[0,1,5,2,3,4,7,6],
   #[201,5,40,24,3],
   #[201,40,24,5,3],
   #[[0],[2],[3],[1],[4]],
   #[[0],[3],[1],[2],[4]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨8, #[197,36,20,12,3],
   #[0,1,2,3,4,5,7,6],
   #[197,36,20,12,3],
   #[197,36,20,12,3],
   #[[0],[1],[2],[3],[4]],
   #[[0],[1],[2],[3],[4]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨8, #[197,57,3],
   #[2,6,7,3,4,5,1,0],
   #[135,184,192],
   #[135,71,63],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨8, #[199],
   #[0,1,2,6,7],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨8, #[199,39,30],
   #[0,3,4,1,2,6,7,5],
   #[121,153,30],
   #[135,103,30],
   #[[1,2],[0,2],[2]],
   #[[1,2],[0,2],[2]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨8, #[200],
   #[3,6,7],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨8, #[200,40],
   #[6,7,5,3],
   #[11,12],
   #[11,7],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨8, #[200,40,24],
   #[3,4,5,7,6],
   #[25,5,3],
   #[25,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨8, #[201,5,3],
   #[3,6,7,2,1,0],
   #[39,40,48],
   #[39,23,15],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨8, #[201,40,24],
   #[0,6,7,5,4,3],
   #[39,40,48],
   #[39,23,15],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨8, #[201,40,24,5,3],
   #[3,4,5,0,1,2,7,6],
   #[201,5,3,40,24],
   #[201,40,24,5,3],
   #[[0],[3],[4],[1],[2]],
   #[[0],[3],[4],[1],[2]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨8, #[201,41,24],
   #[0,6,7,5,4,3],
   #[39,41,48],
   #[39,23,14],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨8, #[203,41,24,6],
   #[0,6,7,5,4,3,2,1],
   #[167,41,48,192],
   #[142,78,41,25],
   #[[0,1],[0,1,3],[1],[1,2]],
   #[[0,2],[2],[2,3],[0,1]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨8, #[206,47],
   #[0,5,1,2,3,6,7],
   #[124,31],
   #[99,31],
   #[[0,1],[1]],
   #[[0,1],[1]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨8, #[206,47,30],
   #[0,5,1,2,3,6,7,4],
   #[124,31,156],
   #[131,99,31],
   #[[1,2],[0,1],[1]],
   #[[1,2],[2],[0,2]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨8, #[207,35,19],
   #[0,1,2,3,6,7,5,4],
   #[63,67,131],
   #[131,67,63],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨8, #[208],
   #[4,6,7],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨8, #[208,48],
   #[6,7,5,4],
   #[11,12],
   #[11,7],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows0840
