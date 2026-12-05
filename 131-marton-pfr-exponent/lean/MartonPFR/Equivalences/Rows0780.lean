import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows0780

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨8, #[160,96],
   #[6,5,7],
   #[6,3],
   #[5,3],
   #[[0,1],[1]],
   #[[0,1],[1]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨8, #[161,9],
   #[0,5,7,3],
   #[7,9],
   #[9,7],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨8, #[161,11],
   #[0,5,7,1,3],
   #[7,25],
   #[25,7],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨8, #[161,96],
   #[0,7,6,5],
   #[11,12],
   #[11,7],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨8, #[161,126],
   #[0,7,1,2,3,4,6,5],
   #[131,252],
   #[131,127],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨8, #[162,14],
   #[5,7,2,3,1],
   #[19,28],
   #[19,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨8, #[162,97,6],
   #[0,6,7,5,2,1],
   #[44,11,48],
   #[39,23,11],
   #[[0,1],[0,1,2],[1]],
   #[[0,2],[2],[0,1]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨8, #[162,97,18,10,6],
   #[0,1,2,3,4,5,6,7],
   #[162,97,18,10,6],
   #[162,97,18,10,6],
   #[[0],[1],[2],[3],[4]],
   #[[0],[1],[2],[3],[4]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨8, #[163,14],
   #[0,5,7,2,3,1],
   #[39,56],
   #[39,31],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨8, #[163,97,18,10,6],
   #[0,1,2,3,4,6,5,7],
   #[195,97,18,10,6],
   #[162,97,18,10,6],
   #[[0,1],[1],[2],[3],[4]],
   #[[0,1],[1],[2],[3],[4]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨8, #[165],
   #[0,2,5,7],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨8, #[165],
   #[5,7,0,2],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨8, #[165,21,15],
   #[0,2,4,5,7,1,3],
   #[27,7,99],
   #[99,27,7],
   #[[2],[0],[1]],
   #[[1],[2],[0]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨8, #[165,21,15],
   #[5,7,1,3,0,2,4],
   #[51,112,60],
   #[67,51,15],
   #[[0,1],[0],[0,2]],
   #[[1],[0,1],[1,2]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨8, #[165,85,15],
   #[4,6,0,2,5,7,1,3],
   #[60,15,204],
   #[195,51,15],
   #[[1,2],[0,1],[1]],
   #[[1,2],[2],[0,2]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨8, #[165,85,15],
   #[5,7,1,3,4,6,0,2],
   #[195,240,204],
   #[195,51,15],
   #[[0],[0,1],[0,2]],
   #[[0],[0,1],[0,2]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨8, #[168],
   #[3,5,7],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨8, #[170],
   #[1,3,5,7],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨8, #[171],
   #[0,1,3,5,7],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨8, #[172],
   #[2,3,5,7],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨8, #[173],
   #[0,2,3,5,7],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨8, #[176],
   #[4,5,7],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨8, #[176,112],
   #[4,5,7,6],
   #[7,11],
   #[11,7],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨8, #[176,113],
   #[0,6,4,5,7],
   #[28,15],
   #[19,15],
   #[[0,1],[1]],
   #[[0,1],[1]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨8, #[177,3],
   #[4,5,7,1,0],
   #[23,24],
   #[23,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨8, #[177,5,3],
   #[4,5,7,2,1,0],
   #[39,40,48],
   #[39,23,15],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨8, #[177,9,5,3],
   #[0,1,2,3,7,5,4],
   #[113,9,5,3],
   #[113,9,5,3],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨8, #[177,13,3],
   #[4,5,7,2,3,1,0],
   #[71,88,96],
   #[71,39,31],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨8, #[177,96,3],
   #[4,7,6,5,1,0],
   #[43,12,48],
   #[39,23,12],
   #[[0,1],[0,1,2],[1]],
   #[[0,2],[2],[0,1]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨8, #[177,96,5,3],
   #[0,1,2,5,6,7,4],
   #[105,24,5,3],
   #[105,24,5,3],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows0780
