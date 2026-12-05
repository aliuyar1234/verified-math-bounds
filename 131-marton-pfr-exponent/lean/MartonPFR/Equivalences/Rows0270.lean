import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows0270

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨6, #[51,11,6],
   #[0,4,5,3,2,1],
   #[39,41,48],
   #[39,23,14],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨6, #[51,11,7],
   #[4,5,0,1,3,2],
   #[15,28,44],
   #[35,19,15],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨6, #[51,15],
   #[0,1,4,5,2,3],
   #[15,51],
   #[51,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨6, #[52],
   #[2,4,5],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨6, #[53,3],
   #[0,2,4,5,1],
   #[15,17],
   #[17,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨6, #[53,3],
   #[0,5,2,4,1],
   #[15,17],
   #[17,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨6, #[53,3],
   #[2,4,5,1,0],
   #[23,24],
   #[23,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨6, #[53,12,3],
   #[0,4,5,1,3,2],
   #[39,48,9],
   #[39,23,9],
   #[[0],[0,1],[2]],
   #[[0],[0,1],[2]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨6, #[53,12,3],
   #[4,5,3,2,1,0],
   #[43,12,48],
   #[39,23,12],
   #[[0,1],[0,1,2],[1]],
   #[[0,2],[2],[0,1]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨6, #[54],
   #[1,2,4,5],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨6, #[55],
   #[0,1,2,4,5],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨6, #[55,9],
   #[1,2,4,5,3,0],
   #[47,48],
   #[47,31],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨6, #[55,12],
   #[0,1,4,5,3,2],
   #[47,48],
   #[47,31],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨6, #[55,15],
   #[0,1,2,4,5,3],
   #[31,39],
   #[39,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨6, #[56],
   #[3,4,5],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨6, #[57],
   #[0,3,4,5],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨6, #[57],
   #[3,4,5,0],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨6, #[57,3],
   #[0,3,4,5,1],
   #[15,17],
   #[17,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨6, #[57,3],
   #[3,4,5,1,0],
   #[23,24],
   #[23,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨6, #[57,4],
   #[3,4,5,0,2],
   #[15,16],
   #[16,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨6, #[57,5],
   #[0,3,5,4,2],
   #[15,17],
   #[17,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨6, #[57,5],
   #[0,4,3,5,2],
   #[15,17],
   #[17,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨6, #[57,5],
   #[3,4,5,2,0],
   #[23,24],
   #[23,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨6, #[57,5,3],
   #[3,4,5,2,1,0],
   #[39,40,48],
   #[39,23,15],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨6, #[57,7],
   #[0,3,4,5,1,2],
   #[15,49],
   #[49,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨6, #[57,7],
   #[3,4,5,1,2,0],
   #[39,56],
   #[39,31],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨6, #[58],
   #[1,3,4,5],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨6, #[58,6],
   #[3,4,5,2,1],
   #[23,24],
   #[23,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨6, #[59,5],
   #[0,1,3,5,4,2],
   #[31,33],
   #[33,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨6, #[59,5],
   #[0,4,1,3,5,2],
   #[31,33],
   #[33,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows0270
