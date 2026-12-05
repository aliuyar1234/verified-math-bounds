import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows0210

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨6, #[36,20,15],
   #[0,1,3,5,4,2],
   #[40,48,39],
   #[39,23,15],
   #[[2],[1,2],[0,2]],
   #[[0,2],[0,1],[0]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨6, #[36,23,15],
   #[0,1,5,2,4,3],
   #[12,27,43],
   #[39,23,12],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨6, #[36,28],
   #[3,4,5,2],
   #[12,11],
   #[11,7],
   #[[1],[0,1]],
   #[[0,1],[0]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨6, #[38],
   #[1,2,5],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨6, #[38,22,14],
   #[3,4,5,2,1],
   #[28,26,25],
   #[25,5,3],
   #[[2],[0,2],[1,2]],
   #[[0,1],[0,2],[0]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨6, #[39],
   #[0,1,2,5],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨6, #[39,12],
   #[0,1,5,3,2],
   #[23,24],
   #[23,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨6, #[39,15],
   #[0,1,2,5,3],
   #[15,23],
   #[23,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨6, #[39,20,12],
   #[0,1,5,4,3,2],
   #[39,40,48],
   #[39,23,15],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨6, #[39,22,14],
   #[0,5,1,2,4,3],
   #[15,28,44],
   #[35,19,15],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨6, #[39,23],
   #[0,1,2,5,4],
   #[15,23],
   #[23,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨6, #[39,23,15],
   #[0,1,2,5,4,3],
   #[15,23,39],
   #[39,23,15],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨6, #[39,30],
   #[0,5,3,4,1,2],
   #[51,60],
   #[51,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨6, #[39,31],
   #[0,1,2,3,4,5],
   #[39,31],
   #[39,31],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨6, #[40],
   #[3,5],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨6, #[40,24],
   #[3,4,5],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨6, #[40,24],
   #[3,5,4],
   #[3,5],
   #[5,3],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨6, #[40,24],
   #[4,3,5],
   #[6,3],
   #[5,3],
   #[[0,1],[1]],
   #[[0,1],[1]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨6, #[40,27,5],
   #[1,4,5,3,2,0],
   #[12,43,48],
   #[39,23,12],
   #[[0,1],[0,1,2],[0]],
   #[[2],[0,2],[0,1]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨6, #[40,27,5],
   #[4,1,2,0,5,3],
   #[48,43,12],
   #[39,23,12],
   #[[1,2],[0,1,2],[2]],
   #[[0,1],[0,2],[2]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨6, #[41,3],
   #[0,3,5,1],
   #[7,9],
   #[9,7],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨6, #[41,3],
   #[3,5,1,0],
   #[11,12],
   #[11,7],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨6, #[41,24],
   #[0,5,4,3],
   #[11,12],
   #[11,7],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨6, #[41,24,3],
   #[3,4,0,1,5],
   #[21,3,12],
   #[21,12,3],
   #[[0],[2],[1]],
   #[[0],[2],[1]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨6, #[43],
   #[0,1,3,5],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨6, #[43,5],
   #[0,1,3,5,2],
   #[15,17],
   #[17,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨6, #[43,5],
   #[0,2,1,3,5],
   #[29,3],
   #[29,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨6, #[43,7],
   #[3,5,0,1,2],
   #[15,28],
   #[19,15],
   #[[0,1],[0]],
   #[[1],[0,1]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨6, #[43,17,6],
   #[0,3,5,4,2,1],
   #[39,9,48],
   #[39,23,9],
   #[[0],[0,2],[1]],
   #[[0],[2],[0,1]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨6, #[43,24],
   #[0,1,5,4,3],
   #[23,24],
   #[23,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows0210
