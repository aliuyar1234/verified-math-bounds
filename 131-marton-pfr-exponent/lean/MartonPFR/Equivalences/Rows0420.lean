import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows0420

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨7, #[71,23,9],
   #[0,1,2,3,6,4],
   #[23,39,9],
   #[39,23,9],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨7, #[71,38],
   #[0,6,1,2,5],
   #[15,28],
   #[19,15],
   #[[0,1],[0]],
   #[[1],[0,1]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨7, #[71,38,30],
   #[0,6,3,4,1,2,5],
   #[51,112,60],
   #[67,51,15],
   #[[0,1],[0],[0,2]],
   #[[1],[0,1],[1,2]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨7, #[71,39],
   #[0,1,2,6,5],
   #[15,23],
   #[23,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨7, #[71,39,14],
   #[0,1,2,3,6,5],
   #[23,39,14],
   #[39,23,14],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨7, #[71,39,20,12],
   #[2,3,4,5,6,1,0],
   #[113,105,5,3],
   #[105,24,5,3],
   #[[1],[0,1],[2],[3]],
   #[[0,1],[0],[2],[3]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨7, #[71,39,23,9],
   #[0,3,4,5,6,2,1],
   #[113,105,101,3],
   #[101,20,12,3],
   #[[2],[0,2],[1,2],[3]],
   #[[0,1],[0,2],[0],[3]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨7, #[71,39,23,15],
   #[0,3,4,5,6,2,1],
   #[113,105,101,99],
   #[99,18,10,6],
   #[[3],[0,3],[1,3],[2,3]],
   #[[0,1],[0,2],[0,3],[0]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨7, #[71,39,31],
   #[0,1,2,3,4,6,5],
   #[39,71,31],
   #[71,39,31],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨7, #[71,54],
   #[0,6,4,5,1,2],
   #[51,60],
   #[51,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨7, #[71,55,9],
   #[0,1,2,3,4,5,6],
   #[71,55,9],
   #[71,55,9],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨7, #[71,62],
   #[0,6,3,4,5,1,2],
   #[99,124],
   #[99,31],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨7, #[71,63],
   #[3,4,5,0,1,2,6],
   #[120,63],
   #[71,63],
   #[[0,1],[1]],
   #[[0,1],[1]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨7, #[72],
   #[3,6],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨7, #[72,40,24],
   #[3,4,5,6],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨7, #[73,41,25],
   #[0,4,5,6,3],
   #[25,21,19],
   #[19,10,6],
   #[[2],[0,2],[1,2]],
   #[[0,1],[0,2],[0]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨7, #[73,41,30],
   #[0,1,2,4,3,6,5],
   #[49,81,30],
   #[79,47,30],
   #[[1,2],[0,2],[2]],
   #[[1,2],[0,2],[2]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨7, #[73,41,31],
   #[0,3,1,2,4,6,5],
   #[35,67,31],
   #[67,35,31],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨7, #[73,56],
   #[0,6,4,5,3],
   #[19,28],
   #[19,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨7, #[76],
   #[2,3,6],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨7, #[76,31],
   #[0,1,4,2,3,6],
   #[56,31],
   #[39,31],
   #[[0,1],[1]],
   #[[0,1],[1]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨7, #[76,44],
   #[2,3,6,5],
   #[7,11],
   #[11,7],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨7, #[76,44,28],
   #[4,5,6,3,2],
   #[28,26,25],
   #[25,5,3],
   #[[2],[0,2],[1,2]],
   #[[0,1],[0,2],[0]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨7, #[76,47],
   #[0,1,5,2,3,6],
   #[56,31],
   #[39,31],
   #[[0,1],[1]],
   #[[0,1],[1]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨7, #[76,47,28],
   #[0,1,5,2,3,6,4],
   #[56,31,88],
   #[71,39,31],
   #[[1,2],[0,1],[1]],
   #[[1,2],[2],[0,2]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨7, #[77,3],
   #[2,3,6,1,0],
   #[23,24],
   #[23,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨7, #[77,35,18],
   #[0,2,3,6,5,4,1],
   #[15,81,96],
   #[81,49,15],
   #[[1],[1,2],[0]],
   #[[2],[0],[0,1]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨7, #[77,40,24,3],
   #[3,4,5,0,1,6,2],
   #[105,5,3,24],
   #[105,24,5,3],
   #[[0],[3],[1],[2]],
   #[[0],[2],[3],[1]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨7, #[77,45,29],
   #[0,2,3,6,5,4],
   #[15,23,39],
   #[39,23,15],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨7, #[77,45,29,3],
   #[4,5,6,0,1,3,2],
   #[108,106,105,24],
   #[105,24,5,3],
   #[[2],[3],[0,2],[1,2]],
   #[[0,2],[0,3],[0],[1]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows0420
