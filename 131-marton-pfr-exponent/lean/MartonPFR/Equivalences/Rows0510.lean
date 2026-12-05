import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows0510

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨7, #[97,9,5,3],
   #[0,1,2,3,6,5],
   #[49,9,5,3],
   #[49,9,5,3],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨7, #[97,13],
   #[5,6,2,3,0],
   #[19,28],
   #[19,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨7, #[97,17,5,3],
   #[0,1,2,4,6,5],
   #[49,9,5,3],
   #[49,9,5,3],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨7, #[97,17,9,5,3],
   #[0,1,2,3,4,6,5],
   #[97,17,9,5,3],
   #[97,17,9,5,3],
   #[[0],[1],[2],[3],[4]],
   #[[0],[1],[2],[3],[4]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨7, #[97,17,15],
   #[0,1,2,3,5,6,4],
   #[49,65,15],
   #[65,49,15],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨7, #[97,25,5,3],
   #[0,1,2,6,5,4,3],
   #[25,97,5,3],
   #[97,25,5,3],
   #[[1],[0],[2],[3]],
   #[[1],[0],[2],[3]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨7, #[97,25,7],
   #[5,6,3,4,1,2,0],
   #[67,76,112],
   #[67,51,15],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨7, #[97,29,3],
   #[0,2,3,4,5,6,1],
   #[49,15,65],
   #[65,49,15],
   #[[2],[0],[1]],
   #[[1],[2],[0]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨7, #[97,31],
   #[1,2,3,4,5,6,0],
   #[112,79],
   #[79,63],
   #[[1],[0,1]],
   #[[0,1],[0]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨7, #[98],
   #[1,5,6],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨7, #[98,14],
   #[5,6,2,3,1],
   #[19,28],
   #[19,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨7, #[98,18,10,6],
   #[1,2,3,4,6,5],
   #[49,9,5,3],
   #[49,9,5,3],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨7, #[99],
   #[0,1,5,6],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨7, #[99,5],
   #[0,1,5,6,2],
   #[15,17],
   #[17,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨7, #[99,14],
   #[0,5,6,2,3,1],
   #[39,56],
   #[39,31],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨7, #[99,18,10,6],
   #[1,2,3,4,6,5,0],
   #[113,9,5,3],
   #[113,9,5,3],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨7, #[99,19,10,6],
   #[0,1,2,3,4,6,5],
   #[99,19,10,6],
   #[99,19,10,6],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨7, #[99,19,11,7],
   #[0,2,3,4,1,6,5],
   #[113,25,21,19],
   #[98,19,10,6],
   #[[0,3],[3],[1,3],[2,3]],
   #[[0,1],[1,2],[1,3],[1]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨7, #[99,19,14],
   #[0,5,6,4,2,3,1],
   #[71,73,112],
   #[71,55,14],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨7, #[99,19,15],
   #[5,6,2,3,0,1,4],
   #[51,112,60],
   #[67,51,15],
   #[[0,1],[0],[0,2]],
   #[[1],[0,1],[1,2]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨7, #[99,21,13],
   #[0,1,5,6,2,4,3],
   #[15,49,81],
   #[81,49,15],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨7, #[99,27,7],
   #[0,1,5,6,3,4,2],
   #[15,51,67],
   #[67,51,15],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨7, #[100,12],
   #[5,6,3,2],
   #[11,12],
   #[11,7],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨7, #[100,20,12],
   #[2,3,4,6,5],
   #[25,5,3],
   #[25,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨7, #[101,3],
   #[2,5,6,1,0],
   #[23,24],
   #[23,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨7, #[101,20,12,3],
   #[0,1,2,3,4,6,5],
   #[101,20,12,3],
   #[101,20,12,3],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨7, #[101,20,12,3],
   #[2,3,4,0,1,6,5],
   #[105,5,3,24],
   #[105,24,5,3],
   #[[0],[3],[1],[2]],
   #[[0],[2],[3],[1]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨7, #[102],
   #[1,2,5,6],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨7, #[102,22,14],
   #[5,6,1,2,4,3],
   #[15,28,44],
   #[35,19,15],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨7, #[103],
   #[0,1,2,5,6],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows0510
