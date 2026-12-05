import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows0150

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨6, #[33,17],
   #[0,4,5],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨6, #[33,17,3],
   #[0,1,4,5],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨6, #[33,17,5],
   #[0,2,4,5],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨6, #[33,17,5,3],
   #[0,1,2,4,5],
   #[17,9,5,3],
   #[17,9,5,3],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨6, #[33,17,9],
   #[0,3,4,5],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨6, #[33,17,9,5],
   #[0,2,3,4,5],
   #[17,9,5,3],
   #[17,9,5,3],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨6, #[33,17,9,5],
   #[0,2,4,3,5],
   #[17,5,9,3],
   #[17,9,5,3],
   #[[0],[2],[1],[3]],
   #[[0],[2],[1],[3]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨6, #[33,17,9,5],
   #[3,5,0,2,4],
   #[6,20,5,12],
   #[17,9,5,3],
   #[[1,2],[2,3],[2],[0,2]],
   #[[2,3],[0,2],[2],[1,2]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨6, #[33,17,9,5,3],
   #[0,1,2,3,4,5],
   #[33,17,9,5,3],
   #[33,17,9,5,3],
   #[[0],[1],[2],[3],[4]],
   #[[0],[1],[2],[3],[4]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨6, #[33,17,9,5,3],
   #[0,2,4,1,3,5],
   #[33,5,17,3,9],
   #[33,17,9,5,3],
   #[[0],[2],[4],[1],[3]],
   #[[0],[3],[1],[4],[2]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨6, #[33,17,9,5,3],
   #[1,3,5,0,2,4],
   #[12,40,10,24,9],
   #[33,17,9,5,3],
   #[[1,4],[3,4],[4],[0,4],[2,4]],
   #[[2,3],[0,2],[2,4],[1,2],[2]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨6, #[33,17,9,7],
   #[0,3,4,5,2,1],
   #[9,5,3,49],
   #[49,9,5,3],
   #[[3],[0],[1],[2]],
   #[[1],[2],[3],[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨6, #[33,17,13],
   #[0,4,5,3,2],
   #[5,3,25],
   #[25,5,3],
   #[[2],[0],[1]],
   #[[1],[2],[0]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨6, #[33,17,13,3],
   #[0,1,4,5,3,2],
   #[9,5,49,3],
   #[49,9,5,3],
   #[[2],[0],[1],[3]],
   #[[1],[2],[0],[3]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨6, #[33,17,15],
   #[1,2,3,5,4,0],
   #[40,48,39],
   #[39,23,15],
   #[[2],[1,2],[0,2]],
   #[[0,2],[0,1],[0]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨6, #[33,21,3],
   #[0,1,5,4,2],
   #[5,25,3],
   #[25,5,3],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨6, #[33,25],
   #[0,3,4,5],
   #[9,7],
   #[9,7],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨6, #[33,25],
   #[3,4,5,0],
   #[12,11],
   #[11,7],
   #[[1],[0,1]],
   #[[0,1],[0]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨6, #[33,25,5],
   #[0,2,5,4,3],
   #[5,25,3],
   #[25,5,3],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨6, #[33,25,5,3],
   #[0,1,2,5,4,3],
   #[9,49,5,3],
   #[49,9,5,3],
   #[[1],[0],[2],[3]],
   #[[1],[0],[2],[3]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨6, #[33,25,7],
   #[3,4,1,2,5,0],
   #[48,35,44],
   #[35,19,15],
   #[[1],[0,1],[1,2]],
   #[[0,1],[0],[0,2]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨6, #[33,27,6],
   #[0,3,4,5,2,1],
   #[9,39,48],
   #[39,23,9],
   #[[1],[1,2],[0]],
   #[[2],[0],[0,1]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨6, #[33,29,3],
   #[2,3,4,5,1,0],
   #[40,39,48],
   #[39,23,15],
   #[[1],[1,2],[0,1]],
   #[[0,2],[0],[0,1]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨6, #[33,31],
   #[0,1,2,3,4,5],
   #[33,31],
   #[33,31],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨6, #[34,6],
   #[1,2,5],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨6, #[34,10],
   #[1,3,5],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨6, #[34,10,7],
   #[0,1,3,5,2],
   #[10,6,19],
   #[19,10,6],
   #[[2],[0],[1]],
   #[[1],[2],[0]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨6, #[34,10,7],
   #[0,2,1,3,5],
   #[20,12,7],
   #[19,11,7],
   #[[0,2],[1,2],[2]],
   #[[0,2],[1,2],[2]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨6, #[34,18,10],
   #[1,3,4,5],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨6, #[34,18,10,6],
   #[1,2,3,4,5],
   #[17,9,5,3],
   #[17,9,5,3],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows0150
