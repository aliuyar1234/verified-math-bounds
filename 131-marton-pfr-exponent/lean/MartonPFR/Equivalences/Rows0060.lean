import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows0060

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨5, #[17,9,5],
   #[0,2,3,4],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨5, #[17,9,5,3],
   #[0,1,2,3,4],
   #[17,9,5,3],
   #[17,9,5,3],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨5, #[17,9,5,3],
   #[0,2,4,1,3],
   #[5,17,3,9],
   #[17,9,5,3],
   #[[1],[3],[0],[2]],
   #[[2],[0],[3],[1]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨5, #[17,9,5,3],
   #[1,3,0,2,4],
   #[20,6,12,5],
   #[17,9,5,3],
   #[[0,3],[2,3],[3],[1,3]],
   #[[0,2],[2,3],[1,2],[2]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨5, #[17,9,7],
   #[0,3,4,2,1],
   #[5,3,25],
   #[25,5,3],
   #[[2],[0],[1]],
   #[[1],[2],[0]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨5, #[17,13],
   #[2,3,4,0],
   #[12,11],
   #[11,7],
   #[[1],[0,1]],
   #[[0,1],[0]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨5, #[17,13,3],
   #[0,1,4,3,2],
   #[5,25,3],
   #[25,5,3],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨5, #[17,15],
   #[1,2,3,4,0],
   #[24,23],
   #[23,15],
   #[[1],[0,1]],
   #[[0,1],[0]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨5, #[18],
   #[1,4],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨5, #[18],
   #[4,1],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨5, #[18,6],
   #[1,2,4],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨5, #[18,10],
   #[1,3,4],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨5, #[18,10,6],
   #[1,2,3,4],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨5, #[18,10,6],
   #[1,3,2,4],
   #[9,3,5],
   #[9,5,3],
   #[[0],[2],[1]],
   #[[0],[2],[1]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨5, #[18,10,6],
   #[2,4,1,3],
   #[6,12,5],
   #[9,5,3],
   #[[1,2],[2],[0,2]],
   #[[1,2],[0,1],[1]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨5, #[19],
   #[0,1,4],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨5, #[19,6],
   #[0,4,2,1],
   #[11,12],
   #[11,7],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨5, #[19,7],
   #[0,1,4,2],
   #[7,11],
   #[11,7],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨5, #[19,10],
   #[0,4,3,1],
   #[11,12],
   #[11,7],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨5, #[19,10,6],
   #[0,1,2,3,4],
   #[19,10,6],
   #[19,10,6],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨5, #[19,10,6],
   #[0,1,3,2,4],
   #[19,6,10],
   #[19,10,6],
   #[[0],[2],[1]],
   #[[0],[2],[1]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨5, #[19,10,6],
   #[0,2,1,3,4],
   #[21,12,6],
   #[19,10,6],
   #[[0,2],[1,2],[2]],
   #[[0,2],[1,2],[2]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨5, #[19,10,7],
   #[0,1,3,2,4],
   #[19,6,11],
   #[19,11,6],
   #[[0],[2],[1]],
   #[[0],[2],[1]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨5, #[19,10,7],
   #[0,2,4,1,3],
   #[13,24,11],
   #[19,11,6],
   #[[1,2],[2],[0,2]],
   #[[1,2],[0,1],[1]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨5, #[19,11],
   #[0,1,4,3],
   #[7,11],
   #[11,7],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨5, #[19,11,6],
   #[0,3,4,1,2],
   #[13,11,24],
   #[19,11,6],
   #[[1,2],[1],[0,1]],
   #[[1,2],[1],[0,1]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨5, #[19,11,6],
   #[0,4,3,2,1],
   #[19,21,24],
   #[19,11,6],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨5, #[19,11,7],
   #[0,2,3,4,1],
   #[25,21,19],
   #[19,10,6],
   #[[2],[0,2],[1,2]],
   #[[0,1],[0,2],[0]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨5, #[19,11,7],
   #[0,2,4,3,1],
   #[21,25,19],
   #[19,10,6],
   #[[2],[1,2],[0,2]],
   #[[0,2],[0,1],[0]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨5, #[19,11,7],
   #[0,3,2,4,1],
   #[25,19,21],
   #[19,10,6],
   #[[1],[0,1],[1,2]],
   #[[0,1],[0],[0,2]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows0060
