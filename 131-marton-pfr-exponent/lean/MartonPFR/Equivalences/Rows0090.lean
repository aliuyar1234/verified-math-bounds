import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows0090

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨5, #[19,11,7],
   #[2,3,4,1,0],
   #[28,26,25],
   #[25,5,3],
   #[[2],[0,2],[1,2]],
   #[[0,1],[0,2],[0]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨5, #[19,13],
   #[0,1,4,3,2],
   #[7,25],
   #[25,7],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨5, #[19,13],
   #[0,4,1,2,3],
   #[7,25],
   #[25,7],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨5, #[19,14],
   #[0,4,2,3,1],
   #[19,28],
   #[19,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨5, #[19,15],
   #[0,1,2,3,4],
   #[19,15],
   #[19,15],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨5, #[19,15],
   #[2,3,0,1,4],
   #[28,15],
   #[19,15],
   #[[0,1],[1]],
   #[[0,1],[1]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨5, #[20],
   #[2,4],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨5, #[20,12],
   #[2,3,4],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨5, #[20,15],
   #[0,1,3,4,2],
   #[24,23],
   #[23,15],
   #[[1],[0,1]],
   #[[0,1],[0]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨5, #[21],
   #[0,2,4],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨5, #[21,3],
   #[2,4,1,0],
   #[11,12],
   #[11,7],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨5, #[22],
   #[1,2,4],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨5, #[22],
   #[2,4,1],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨5, #[22,14],
   #[1,2,4,3],
   #[7,11],
   #[11,7],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨5, #[23],
   #[0,1,2,4],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨5, #[23],
   #[0,2,4,1],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨5, #[23],
   #[1,0,2,4],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨5, #[23,15],
   #[0,1,2,4,3],
   #[15,23],
   #[23,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨5, #[24],
   #[3,4],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨5, #[24,5],
   #[3,4,2,0],
   #[3,12],
   #[12,3],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨5, #[24,6],
   #[3,4,1,2],
   #[3,12],
   #[12,3],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨5, #[24,6,1],
   #[0,3,4,1,2],
   #[6,24,1],
   #[24,6,1],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨5, #[25],
   #[0,3,4],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨5, #[25,3],
   #[0,3,4,1],
   #[7,9],
   #[9,7],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨5, #[25,3],
   #[3,4,1,0],
   #[11,12],
   #[11,7],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨5, #[25,5],
   #[3,4,2,0],
   #[11,12],
   #[11,7],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨5, #[25,5,3],
   #[0,1,2,4,3],
   #[25,5,3],
   #[25,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨5, #[25,7],
   #[3,4,1,2,0],
   #[19,28],
   #[19,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨5, #[26],
   #[1,3,4],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨5, #[26],
   #[4,1,3],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows0090
