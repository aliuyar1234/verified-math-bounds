import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows0120

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨5, #[26,6],
   #[3,4,2,1],
   #[11,12],
   #[11,7],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨5, #[27],
   #[0,1,3,4],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨5, #[27],
   #[0,4,1,3],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨5, #[27],
   #[1,3,0,4],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨5, #[27,5],
   #[0,1,3,4,2],
   #[15,17],
   #[17,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨5, #[27,6],
   #[0,3,4,2,1],
   #[23,24],
   #[23,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨5, #[27,7],
   #[0,1,3,4,2],
   #[15,19],
   #[19,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨5, #[28],
   #[2,3,4],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨5, #[28],
   #[2,4,3],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨5, #[28],
   #[3,2,4],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨5, #[29],
   #[0,2,3,4],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨5, #[29],
   #[0,2,4,3],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨5, #[29],
   #[3,0,2,4],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨5, #[29,3],
   #[0,2,3,4,1],
   #[15,17],
   #[17,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨5, #[29,3],
   #[2,3,4,1,0],
   #[23,24],
   #[23,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨5, #[30],
   #[1,2,3,4],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨5, #[30],
   #[1,3,2,4],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨5, #[30],
   #[2,4,1,3],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨5, #[30,1],
   #[1,2,3,4,0],
   #[15,16],
   #[16,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨5, #[31],
   #[0,1,2,3,4],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨5, #[31],
   #[0,2,4,1,3],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨5, #[31],
   #[1,3,0,2,4],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨6, #[33,3],
   #[0,1,5],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨6, #[33,5],
   #[0,2,5],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨6, #[33,7],
   #[1,2,5,0],
   #[12,11],
   #[11,7],
   #[[1],[0,1]],
   #[[0,1],[0]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨6, #[33,9,3],
   #[0,1,3,5],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨6, #[33,9,5],
   #[0,2,3,5],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨6, #[33,9,5],
   #[3,5,0,2],
   #[6,5,12],
   #[9,5,3],
   #[[1,2],[1],[0,1]],
   #[[1,2],[1],[0,1]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨6, #[33,9,5,3],
   #[0,1,2,3,5],
   #[17,9,5,3],
   #[17,9,5,3],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨6, #[33,15],
   #[1,2,3,5,0],
   #[24,23],
   #[23,15],
   #[[1],[0,1]],
   #[[0,1],[0]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows0120
