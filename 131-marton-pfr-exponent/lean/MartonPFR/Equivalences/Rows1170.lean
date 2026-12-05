import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows1170

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨9, #[462,30],
   #[6,7,8,1,2,3,4],
   #[63,120],
   #[71,63],
   #[[0,1],[0]],
   #[[1],[0,1]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨9, #[463,47,30],
   #[0,6,7,8,5,1,2,3,4],
   #[239,241,480],
   #[271,239,30],
   #[[0,2],[0],[0,1]],
   #[[1],[1,2],[0,1]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨9, #[465,47],
   #[0,4,6,7,8,1,2,3,5],
   #[31,481],
   #[481,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨9, #[465,48,3],
   #[0,6,7,8,1,5,4],
   #[79,96,17],
   #[79,47,17],
   #[[0],[0,1],[2]],
   #[[0],[0,1],[2]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨9, #[479,63],
   #[0,1,2,3,4,6,7,8,5],
   #[255,287],
   #[287,255],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨9, #[480],
   #[5,6,7,8],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨9, #[480,30],
   #[5,6,7,8,1,2,3,4],
   #[15,240],
   #[240,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨9, #[480,30,1],
   #[5,6,7,8,1,2,3,4,0],
   #[15,240,256],
   #[256,240,15],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨9, #[481],
   #[0,5,6,7,8],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨9, #[481,3],
   #[0,5,6,7,8,1],
   #[31,33],
   #[33,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨9, #[481,9],
   #[0,5,7,6,8,3],
   #[31,33],
   #[33,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨9, #[481,9],
   #[0,6,8,5,7,3],
   #[31,33],
   #[33,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨9, #[481,17,15],
   #[0,5,6,7,8,1,2,3,4],
   #[31,257,225],
   #[257,225,31],
   #[[1],[2],[0]],
   #[[2],[0],[1]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨9, #[481,25],
   #[0,5,7,6,8,3,4],
   #[31,97],
   #[97,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨9, #[481,25],
   #[0,6,8,5,7,4,3],
   #[31,97],
   #[97,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨9, #[481,25],
   #[5,6,7,8,3,4,0],
   #[79,112],
   #[79,63],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨9, #[481,29],
   #[5,6,7,8,2,3,4,0],
   #[143,240],
   #[143,127],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨9, #[481,31],
   #[0,5,6,7,8,1,2,3,4],
   #[31,481],
   #[481,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨9, #[481,31],
   #[0,5,7,6,8,1,3,2,4],
   #[31,481],
   #[481,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨9, #[481,31],
   #[0,6,8,5,7,2,4,1,3],
   #[31,481],
   #[481,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨9, #[481,31],
   #[5,6,7,8,1,2,3,4,0],
   #[271,496],
   #[271,255],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨9, #[483,19,11,7],
   #[0,1,5,6,7,8,4,3,2],
   #[63,67,131,259],
   #[259,131,67,63],
   #[[3],[2],[1],[0]],
   #[[3],[2],[1],[0]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨9, #[483,31],
   #[0,1,5,6,7,8,2,3,4],
   #[63,451],
   #[451,63],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨9, #[487,20,12],
   #[0,1,5,6,7,8,4,3,2],
   #[319,320,384],
   #[319,191,127],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨9, #[487,23,15],
   #[5,6,7,8,0,1,2,4,3],
   #[127,240,368],
   #[271,143,127],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨9, #[494],
   #[1,2,3,5,6,7,8],
   #[127],
   #[127],
   #[[0]],
   #[[0]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨9, #[494,30],
   #[5,6,7,8,1,2,3,4],
   #[127,240],
   #[143,127],
   #[[0,1],[0]],
   #[[1],[0,1]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨9, #[495],
   #[0,1,2,3,5,6,7,8],
   #[255],
   #[255],
   #[[0]],
   #[[0]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨9, #[495,31],
   #[5,6,7,8,0,1,2,3,4],
   #[255,496],
   #[271,255],
   #[[0,1],[0]],
   #[[1],[0,1]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨9, #[496],
   #[4,5,6,7,8],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows1170
