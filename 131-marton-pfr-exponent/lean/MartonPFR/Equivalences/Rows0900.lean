import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows0900

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨8, #[230,21,12],
   #[0,4,1,5,6,7,3,2],
   #[188,131,192],
   #[131,67,63],
   #[[1],[1,2],[0,1]],
   #[[0,2],[0],[0,1]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨8, #[230,22,14],
   #[5,6,7,1,2,4,3],
   #[31,56,88],
   #[71,39,31],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨8, #[231],
   #[0,1,2,5,6,7],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨8, #[231,20,12],
   #[0,1,5,6,7,4,3,2],
   #[159,160,192],
   #[159,95,63],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨8, #[231,23,15],
   #[5,6,7,0,1,2,4,3],
   #[63,120,184],
   #[135,71,63],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨8, #[232],
   #[3,5,6,7],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨8, #[232,24],
   #[5,6,7,4,3],
   #[23,24],
   #[23,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨8, #[233,24],
   #[0,5,6,7,4,3],
   #[47,48],
   #[47,31],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨8, #[233,24,3],
   #[0,5,6,7,1,4,3],
   #[79,96,17],
   #[79,47,17],
   #[[0],[0,1],[2]],
   #[[0],[0,1],[2]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨8, #[238],
   #[1,2,3,5,6,7],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨8, #[240],
   #[4,5,6,7],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨8, #[240],
   #[4,6,5,7],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨8, #[240],
   #[5,7,4,6],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨8, #[240,15],
   #[4,5,6,7,0,1,2,3],
   #[15,240],
   #[240,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨8, #[241],
   #[0,4,5,6,7],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨8, #[241,3],
   #[0,4,5,6,7,1],
   #[31,33],
   #[33,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨8, #[241,9],
   #[0,4,5,6,7,3],
   #[31,33],
   #[33,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨8, #[241,9,5,3],
   #[4,5,6,7,3,2,1,0],
   #[143,144,160,192],
   #[143,79,47,31],
   #[[0],[0,3],[0,2],[0,1]],
   #[[0],[0,3],[0,2],[0,1]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨8, #[241,9,7],
   #[0,4,5,6,7,1,2,3],
   #[31,129,97],
   #[129,97,31],
   #[[1],[2],[0]],
   #[[2],[0],[1]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨8, #[241,13],
   #[4,5,6,7,2,3,0],
   #[79,112],
   #[79,63],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨8, #[241,13,3],
   #[0,4,5,6,7,2,3,1],
   #[31,97,129],
   #[129,97,31],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨8, #[241,15],
   #[4,5,6,7,1,2,3,0],
   #[143,240],
   #[143,127],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨8, #[242,10,6],
   #[4,5,6,7,3,2,1],
   #[79,80,96],
   #[79,47,31],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨8, #[242,11,7],
   #[0,4,5,6,7,1,3,2],
   #[62,97,161],
   #[159,95,62],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨8, #[243],
   #[0,1,4,5,6,7],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨8, #[243,10,6],
   #[0,4,5,6,7,3,2,1],
   #[159,160,192],
   #[159,95,63],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨8, #[243,11,6],
   #[0,4,5,6,7,3,2,1],
   #[159,161,192],
   #[159,95,62],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨8, #[243,11,7],
   #[4,5,6,7,0,1,3,2],
   #[63,112,176],
   #[143,79,63],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨8, #[244],
   #[2,4,6,5,7],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨8, #[244],
   #[5,7,2,4,6],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows0900
