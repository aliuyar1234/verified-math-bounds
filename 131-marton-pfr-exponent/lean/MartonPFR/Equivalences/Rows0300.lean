import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows0300

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨6, #[60],
   #[2,3,4,5],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨6, #[60],
   #[2,4,3,5],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨6, #[60],
   #[3,5,2,4],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨6, #[61],
   #[0,2,3,4,5],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨6, #[61,3],
   #[0,2,3,4,5,1],
   #[31,33],
   #[33,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨6, #[61,3],
   #[0,2,4,3,5,1],
   #[31,33],
   #[33,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨6, #[61,3],
   #[0,3,5,2,4,1],
   #[31,33],
   #[33,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨6, #[61,3],
   #[2,3,4,5,1,0],
   #[47,48],
   #[47,31],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨6, #[62],
   #[1,2,3,4,5],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨6, #[62],
   #[1,3,5,2,4],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨6, #[62],
   #[2,4,1,3,5],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨6, #[62,1],
   #[1,2,3,4,5,0],
   #[31,32],
   #[32,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨6, #[63],
   #[0,1,2,3,4,5],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨6, #[63],
   #[0,2,4,1,3,5],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨6, #[63],
   #[1,3,5,0,2,4],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨7, #[65,5],
   #[0,2,6],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨7, #[65,7],
   #[1,2,6,0],
   #[12,11],
   #[11,7],
   #[[1],[0,1]],
   #[[0,1],[0]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨7, #[65,9],
   #[0,3,6],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨7, #[65,9,3],
   #[0,6,1,3],
   #[3,9,5],
   #[9,5,3],
   #[[1],[2],[0]],
   #[[2],[0],[1]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨7, #[65,9,3],
   #[1,3,0,6],
   #[12,6,5],
   #[9,5,3],
   #[[0,2],[2],[1,2]],
   #[[0,1],[1,2],[1]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨7, #[65,9,5,3],
   #[0,1,2,3,6],
   #[17,9,5,3],
   #[17,9,5,3],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨7, #[65,15],
   #[1,2,3,6,0],
   #[24,23],
   #[23,15],
   #[[1],[0,1]],
   #[[0,1],[0]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨7, #[65,17,5],
   #[0,2,4,6],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨7, #[65,17,5,3],
   #[0,2,4,6,1],
   #[9,5,3,17],
   #[17,9,5,3],
   #[[3],[0],[1],[2]],
   #[[1],[2],[3],[0]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨7, #[65,17,5,3],
   #[1,0,2,4,6],
   #[18,10,6,3],
   #[17,9,5,3],
   #[[0,3],[1,3],[2,3],[3]],
   #[[0,3],[1,3],[2,3],[3]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨7, #[65,17,9,5],
   #[0,2,4,6,3],
   #[9,5,17,3],
   #[17,9,5,3],
   #[[2],[0],[1],[3]],
   #[[1],[2],[0],[3]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨7, #[65,17,9,5],
   #[3,0,2,4,6],
   #[18,10,3,6],
   #[17,9,5,3],
   #[[0,2],[1,2],[2,3],[2]],
   #[[0,3],[1,3],[3],[2,3]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨7, #[65,17,9,5,3],
   #[0,1,2,3,4,6],
   #[33,17,9,5,3],
   #[33,17,9,5,3],
   #[[0],[1],[2],[3],[4]],
   #[[0],[1],[2],[3],[4]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨7, #[65,17,9,5,3],
   #[0,2,4,6,1,3],
   #[9,5,33,3,17],
   #[33,17,9,5,3],
   #[[2],[4],[0],[1],[3]],
   #[[2],[3],[0],[4],[1]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨7, #[65,17,9,5,3],
   #[1,3,0,2,4,6],
   #[36,20,6,12,5],
   #[33,17,9,5,3],
   #[[0,4],[1,4],[3,4],[4],[2,4]],
   #[[0,3],[1,3],[3,4],[2,3],[3]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows0300
