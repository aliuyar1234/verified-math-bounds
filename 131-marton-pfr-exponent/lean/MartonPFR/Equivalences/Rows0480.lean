import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows0480

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨7, #[88],
   #[3,4,6],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨7, #[88,56],
   #[3,4,6,5],
   #[7,11],
   #[11,7],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨7, #[89,3],
   #[3,4,6,1,0],
   #[23,24],
   #[23,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨7, #[89,5,3],
   #[3,4,6,2,1,0],
   #[39,40,48],
   #[39,23,15],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨7, #[89,48,3],
   #[3,6,5,4,1,0],
   #[43,12,48],
   #[39,23,12],
   #[[0,1],[0,1,2],[1]],
   #[[0,2],[2],[0,1]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨7, #[89,48,5,3],
   #[0,1,2,4,5,6,3],
   #[105,24,5,3],
   #[105,24,5,3],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨7, #[89,57,5],
   #[0,3,4,2,6,5],
   #[23,39,9],
   #[39,23,9],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨7, #[89,57,5,3],
   #[0,1,2,5,6,4,3],
   #[113,105,5,3],
   #[105,24,5,3],
   #[[1],[0,1],[2],[3]],
   #[[0,1],[0],[2],[3]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨7, #[90],
   #[1,3,4,6],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨7, #[90],
   #[4,6,1,3],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨7, #[90,57,6],
   #[0,5,3,4,6,2,1],
   #[92,15,96],
   #[83,51,15],
   #[[0,1],[0,1,2],[1]],
   #[[0,2],[2],[0,1]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨7, #[91,7],
   #[0,1,3,4,6,2],
   #[31,35],
   #[35,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨7, #[91,59,7],
   #[0,1,3,4,2,6,5],
   #[47,79,19],
   #[79,47,19],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨7, #[92,60],
   #[2,3,4,6,5],
   #[15,23],
   #[23,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨7, #[93,3],
   #[0,2,3,4,6,1],
   #[31,33],
   #[33,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨7, #[93,60],
   #[0,6,2,3,4,5],
   #[31,60],
   #[35,31],
   #[[0,1],[0]],
   #[[1],[0,1]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨7, #[93,61,3],
   #[0,2,3,4,1,6,5],
   #[47,79,17],
   #[79,47,17],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨7, #[93,61,3],
   #[2,3,4,6,5,1,0],
   #[79,87,96],
   #[79,47,24],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨7, #[94],
   #[1,2,3,4,6],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨7, #[94,62],
   #[1,2,3,4,6,5],
   #[31,47],
   #[47,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨7, #[95],
   #[0,1,2,3,4,6],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨7, #[95,33],
   #[0,1,2,3,4,6,5],
   #[63,65],
   #[65,63],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨7, #[95,35],
   #[2,3,4,6,0,1,5],
   #[63,112],
   #[79,63],
   #[[0,1],[0]],
   #[[1],[0,1]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨7, #[95,48],
   #[0,1,2,3,6,5,4],
   #[95,96],
   #[95,63],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨7, #[95,62],
   #[0,6,1,2,3,4,5],
   #[63,124],
   #[67,63],
   #[[0,1],[0]],
   #[[1],[0,1]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨7, #[95,63],
   #[0,1,2,3,4,6,5],
   #[63,95],
   #[95,63],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨7, #[96],
   #[5,6],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨7, #[97],
   #[0,5,6],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨7, #[97,5,3],
   #[0,1,2,6,5],
   #[25,5,3],
   #[25,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨7, #[97,9],
   #[5,6,3,0],
   #[11,12],
   #[11,7],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows0480
