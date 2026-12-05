import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows0450

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨7, #[78],
   #[1,2,3,6],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨7, #[78,41,24],
   #[0,5,1,2,6,4,3],
   #[92,67,96],
   #[67,35,31],
   #[[1],[1,2],[0,1]],
   #[[0,2],[0],[0,1]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨7, #[78,41,25],
   #[0,1,2,6,3,5,4],
   #[30,49,81],
   #[79,47,30],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨7, #[79],
   #[0,1,2,3,6],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨7, #[79,19],
   #[2,3,6,0,1,4],
   #[31,56],
   #[39,31],
   #[[0,1],[0]],
   #[[1],[0,1]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨7, #[79,30],
   #[0,6,1,2,3,4],
   #[31,60],
   #[35,31],
   #[[0,1],[0]],
   #[[1],[0,1]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨7, #[79,35],
   #[2,3,6,0,1,5],
   #[31,56],
   #[39,31],
   #[[0,1],[0]],
   #[[1],[0,1]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨7, #[79,35,19],
   #[2,3,6,0,1,5,4],
   #[31,56,88],
   #[71,39,31],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨7, #[79,40,24],
   #[0,1,2,6,5,4,3],
   #[79,80,96],
   #[79,47,31],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨7, #[79,46],
   #[0,6,1,2,3,5],
   #[31,60],
   #[35,31],
   #[[0,1],[0]],
   #[[1],[0,1]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨7, #[79,46,30],
   #[0,6,1,2,3,5,4],
   #[31,60,92],
   #[67,35,31],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨7, #[79,47],
   #[0,1,2,3,6,5],
   #[31,47],
   #[47,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨7, #[79,47,31],
   #[0,1,2,3,6,5,4],
   #[31,47,79],
   #[79,47,31],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨7, #[79,62],
   #[0,6,1,2,3,4,5],
   #[31,124],
   #[99,31],
   #[[0,1],[0]],
   #[[1],[0,1]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨7, #[80],
   #[4,6],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨7, #[80,48],
   #[4,5,6],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨7, #[80,48],
   #[4,6,5],
   #[3,5],
   #[5,3],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨7, #[80,48],
   #[5,4,6],
   #[6,3],
   #[5,3],
   #[[0,1],[1]],
   #[[0,1],[1]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨7, #[80,63],
   #[0,1,2,3,5,6,4],
   #[96,95],
   #[95,63],
   #[[1],[0,1]],
   #[[0,1],[0]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨7, #[81,3],
   #[4,6,1,0],
   #[11,12],
   #[11,7],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨7, #[81,9,5,3],
   #[0,1,2,3,6,4],
   #[49,9,5,3],
   #[49,9,5,3],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨7, #[81,48,3],
   #[4,5,0,1,6],
   #[21,3,12],
   #[21,12,3],
   #[[0],[2],[1]],
   #[[0],[2],[1]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨7, #[81,48,9,5,3],
   #[0,1,2,3,4,5,6],
   #[81,48,9,5,3],
   #[81,48,9,5,3],
   #[[0],[1],[2],[3],[4]],
   #[[0],[1],[2],[3],[4]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨7, #[82,49,6],
   #[0,5,6,4,2,1],
   #[44,11,48],
   #[39,23,11],
   #[[0,1],[0,1,2],[1]],
   #[[0,2],[2],[0,1]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨7, #[83,51],
   #[0,1,4,6,5],
   #[15,23],
   #[23,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨7, #[83,63],
   #[2,3,5,0,1,4,6],
   #[120,63],
   #[71,63],
   #[[0,1],[1]],
   #[[0,1],[1]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨7, #[84],
   #[2,4,6],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨7, #[85],
   #[0,2,4,6],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨7, #[86,15],
   #[0,3,4,6,1,2],
   #[60,51],
   #[51,15],
   #[[1],[0,1]],
   #[[0,1],[0]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨7, #[86,48,15],
   #[0,3,1,2,6,5,4],
   #[92,96,15],
   #[83,51,15],
   #[[0,2],[0,1,2],[2]],
   #[[0,2],[0,1],[2]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows0450
