import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows0360

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨7, #[65,57],
   #[3,4,5,6,0],
   #[24,23],
   #[23,15],
   #[[1],[0,1]],
   #[[0,1],[0]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨7, #[65,59,6],
   #[0,3,4,5,6,2,1],
   #[17,79,96],
   #[79,47,17],
   #[[1],[1,2],[0]],
   #[[2],[0],[0,1]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨7, #[65,63],
   #[1,2,3,4,5,6,0],
   #[96,95],
   #[95,63],
   #[[1],[0,1]],
   #[[0,1],[0]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨7, #[66,6],
   #[1,2,6],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨7, #[66,6],
   #[2,6,1],
   #[6,5],
   #[5,3],
   #[[1],[0,1]],
   #[[0,1],[0]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨7, #[66,10,6],
   #[1,3,2,6],
   #[9,3,5],
   #[9,5,3],
   #[[0],[2],[1]],
   #[[0],[2],[1]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨7, #[66,10,6],
   #[2,6,1,3],
   #[6,12,5],
   #[9,5,3],
   #[[1,2],[2],[0,2]],
   #[[1,2],[0,1],[1]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨7, #[66,18,6],
   #[1,2,4,6],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨7, #[66,18,6],
   #[2,4,6,1],
   #[12,10,9],
   #[9,5,3],
   #[[2],[0,2],[1,2]],
   #[[0,1],[0,2],[0]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨7, #[66,18,10,6],
   #[1,3,2,4,6],
   #[17,9,3,5],
   #[17,9,5,3],
   #[[0],[1],[3],[2]],
   #[[0],[1],[3],[2]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨7, #[66,18,10,6],
   #[2,4,6,1,3],
   #[12,10,24,9],
   #[17,9,5,3],
   #[[2,3],[3],[0,3],[1,3]],
   #[[1,2],[1,3],[0,1],[1]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨7, #[66,34,6],
   #[1,2,5,6],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨7, #[66,34,18],
   #[1,4,5,6],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨7, #[66,34,18,10,6],
   #[1,2,3,4,5,6],
   #[33,17,9,5,3],
   #[33,17,9,5,3],
   #[[0],[1],[2],[3],[4]],
   #[[0],[1],[2],[3],[4]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨7, #[66,34,19,10,6],
   #[0,1,2,3,5,6,4],
   #[34,18,67,10,6],
   #[67,34,18,10,6],
   #[[2],[0],[1],[3],[4]],
   #[[1],[2],[0],[3],[4]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨7, #[66,35,18,10,6],
   #[0,1,2,3,4,6,5],
   #[34,67,18,10,6],
   #[67,34,18,10,6],
   #[[1],[0],[2],[3],[4]],
   #[[1],[0],[2],[3],[4]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨7, #[66,35,18,10,7],
   #[0,1,3,4,6,5,2],
   #[18,35,10,6,67],
   #[67,35,18,10,6],
   #[[4],[1],[0],[2],[3]],
   #[[2],[1],[3],[4],[0]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨7, #[66,35,18,10,7],
   #[0,4,6,1,3,2,5],
   #[12,73,10,24,41],
   #[67,35,18,10,6],
   #[[1,2],[2,4],[2,3],[2],[0,2]],
   #[[3,4],[0,3],[3],[2,3],[1,3]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨7, #[66,43,17,6],
   #[0,4,1,2,6,5,3],
   #[20,101,3,12],
   #[101,20,12,3],
   #[[1],[0],[3],[2]],
   #[[1],[0],[3],[2]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨7, #[67,11],
   #[0,1,6,3],
   #[7,11],
   #[11,7],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨7, #[67,11,7],
   #[2,3,6,1,0],
   #[28,26,25],
   #[25,5,3],
   #[[2],[0,2],[1,2]],
   #[[0,1],[0,2],[0]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨7, #[67,15],
   #[2,3,0,1,6],
   #[28,15],
   #[19,15],
   #[[0,1],[1]],
   #[[0,1],[1]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨7, #[67,19,11,7],
   #[2,3,4,6,1,0],
   #[56,52,50,49],
   #[49,9,5,3],
   #[[3],[0,3],[1,3],[2,3]],
   #[[0,1],[0,2],[0,3],[0]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨7, #[67,31],
   #[2,3,4,0,1,6],
   #[56,31],
   #[39,31],
   #[[0,1],[1]],
   #[[0,1],[1]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨7, #[67,34,18,10,6],
   #[1,2,3,4,5,6,0],
   #[97,17,9,5,3],
   #[97,17,9,5,3],
   #[[0],[1],[2],[3],[4]],
   #[[0],[1],[2],[3],[4]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨7, #[67,34,30],
   #[0,6,2,3,4,5,1],
   #[67,96,92],
   #[67,35,31],
   #[[0],[0,1],[0,2]],
   #[[0],[0,1],[0,2]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨7, #[67,35],
   #[0,1,6,5],
   #[7,11],
   #[11,7],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨7, #[67,35,18,14],
   #[0,1,4,5,6,3,2],
   #[19,11,6,98],
   #[98,19,11,6],
   #[[3],[0],[1],[2]],
   #[[1],[2],[3],[0]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨7, #[67,35,19],
   #[0,4,5,6,1],
   #[25,21,19],
   #[19,10,6],
   #[[2],[0,2],[1,2]],
   #[[0,1],[0,2],[0]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨7, #[67,35,19],
   #[4,5,6,1,0],
   #[28,26,25],
   #[25,5,3],
   #[[2],[0,2],[1,2]],
   #[[0,1],[0,2],[0]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows0360
