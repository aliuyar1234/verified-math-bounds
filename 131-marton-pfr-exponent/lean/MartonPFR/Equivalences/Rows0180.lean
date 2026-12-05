import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows0180

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨6, #[35],
   #[0,1,5],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨6, #[35,10],
   #[0,5,3,1],
   #[11,12],
   #[11,7],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨6, #[35,10,7],
   #[0,1,3,5,2],
   #[11,6,19],
   #[19,11,6],
   #[[2],[0],[1]],
   #[[1],[2],[0]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨6, #[35,10,7],
   #[0,2,5,1,3],
   #[13,24,11],
   #[19,11,6],
   #[[1,2],[2],[0,2]],
   #[[1,2],[0,1],[1]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨6, #[35,11],
   #[0,1,5,3],
   #[7,11],
   #[11,7],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨6, #[35,11,7],
   #[0,2,3,5,1],
   #[25,21,19],
   #[19,10,6],
   #[[2],[0,2],[1,2]],
   #[[0,1],[0,2],[0]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨6, #[35,11,7],
   #[2,3,5,1,0],
   #[28,26,25],
   #[25,5,3],
   #[[2],[0,2],[1,2]],
   #[[0,1],[0,2],[0]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨6, #[35,15],
   #[0,1,2,3,5],
   #[19,15],
   #[19,15],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨6, #[35,18,6],
   #[0,1,2,4,5],
   #[19,10,6],
   #[19,10,6],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨6, #[35,18,10,6],
   #[0,1,2,3,4,5],
   #[35,18,10,6],
   #[35,18,10,6],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨6, #[35,19],
   #[0,1,5,4],
   #[7,11],
   #[11,7],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨6, #[35,19,7],
   #[2,4,5,1,0],
   #[28,26,25],
   #[25,5,3],
   #[[2],[0,2],[1,2]],
   #[[0,1],[0,2],[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨6, #[35,19,11],
   #[0,3,4,5,1],
   #[25,21,19],
   #[19,10,6],
   #[[2],[0,2],[1,2]],
   #[[0,1],[0,2],[0]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨6, #[35,19,11],
   #[3,4,5,1,0],
   #[28,26,25],
   #[25,5,3],
   #[[2],[0,2],[1,2]],
   #[[0,1],[0,2],[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨6, #[35,19,11,6],
   #[0,3,4,5,1,2],
   #[25,21,19,48],
   #[35,19,10,6],
   #[[2,3],[2],[0,2],[1,2]],
   #[[1,2],[1,3],[1],[0,1]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨6, #[35,19,11,7],
   #[0,2,3,4,5,1],
   #[49,41,37,35],
   #[35,18,10,6],
   #[[3],[0,3],[1,3],[2,3]],
   #[[0,1],[0,2],[0,3],[0]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨6, #[35,19,11,7],
   #[0,2,4,3,5,1],
   #[49,37,41,35],
   #[35,18,10,6],
   #[[3],[0,3],[2,3],[1,3]],
   #[[0,1],[0,3],[0,2],[0]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨6, #[35,19,11,7],
   #[0,3,5,2,4,1],
   #[37,49,35,41],
   #[35,18,10,6],
   #[[2],[1,2],[2,3],[0,2]],
   #[[0,3],[0,1],[0],[0,2]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨6, #[35,19,11,7],
   #[2,3,4,5,1,0],
   #[56,52,50,49],
   #[49,9,5,3],
   #[[3],[0,3],[1,3],[2,3]],
   #[[0,1],[0,2],[0,3],[0]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨6, #[35,19,15],
   #[0,1,2,3,5,4],
   #[19,35,15],
   #[35,19,15],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨6, #[35,19,15],
   #[2,3,0,1,5,4],
   #[28,44,15],
   #[35,19,15],
   #[[1,2],[0,2],[2]],
   #[[1,2],[0,2],[2]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨6, #[35,26],
   #[0,5,3,4,1],
   #[19,28],
   #[19,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨6, #[35,26,6],
   #[0,5,3,4,2,1],
   #[35,44,48],
   #[35,19,15],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨6, #[35,27],
   #[3,4,0,1,5],
   #[28,15],
   #[19,15],
   #[[0,1],[1]],
   #[[0,1],[1]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨6, #[35,30],
   #[0,5,2,3,4,1],
   #[35,60],
   #[35,31],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨6, #[35,31],
   #[2,3,4,0,1,5],
   #[56,31],
   #[39,31],
   #[[0,1],[1]],
   #[[0,1],[1]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨6, #[36],
   #[2,5],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨6, #[36,20,12],
   #[2,3,4,5],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨6, #[36,20,12],
   #[2,4,3,5],
   #[9,3,5],
   #[9,5,3],
   #[[0],[2],[1]],
   #[[0],[2],[1]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨6, #[36,20,12],
   #[3,5,2,4],
   #[6,12,5],
   #[9,5,3],
   #[[1,2],[2],[0,2]],
   #[[1,2],[0,1],[1]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows0180
