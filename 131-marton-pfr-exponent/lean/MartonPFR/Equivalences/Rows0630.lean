import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows0630

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨8, #[129,97,17,9,5,3],
   #[0,1,2,3,4,7,6,5],
   #[33,193,17,9,5,3],
   #[193,33,17,9,5,3],
   #[[1],[0],[2],[3],[4],[5]],
   #[[1],[0],[2],[3],[4],[5]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨8, #[129,127],
   #[0,1,2,3,4,5,6,7],
   #[129,127],
   #[129,127],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨8, #[130],
   #[1,7],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨8, #[130,10],
   #[1,3,7],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨8, #[130,34,22],
   #[1,5,7,4,2],
   #[5,3,25],
   #[25,5,3],
   #[[2],[0],[1]],
   #[[1],[2],[0]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨8, #[130,66,6],
   #[1,2,6,7],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨8, #[130,66,10],
   #[1,3,6,7],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨8, #[130,66,11,6],
   #[0,1,2,6,7,3],
   #[18,10,35,6],
   #[35,18,10,6],
   #[[2],[0],[1],[3]],
   #[[1],[2],[0],[3]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨8, #[130,66,18,10,6],
   #[1,2,3,4,6,7],
   #[33,17,9,5,3],
   #[33,17,9,5,3],
   #[[0],[1],[2],[3],[4]],
   #[[0],[1],[2],[3],[4]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨8, #[130,66,34,18],
   #[1,4,5,6,7],
   #[17,9,5,3],
   #[17,9,5,3],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨8, #[130,66,34,18,10],
   #[1,3,5,7,4,6],
   #[9,33,5,17,3],
   #[33,17,9,5,3],
   #[[1],[3],[0],[2],[4]],
   #[[2],[0],[3],[1],[4]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨8, #[130,66,34,18,10],
   #[4,6,1,3,5,7],
   #[36,6,20,5,12],
   #[33,17,9,5,3],
   #[[0,3],[2,3],[3,4],[3],[1,3]],
   #[[0,3],[3,4],[1,3],[3],[2,3]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨8, #[130,66,34,18,10,6],
   #[1,2,3,4,5,6,7],
   #[65,33,17,9,5,3],
   #[65,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5]],
   #[[0],[1],[2],[3],[4],[5]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨8, #[130,66,34,18,10,6],
   #[1,3,5,7,2,4,6],
   #[9,65,5,33,3,17],
   #[65,33,17,9,5,3],
   #[[1],[3],[5],[0],[2],[4]],
   #[[3],[0],[4],[1],[5],[2]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨8, #[130,66,34,18,10,6],
   #[2,4,6,1,3,5,7],
   #[72,12,40,10,24,9],
   #[65,33,17,9,5,3],
   #[[0,5],[2,5],[4,5],[5],[1,5],[3,5]],
   #[[0,3],[3,4],[1,3],[3,5],[2,3],[3]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨8, #[130,66,34,18,10,7],
   #[0,1,3,5,7,4,6,2],
   #[18,66,10,34,6,131],
   #[131,66,34,18,10,6],
   #[[5],[1],[3],[0],[2],[4]],
   #[[3],[1],[4],[2],[5],[0]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨8, #[130,66,34,18,10,7],
   #[0,4,6,1,3,5,7,2],
   #[72,12,40,10,24,137],
   #[131,66,34,18,10,6],
   #[[3,5],[0,3],[2,3],[3,4],[3],[1,3]],
   #[[1,4],[4,5],[2,4],[4],[3,4],[0,4]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨8, #[130,66,35,11,6],
   #[0,1,2,6,7,3,5],
   #[18,10,67,35,6],
   #[67,35,18,10,6],
   #[[2],[3],[0],[1],[4]],
   #[[2],[3],[0],[1],[4]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨8, #[130,66,51,11,6],
   #[0,1,2,6,7,3,5,4],
   #[18,10,195,35,6],
   #[195,35,18,10,6],
   #[[2],[3],[0],[1],[4]],
   #[[2],[3],[0],[1],[4]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨8, #[130,98,26],
   #[5,6,3,4,7,1],
   #[48,35,44],
   #[35,19,15],
   #[[1],[0,1],[1,2]],
   #[[0,1],[0],[0,2]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨8, #[130,98,30],
   #[2,3,4,5,6,7,1],
   #[96,88,71],
   #[71,39,31],
   #[[2],[0,2],[1,2]],
   #[[0,1],[0,2],[0]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨8, #[131,11,7],
   #[2,3,7,1,0],
   #[28,26,25],
   #[25,5,3],
   #[[2],[0,2],[1,2]],
   #[[0,1],[0,2],[0]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨8, #[131,15],
   #[0,1,2,3,7],
   #[19,15],
   #[19,15],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨8, #[131,18,10,6],
   #[0,1,2,3,4,7],
   #[35,18,10,6],
   #[35,18,10,6],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨8, #[131,19],
   #[0,1,7,4],
   #[7,11],
   #[11,7],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨8, #[131,19,11,7],
   #[2,3,4,7,1,0],
   #[56,52,50,49],
   #[49,9,5,3],
   #[[3],[0,3],[1,3],[2,3]],
   #[[0,1],[0,2],[0,3],[0]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨8, #[131,31],
   #[2,3,4,0,1,7],
   #[56,31],
   #[39,31],
   #[[0,1],[1]],
   #[[0,1],[1]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨8, #[131,35,11,6],
   #[0,2,1,3,5,7],
   #[37,21,13,6],
   #[35,19,11,6],
   #[[0,3],[1,3],[2,3],[3]],
   #[[0,3],[1,3],[2,3],[3]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨8, #[131,35,11,6],
   #[0,3,5,7,1,2],
   #[25,21,19,48],
   #[35,19,10,6],
   #[[2,3],[2],[0,2],[1,2]],
   #[[1,2],[1,3],[1],[0,1]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨8, #[131,35,19,11,7],
   #[2,3,4,5,7,1,0],
   #[112,104,100,98,97],
   #[97,17,9,5,3],
   #[[4],[0,4],[1,4],[2,4],[3,4]],
   #[[0,1],[0,2],[0,3],[0,4],[0]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows0630
