import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows0660

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨8, #[131,50],
   #[0,7,4,5,1],
   #[19,28],
   #[19,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨8, #[131,50,14],
   #[0,7,4,5,2,3,1],
   #[67,76,112],
   #[67,51,15],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨8, #[131,63],
   #[0,1,2,3,4,5,7],
   #[67,63],
   #[67,63],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨8, #[131,66,34,18,10,6],
   #[0,1,2,3,4,5,6,7],
   #[131,66,34,18,10,6],
   #[131,66,34,18,10,6],
   #[[0],[1],[2],[3],[4],[5]],
   #[[0],[1],[2],[3],[4],[5]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨8, #[131,66,50],
   #[0,7,4,5,6,1],
   #[35,48,44],
   #[35,19,15],
   #[[0],[0,1],[0,2]],
   #[[0],[0,1],[0,2]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨8, #[131,66,50,10],
   #[0,1,3,6,7,5,4],
   #[19,10,98,6],
   #[98,19,10,6],
   #[[2],[0],[1],[3]],
   #[[1],[2],[0],[3]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨8, #[131,66,50,14],
   #[0,7,4,5,2,3,6,1],
   #[131,192,140,176],
   #[131,67,51,15],
   #[[0],[0,1],[0,3],[0,2]],
   #[[0],[0,1],[0,3],[0,2]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨8, #[131,66,51,14],
   #[0,4,5,7,2,3,6,1],
   #[137,192,135,176],
   #[135,71,55,14],
   #[[2],[1,2],[2,3],[0,2]],
   #[[0,3],[0,1],[0],[0,2]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨8, #[131,67],
   #[0,1,7,6],
   #[7,11],
   #[11,7],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨8, #[131,67,11,7],
   #[2,3,6,7,1,0],
   #[56,52,50,49],
   #[49,9,5,3],
   #[[3],[0,3],[1,3],[2,3]],
   #[[0,1],[0,2],[0,3],[0]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨8, #[131,67,34,30],
   #[0,2,3,4,7,6,5,1],
   #[145,161,192,142],
   #[142,78,47,31],
   #[[3],[2,3],[1,3],[0,3]],
   #[[0,3],[0,2],[0,1],[0]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨8, #[131,67,35],
   #[0,5,6,7,1],
   #[25,21,19],
   #[19,10,6],
   #[[2],[0,2],[1,2]],
   #[[0,1],[0,2],[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨8, #[131,67,35],
   #[5,6,7,1,0],
   #[28,26,25],
   #[25,5,3],
   #[[2],[0,2],[1,2]],
   #[[0,1],[0,2],[0]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨8, #[131,67,35,15],
   #[0,5,6,7,1,3,2],
   #[25,21,19,113],
   #[98,19,10,6],
   #[[2,3],[2],[0,2],[1,2]],
   #[[1,2],[1,3],[1],[0,1]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨8, #[131,67,35,19],
   #[0,4,5,6,7,1],
   #[49,41,37,35],
   #[35,18,10,6],
   #[[3],[0,3],[1,3],[2,3]],
   #[[0,1],[0,2],[0,3],[0]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨8, #[131,67,35,19],
   #[4,5,6,7,1,0],
   #[56,52,50,49],
   #[49,9,5,3],
   #[[3],[0,3],[1,3],[2,3]],
   #[[0,1],[0,2],[0,3],[0]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨8, #[131,67,35,19,11],
   #[0,3,4,5,6,7,1],
   #[97,81,73,69,67],
   #[67,34,18,10,6],
   #[[4],[0,4],[1,4],[2,4],[3,4]],
   #[[0,1],[0,2],[0,3],[0,4],[0]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨8, #[131,67,35,19,11,6],
   #[0,3,4,5,6,7,1,2],
   #[97,81,73,69,67,192],
   #[131,67,34,18,10,6],
   #[[4,5],[4],[0,4],[1,4],[2,4],[3,4]],
   #[[1,2],[1,3],[1,4],[1,5],[1],[0,1]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨8, #[131,67,35,19,11,7],
   #[0,2,3,4,5,6,7,1],
   #[193,161,145,137,133,131],
   #[131,66,34,18,10,6],
   #[[5],[0,5],[1,5],[2,5],[3,5],[4,5]],
   #[[0,1],[0,2],[0,3],[0,4],[0,5],[0]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨8, #[131,67,35,19,11,7],
   #[2,3,4,5,6,7,1,0],
   #[224,208,200,196,194,193],
   #[193,33,17,9,5,3],
   #[[5],[0,5],[1,5],[2,5],[3,5],[4,5]],
   #[[0,1],[0,2],[0,3],[0,4],[0,5],[0]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨8, #[131,67,35,19,15],
   #[0,4,5,6,7,1,3,2],
   #[49,41,37,35,225],
   #[194,35,18,10,6],
   #[[3,4],[3],[0,3],[1,3],[2,3]],
   #[[1,2],[1,3],[1,4],[1],[0,1]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨8, #[131,67,35,19,15],
   #[4,5,6,7,3,2,1,0],
   #[200,196,194,193,240],
   #[193,49,9,5,3],
   #[[3],[3,4],[0,3],[1,3],[2,3]],
   #[[0,2],[0,3],[0,4],[0],[0,1]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨8, #[131,67,50,10,6],
   #[0,1,2,3,6,7,5,4],
   #[35,19,194,10,6],
   #[194,35,19,10,6],
   #[[2],[0],[1],[3],[4]],
   #[[1],[2],[0],[3],[4]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨8, #[131,67,51],
   #[0,1,4,5,7,6],
   #[19,35,15],
   #[35,19,15],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨8, #[131,67,51,10],
   #[0,6,7,1,3,5,4],
   #[13,11,105,24],
   #[98,19,11,6],
   #[[1,2],[1,3],[1],[0,1]],
   #[[2,3],[2],[0,2],[1,2]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨8, #[131,67,51,11,7],
   #[2,3,6,7,5,4,1,0],
   #[200,196,240,194,193],
   #[193,49,9,5,3],
   #[[4],[2,4],[0,4],[1,4],[3,4]],
   #[[0,2],[0,3],[0,1],[0,4],[0]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨8, #[131,67,51,14],
   #[0,2,3,1,4,5,7,6],
   #[73,137,57,14],
   #[135,71,55,14],
   #[[1,3],[0,3],[2,3],[3]],
   #[[1,3],[0,3],[2,3],[3]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨8, #[131,67,54,12],
   #[0,4,5,1,7,6,3,2],
   #[25,41,142,192],
   #[142,78,41,25],
   #[[2],[2,3],[1],[0]],
   #[[3],[2],[0],[0,1]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨8, #[131,98,18,10,6],
   #[0,1,2,3,4,7,6,5],
   #[35,194,18,10,6],
   #[194,35,18,10,6],
   #[[1],[0],[2],[3],[4]],
   #[[1],[0],[2],[3],[4]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨8, #[131,99],
   #[5,6,0,1,7],
   #[28,15],
   #[19,15],
   #[[0,1],[1]],
   #[[0,1],[1]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows0660
