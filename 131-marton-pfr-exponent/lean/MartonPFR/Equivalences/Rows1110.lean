import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows1110

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨9, #[330,171,31],
   #[0,6,8,1,3,2,4,5,7],
   #[30,409,121],
   #[391,103,30],
   #[[0,1],[0,2],[0]],
   #[[2],[0,2],[1,2]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨9, #[331,171,30],
   #[0,5,7,6,8,1,3,2,4],
   #[121,103,480],
   #[391,103,30],
   #[[1,2],[1],[0,1]],
   #[[1,2],[1],[0,1]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨9, #[331,171,30],
   #[0,6,8,5,7,2,4,1,3],
   #[391,409,480],
   #[391,103,30],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨9, #[336],
   #[4,6,8],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨9, #[337],
   #[0,4,6,8],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨9, #[340],
   #[2,4,6,8],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨9, #[341],
   #[0,2,4,6,8],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨9, #[345,3],
   #[0,3,4,6,8,1],
   #[31,33],
   #[33,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨9, #[352],
   #[5,6,8],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨9, #[352,224],
   #[5,6,8,7],
   #[7,11],
   #[11,7],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨9, #[352,225],
   #[0,7,5,6,8],
   #[28,15],
   #[19,15],
   #[[0,1],[1]],
   #[[0,1],[1]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨9, #[355,226,18,10,6],
   #[0,1,2,3,4,7,8,6,5],
   #[451,418,18,10,6],
   #[418,97,18,10,6],
   #[[1],[0,1],[2],[3],[4]],
   #[[0,1],[0],[2],[3],[4]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨9, #[369,9,5,3],
   #[4,5,6,8,3,2,1,0],
   #[143,144,160,192],
   #[143,79,47,31],
   #[[0],[0,3],[0,2],[0,1]],
   #[[0],[0,3],[0,2],[0,1]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨9, #[371,242,10,6],
   #[0,8,4,5,6,7,3,2,1],
   #[287,316,320,384],
   #[287,159,95,35],
   #[[0],[0,3],[0,2],[0,1]],
   #[[0],[0,3],[0,2],[0,1]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨9, #[384],
   #[7,8],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨9, #[385,9,5,3],
   #[0,1,2,3,8,7],
   #[49,9,5,3],
   #[49,9,5,3],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨9, #[385,17,9,5,3],
   #[0,1,2,3,4,8,7],
   #[97,17,9,5,3],
   #[97,17,9,5,3],
   #[[0],[1],[2],[3],[4]],
   #[[0],[1],[2],[3],[4]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨9, #[385,33,17,9],
   #[0,3,4,5,8,7],
   #[49,9,5,3],
   #[49,9,5,3],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨9, #[385,33,25,3],
   #[0,1,5,8,7,4,3],
   #[25,5,97,3],
   #[97,25,5,3],
   #[[2],[0],[1],[3]],
   #[[1],[2],[0],[3]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨9, #[385,65,33,17,9,5,3],
   #[0,1,2,3,4,5,6,8,7],
   #[385,65,33,17,9,5,3],
   #[385,65,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5],[6]],
   #[[0],[1],[2],[3],[4],[5],[6]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨9, #[385,97,17,5,3],
   #[0,1,2,4,8,7,6,5],
   #[49,193,9,5,3],
   #[193,49,9,5,3],
   #[[1],[0],[2],[3],[4]],
   #[[1],[0],[2],[3],[4]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨9, #[385,97,17,9,5,3],
   #[0,1,2,3,4,8,7,6,5],
   #[97,385,17,9,5,3],
   #[385,97,17,9,5,3],
   #[[1],[0],[2],[3],[4],[5]],
   #[[1],[0],[2],[3],[4],[5]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨9, #[385,127],
   #[0,1,2,3,4,5,6,7,8],
   #[385,127],
   #[385,127],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨9, #[386,34,26],
   #[7,8,3,4,5,1],
   #[35,48,44],
   #[35,19,15],
   #[[0],[0,1],[0,2]],
   #[[0],[0,1],[0,2]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨9, #[386,66,35,19,14],
   #[0,1,6,4,5,8,7,3,2],
   #[98,6,19,11,386],
   #[386,98,19,11,6],
   #[[4],[0],[2],[3],[1]],
   #[[1],[4],[2],[3],[0]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨9, #[387,35,19,11,7],
   #[2,3,4,5,8,7,1,0],
   #[240,200,196,194,193],
   #[193,49,9,5,3],
   #[[4],[0,4],[1,4],[2,4],[3,4]],
   #[[0,1],[0,2],[0,3],[0,4],[0]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨9, #[387,66,33,17,9,6],
   #[0,3,4,5,1,2,6,8,7],
   #[401,80,9,5,3,48],
   #[401,80,48,9,5,3],
   #[[0],[1],[5],[2],[3],[4]],
   #[[0],[1],[3],[4],[5],[2]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨9, #[387,67,35,19,11,7],
   #[2,3,4,5,6,8,7,1,0],
   #[480,400,392,388,386,385],
   #[385,97,17,9,5,3],
   #[[5],[0,5],[1,5],[2,5],[3,5],[4,5]],
   #[[0,1],[0,2],[0,3],[0,4],[0,5],[0]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨9, #[388],
   #[2,7,8],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨9, #[388,68,36,20,12],
   #[2,3,4,5,6,8,7],
   #[97,17,9,5,3],
   #[97,17,9,5,3],
   #[[0],[1],[2],[3],[4]],
   #[[0],[1],[2],[3],[4]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows1110
