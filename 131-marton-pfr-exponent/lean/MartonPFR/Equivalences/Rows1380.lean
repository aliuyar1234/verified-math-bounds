import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows1380

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨10, #[640],
   #[7,9],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨10, #[640,384],
   #[7,8,9],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨10, #[641,383],
   #[0,1,2,3,4,5,6,8,7,9],
   #[769,255],
   #[769,255],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨10, #[641,385],
   #[0,7,9,8],
   #[7,11],
   #[11,7],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨10, #[643,258,67,35,19,11,7],
   #[0,2,3,4,5,6,1,8,9,7],
   #[833,192,97,81,73,69,67],
   #[770,131,67,34,18,10,6],
   #[[0,6],[1,6],[6],[2,6],[3,6],[4,6],[5,6]],
   #[[0,2],[1,2],[2,3],[2,4],[2,5],[2,6],[2]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨10, #[673,3],
   #[0,5,7,9,1],
   #[15,17],
   #[17,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨10, #[680],
   #[3,5,7,9],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨10, #[681,3],
   #[0,3,5,7,9,1],
   #[31,33],
   #[33,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨10, #[704,448],
   #[6,7,9,8],
   #[7,11],
   #[11,7],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨10, #[705,448],
   #[0,9,6,7,8],
   #[15,28],
   #[19,15],
   #[[0,1],[0]],
   #[[1],[0,1]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨10, #[767],
   #[0,1,2,3,4,5,6,7,9],
   #[511],
   #[511],
   #[[0]],
   #[[0]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨10, #[767,511],
   #[0,1,2,3,4,5,6,7,9,8],
   #[511,767],
   #[767,511],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨10, #[768],
   #[8,9],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨10, #[769],
   #[0,8,9],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨10, #[769,17,9,5,3],
   #[0,1,2,3,4,9,8],
   #[97,17,9,5,3],
   #[97,17,9,5,3],
   #[[0],[1],[2],[3],[4]],
   #[[0],[1],[2],[3],[4]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨10, #[769,129,33,17,9,3],
   #[0,1,3,4,5,7,9,8],
   #[193,33,17,9,5,3],
   #[193,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5]],
   #[[0],[1],[2],[3],[4],[5]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨10, #[769,129,65,33,17,9,5,3],
   #[0,1,2,3,4,5,6,7,9,8],
   #[769,129,65,33,17,9,5,3],
   #[769,129,65,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5],[6],[7]],
   #[[0],[1],[2],[3],[4],[5],[6],[7]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨10, #[769,129,65,49,13,3],
   #[0,1,6,7,9,8,5,4,3,2],
   #[49,9,5,193,769,3],
   #[769,193,49,9,5,3],
   #[[4],[3],[0],[1],[2],[5]],
   #[[2],[3],[4],[1],[0],[5]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨10, #[769,129,97,17],
   #[0,4,7,9,8,6,5],
   #[25,5,97,3],
   #[97,25,5,3],
   #[[2],[0],[1],[3]],
   #[[1],[2],[0],[3]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨10, #[769,193,33,17,9,5,3],
   #[0,1,2,3,4,5,9,8,7,6],
   #[193,769,33,17,9,5,3],
   #[769,193,33,17,9,5,3],
   #[[1],[0],[2],[3],[4],[5],[6]],
   #[[1],[0],[2],[3],[4],[5],[6]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨10, #[769,193,49,9,5,3],
   #[0,1,2,3,9,8,7,6,5,4],
   #[49,193,769,9,5,3],
   #[769,193,49,9,5,3],
   #[[2],[1],[0],[3],[4],[5]],
   #[[2],[1],[0],[3],[4],[5]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨10, #[770,130,66,50,14],
   #[1,6,7,9,8,5,4,3,2],
   #[25,5,3,97,385],
   #[385,97,25,5,3],
   #[[4],[3],[0],[1],[2]],
   #[[2],[3],[4],[1],[0]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨10, #[770,194,50,10,6],
   #[1,2,3,9,8,7,6,5,4],
   #[25,97,385,5,3],
   #[385,97,25,5,3],
   #[[2],[1],[0],[3],[4]],
   #[[2],[1],[0],[3],[4]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨10, #[770,195,34,18,10,6],
   #[0,1,2,3,4,5,9,8,7,6],
   #[194,771,34,18,10,6],
   #[771,194,34,18,10,6],
   #[[1],[0],[2],[3],[4],[5]],
   #[[1],[0],[2],[3],[4],[5]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨10, #[771,11,7],
   #[8,9,0,1,3,2],
   #[15,28,44],
   #[35,19,15],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨10, #[771,67,51,7],
   #[0,1,8,9,4,5,6,2],
   #[15,67,51,131],
   #[131,67,51,15],
   #[[3],[1],[2],[0]],
   #[[3],[1],[2],[0]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨10, #[771,195,19,15],
   #[8,9,6,7,2,3,0,1,4],
   #[195,204,448,240],
   #[259,195,51,15],
   #[[0,2],[0],[0,3],[0,1]],
   #[[1],[1,3],[0,1],[1,2]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨10, #[771,195,35,19,15],
   #[0,1,2,3,6,7,8,9,4,5],
   #[195,51,515,259,15],
   #[515,259,195,51,15],
   #[[2],[3],[0],[1],[4]],
   #[[2],[3],[0],[1],[4]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨10, #[777],
   #[0,3,8,9],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨10, #[780,204,28],
   #[8,9,6,7,2,3,4],
   #[51,60,112],
   #[67,51,15],
   #[[0,2],[0],[0,1]],
   #[[1],[1,2],[0,1]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows1380
