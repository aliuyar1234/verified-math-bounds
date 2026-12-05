import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows1290

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨10, #[517,260,196,52],
   #[0,9,6,7,4,5,8,2],
   #[131,192,140,176],
   #[131,67,51,15],
   #[[0],[0,1],[0,3],[0,2]],
   #[[0],[0,1],[0,3],[0,2]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨10, #[517,260,196,60],
   #[0,9,3,4,5,6,7,8,2],
   #[259,384,352,284],
   #[259,131,99,31],
   #[[0],[0,1],[0,2],[0,3]],
   #[[0],[0,1],[0,2],[0,3]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨10, #[518,262,198,54],
   #[6,7,4,5,1,2,9,8],
   #[112,176,51,60],
   #[131,67,51,15],
   #[[1,2],[0,2],[2],[2,3]],
   #[[1,2],[0,2],[2],[2,3]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨10, #[518,391,103],
   #[0,7,8,5,6,1,2,9],
   #[224,103,121],
   #[135,103,30],
   #[[0,1],[1],[1,2]],
   #[[0,1],[1],[1,2]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨10, #[519,30],
   #[0,9,3,4,1,2],
   #[51,60],
   #[51,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨10, #[519,198],
   #[0,9,6,7,1,2],
   #[51,60],
   #[51,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨10, #[519,260,130,66,36,20,10],
   #[2,4,5,8,1,3,6,7,9,0],
   #[785,9,144,80,5,3,48],
   #[785,144,80,48,9,5,3],
   #[[0],[2],[3],[6],[1],[4],[5]],
   #[[0],[4],[1],[2],[5],[6],[3]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨10, #[519,262,38,22,14],
   #[0,3,4,5,8,9,2,1],
   #[225,208,200,196,194],
   #[194,35,18,10,6],
   #[[4],[0,4],[1,4],[2,4],[3,4]],
   #[[0,1],[0,2],[0,3],[0,4],[0]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨10, #[519,262,62],
   #[0,9,3,4,5,1,2,8],
   #[99,224,124],
   #[131,99,31],
   #[[0,1],[0],[0,2]],
   #[[1],[0,1],[1,2]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨10, #[519,262,198],
   #[0,9,6,7,1,2,8],
   #[51,112,60],
   #[67,51,15],
   #[[0,1],[0],[0,2]],
   #[[1],[0,1],[1,2]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨10, #[519,262,198,38,22,14],
   #[0,3,4,5,8,9,7,6,2,1],
   #[801,784,960,776,772,770],
   #[770,194,35,18,10,6],
   #[[5],[2,5],[0,5],[1,5],[3,5],[4,5]],
   #[[0,2],[0,3],[0,1],[0,4],[0,5],[0]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨10, #[519,262,198,62],
   #[0,9,3,4,5,6,7,1,2,8],
   #[387,896,480,412],
   #[515,387,99,31],
   #[[0,1],[0],[0,2],[0,3]],
   #[[1],[0,1],[1,2],[1,3]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨10, #[519,263,63],
   #[3,4,5,0,1,2,9,8],
   #[120,184,63],
   #[135,71,63],
   #[[1,2],[0,2],[2]],
   #[[1,2],[0,2],[2]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨10, #[519,263,135,63],
   #[3,4,5,0,1,2,9,8,7],
   #[120,184,312,63],
   #[263,135,71,63],
   #[[2,3],[1,3],[0,3],[3]],
   #[[2,3],[1,3],[0,3],[3]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨10, #[519,263,135,71,35,19,12],
   #[6,7,8,9,4,5,2,3,1,0],
   #[840,836,834,833,800,784,192],
   #[784,145,81,48,9,5,3],
   #[[5],[3,5,6],[3,5],[4,5],[0,3],[1,3],[2,3]],
   #[[0,2,4],[0,2,5],[0,2,6],[0,2],[0,3],[0],[1,2]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨10, #[519,263,135,71,36,20,12],
   #[6,7,8,9,2,3,4,5,1,0],
   #[792,788,786,785,144,80,48],
   #[785,144,80,48,9,5,3],
   #[[3],[4],[5],[6],[0,3],[1,3],[2,3]],
   #[[0,4],[0,5],[0,6],[0],[1],[2],[3]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨10, #[519,263,199,63],
   #[3,4,5,0,1,2,6,7,9,8],
   #[312,568,248,63],
   #[519,263,199,63],
   #[[1,3],[0,3],[2,3],[3]],
   #[[1,3],[0,3],[2,3],[3]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨10, #[519,294,166,102,20,12],
   #[0,6,7,8,2,3,4,9,5,1],
   #[657,792,788,786,80,48],
   #[657,387,80,48,10,6],
   #[[0],[0,3],[4],[5],[1,3],[2,3]],
   #[[0],[0,1,4],[0,1,5],[0,1],[2],[3]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨10, #[519,455,63],
   #[6,7,8,3,4,5,0,1,2,9],
   #[960,455,504],
   #[519,455,63],
   #[[0,1],[1],[1,2]],
   #[[0,1],[1],[1,2]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨10, #[519,487,30],
   #[0,5,6,7,8,9,3,4,1,2],
   #[801,799,960],
   #[799,223,62],
   #[[1],[1,2],[0,1]],
   #[[0,2],[0],[0,1]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨10, #[520],
   #[3,9],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨10, #[520,72],
   #[3,6,9],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨10, #[520,264,136,72,24],
   #[3,4,6,7,8,9],
   #[33,17,9,5,3],
   #[33,17,9,5,3],
   #[[0],[1],[2],[3],[4]],
   #[[0],[1],[2],[3],[4]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨10, #[520,264,136,72,40,24],
   #[3,4,5,6,7,8,9],
   #[65,33,17,9,5,3],
   #[65,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5]],
   #[[0],[1],[2],[3],[4],[5]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨10, #[524,268,47,31],
   #[0,1,2,3,5,4,9,8],
   #[76,140,31,47],
   #[140,76,47,31],
   #[[1],[0],[3],[2]],
   #[[1],[0],[3],[2]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨10, #[524,268,140,76],
   #[6,7,8,9,3,2],
   #[56,52,50,49],
   #[49,9,5,3],
   #[[3],[0,3],[1,3],[2,3]],
   #[[0,1],[0,2],[0,3],[0]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨10, #[527,31],
   #[0,1,2,3,9,4],
   #[31,47],
   #[47,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨10, #[527,46,30],
   #[0,9,1,2,3,5,4],
   #[31,60,92],
   #[67,35,31],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨10, #[527,79,47,31],
   #[0,1,2,3,9,6,5,4],
   #[31,47,79,143],
   #[143,79,47,31],
   #[[3],[2],[1],[0]],
   #[[3],[2],[1],[0]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨10, #[527,142,126],
   #[0,9,4,5,6,1,2,3,7],
   #[227,480,252],
   #[259,227,31],
   #[[0,1],[0],[0,2]],
   #[[1],[0,1],[1,2]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows1290
