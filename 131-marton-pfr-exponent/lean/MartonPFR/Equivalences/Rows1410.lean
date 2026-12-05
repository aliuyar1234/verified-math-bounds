import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows1410

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨10, #[780,204,44,28],
   #[8,9,6,7,2,3,5,4],
   #[51,60,112,176],
   #[131,67,51,15],
   #[[0,3],[0,2],[0],[0,1]],
   #[[2],[2,3],[1,2],[0,2]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨10, #[784,144,112],
   #[8,9,5,6,7,4],
   #[35,48,44],
   #[35,19,15],
   #[[0],[0,1],[0,2]],
   #[[0],[0,1],[0,2]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨10, #[800,160,96],
   #[5,6,7,9,8],
   #[25,5,3],
   #[25,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨10, #[801,160,96,17,9,5,3],
   #[0,1,2,3,4,5,6,7,9,8],
   #[801,160,96,17,9,5,3],
   #[801,160,96,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5],[6]],
   #[[0],[1],[2],[3],[4],[5],[6]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨10, #[816,176,112],
   #[8,9,4,5,7,6],
   #[15,28,44],
   #[35,19,15],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨10, #[817,177,113,5,3],
   #[0,1,2,6,7,9,8,5,4],
   #[481,401,393,5,3],
   #[393,104,24,5,3],
   #[[2],[0,2],[1,2],[3],[4]],
   #[[0,1],[0,2],[0],[3],[4]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨10, #[817,177,113,9,5,3],
   #[0,1,2,3,6,7,9,8,5,4],
   #[961,801,785,9,5,3],
   #[785,208,48,9,5,3],
   #[[2],[0,2],[1,2],[3],[4],[5]],
   #[[0,1],[0,2],[0],[3],[4],[5]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨10, #[819,176,112,11,7],
   #[4,5,6,7,0,1,2,3,8,9],
   #[819,11,7,176,112],
   #[819,176,112,11,7],
   #[[0],[3],[4],[1],[2]],
   #[[0],[3],[4],[1],[2]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨10, #[832,192],
   #[8,9,7,6],
   #[11,12],
   #[11,7],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨10, #[833,53,3],
   #[6,8,9,2,4,5,1,0],
   #[135,184,192],
   #[135,71,63],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨10, #[833,53,12,3],
   #[6,8,9,4,5,3,2,1,0],
   #[263,344,96,384],
   #[263,135,95,63],
   #[[0],[0,3],[0,1],[0,1,2]],
   #[[0],[0,2],[2,3],[0,1]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨10, #[833,192,3],
   #[8,9,7,6,1,0],
   #[43,12,48],
   #[39,23,12],
   #[[0,1],[0,1,2],[1]],
   #[[0,2],[2],[0,1]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨10, #[833,192,33,27,6],
   #[8,9,3,4,0,5,6,7,1,2],
   #[83,192,48,284,768],
   #[540,284,147,83,48],
   #[[3,4],[3],[0,1],[0],[2]],
   #[[3],[2,3],[4],[1],[0,1]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨10, #[833,192,53,3],
   #[2,4,5,8,9,7,6,1,0],
   #[344,96,263,384],
   #[263,135,95,63],
   #[[2],[2,3],[0,2],[0,1,2]],
   #[[0,2],[2,3],[0],[0,1]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨10, #[833,192,53,12,3],
   #[8,9,4,5,0,1,6,7,2,3],
   #[83,192,284,768,48],
   #[540,284,147,83,48],
   #[[2,3],[2],[0,1],[0],[4]],
   #[[3],[2,3],[1],[0,1],[4]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨10, #[833,192,57,3],
   #[3,4,5,8,9,7,6,1,0],
   #[344,96,263,384],
   #[263,135,95,63],
   #[[2],[2,3],[0,2],[0,1,2]],
   #[[0,2],[2,3],[0],[0,1]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨10, #[864,192],
   #[5,8,9,7,6],
   #[23,24],
   #[23,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨10, #[896],
   #[7,8,9],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨10, #[897],
   #[0,7,8,9],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨10, #[897,65,7],
   #[0,7,8,9,1,2,6],
   #[15,65,49],
   #[65,49,15],
   #[[1],[2],[0]],
   #[[2],[0],[1]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨10, #[897,65,33,17,9,5,3],
   #[0,1,2,3,4,5,6,9,8,7],
   #[897,65,33,17,9,5,3],
   #[897,65,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5],[6]],
   #[[0],[1],[2],[3],[4],[5],[6]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨10, #[897,65,63],
   #[0,1,2,3,4,5,7,8,9,6],
   #[449,513,63],
   #[513,449,63],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨10, #[897,113],
   #[7,8,9,4,5,6,0],
   #[71,120],
   #[71,63],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨10, #[897,125],
   #[2,3,4,5,6,7,8,9,0],
   #[480,287],
   #[287,255],
   #[[1],[0,1]],
   #[[0,1],[0]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨10, #[899,67,59,7],
   #[0,1,7,8,9,3,4,5,6,2],
   #[31,259,227,515],
   #[515,259,227,31],
   #[[3],[1],[2],[0]],
   #[[3],[1],[2],[0]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨10, #[899,99,30],
   #[0,7,8,9,5,6,2,3,4,1],
   #[527,561,960],
   #[527,463,62],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨10, #[899,115,11,7],
   #[0,1,7,8,9,4,5,6,3,2],
   #[31,227,259,515],
   #[515,259,227,31],
   #[[3],[2],[1],[0]],
   #[[3],[2],[1],[0]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨10, #[903],
   #[0,1,2,7,8,9],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨10, #[903,71,23],
   #[7,8,9,0,1,2,6,4],
   #[63,120,184],
   #[135,71,63],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨10, #[903,71,62],
   #[0,3,4,5,1,2,7,8,9,6],
   #[497,561,62],
   #[527,463,62],
   #[[1,2],[0,2],[2]],
   #[[1,2],[0,2],[2]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows1410
