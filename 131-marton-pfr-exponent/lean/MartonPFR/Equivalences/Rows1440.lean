import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows1440

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨10, #[903,71,63],
   #[7,8,9,3,4,5,0,1,2,6],
   #[455,960,504],
   #[519,455,63],
   #[[0,1],[0],[0,2]],
   #[[1],[0,1],[1,2]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨10, #[903,103,31],
   #[7,8,9,0,1,2,5,6,3,4],
   #[63,248,824],
   #[775,199,63],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨10, #[914,81,49,10,6],
   #[7,8,9,0,1,2,3,4,5,6],
   #[151,648,392,80,48],
   #[543,287,151,80,48],
   #[[0,1],[0,2],[0],[3],[4]],
   #[[2],[0,2],[1,2],[3],[4]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨10, #[920],
   #[3,4,7,8,9],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨10, #[924,61],
   #[0,5,7,8,9,2,3,4],
   #[252,227],
   #[227,31],
   #[[1],[0,1]],
   #[[0,1],[0]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨10, #[960],
   #[6,7,8,9],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨10, #[961],
   #[0,6,7,8,9],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨10, #[961,3],
   #[0,6,7,8,9,1],
   #[31,33],
   #[33,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨10, #[961,5,3],
   #[6,7,8,9,2,1,0],
   #[79,80,96],
   #[79,47,31],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨10, #[961,33,31],
   #[0,6,7,8,9,1,2,3,4,5],
   #[31,513,481],
   #[513,481,31],
   #[[1],[2],[0]],
   #[[2],[0],[1]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨10, #[961,49,9,5,3],
   #[6,7,8,9,4,5,0,1,2,3],
   #[79,112,576,320,192],
   #[527,271,143,79,63],
   #[[0,2],[0,3],[0,4],[0],[0,1]],
   #[[3],[3,4],[0,3],[1,3],[2,3]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨10, #[961,61,3],
   #[0,6,7,8,9,2,3,4,5,1],
   #[31,481,513],
   #[513,481,31],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨10, #[963],
   #[0,1,6,7,8,9],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨10, #[963,51],
   #[0,1,6,7,8,9,4,5],
   #[63,195],
   #[195,63],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨10, #[963,63],
   #[0,1,6,7,8,9,2,3,4,5],
   #[63,963],
   #[963,63],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨10, #[967,36,20,12],
   #[0,1,6,7,8,9,5,4,3,2],
   #[575,576,640,768],
   #[575,319,191,127],
   #[[0],[0,3],[0,2],[0,1]],
   #[[0],[0,3],[0,2],[0,1]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨10, #[968,40,24],
   #[6,7,8,9,5,4,3],
   #[79,80,96],
   #[79,47,31],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨10, #[969,5,3],
   #[3,6,7,8,9,2,1,0],
   #[159,160,192],
   #[159,95,63],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨10, #[969,40,24,5,3],
   #[6,7,8,9,3,4,5,0,1,2],
   #[159,80,48,640,384],
   #[543,287,159,80,48],
   #[[0,3],[0,4],[0],[1],[2]],
   #[[2],[3],[4],[0,2],[1,2]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨10, #[971,40,24],
   #[0,1,6,7,8,9,5,4,3],
   #[319,320,384],
   #[319,191,127],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨10, #[975,47,30],
   #[0,6,7,8,9,5,1,2,3,4],
   #[479,481,960],
   #[543,479,62],
   #[[0,2],[0],[0,1]],
   #[[1],[1,2],[0,1]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨10, #[988,61],
   #[0,5,6,7,8,9,2,3,4],
   #[508,451],
   #[451,63],
   #[[1],[0,1]],
   #[[0,1],[0]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨10, #[990,63],
   #[0,5,6,7,8,9,1,2,3,4],
   #[1020,963],
   #[963,63],
   #[[1],[0,1]],
   #[[0,1],[0]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨10, #[992],
   #[5,6,7,8,9],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨10, #[993],
   #[0,5,6,7,8,9],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨10, #[993,3],
   #[0,5,6,7,8,9,1],
   #[63,65],
   #[65,63],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨10, #[993,5,3],
   #[5,6,7,8,9,2,1,0],
   #[159,160,192],
   #[159,95,63],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨10, #[993,9,5,3],
   #[5,6,7,8,9,3,2,1,0],
   #[287,288,320,384],
   #[287,159,95,63],
   #[[0],[0,3],[0,2],[0,1]],
   #[[0],[0,3],[0,2],[0,1]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨10, #[993,17,15],
   #[0,5,6,7,8,9,1,2,3,4],
   #[63,513,449],
   #[513,449,63],
   #[[1],[2],[0]],
   #[[2],[0],[1]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨10, #[1007],
   #[0,1,2,3,5,6,7,8,9],
   #[511],
   #[511],
   #[[0]],
   #[[0]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows1440
