import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows1200

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨9, #[497],
   #[0,4,5,6,7,8],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨9, #[497,5,3],
   #[4,5,6,7,8,2,1,0],
   #[159,160,192],
   #[159,95,63],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨9, #[498,11,6],
   #[0,3,4,5,6,7,8,2,1],
   #[380,259,384],
   #[259,131,127],
   #[[1],[1,2],[0,1]],
   #[[0,2],[0],[0,1]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨9, #[498,11,7],
   #[0,4,5,6,7,8,1,3,2],
   #[126,193,321],
   #[319,191,126],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨9, #[499,10,6],
   #[0,4,5,6,7,8,3,2,1],
   #[319,320,384],
   #[319,191,127],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨9, #[499,11],
   #[0,1,4,5,6,7,8,3],
   #[127,131],
   #[131,127],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨9, #[499,11,6],
   #[0,4,5,6,7,8,3,2,1],
   #[319,321,384],
   #[319,191,126],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨9, #[499,15],
   #[0,1,4,5,6,7,8,2,3],
   #[127,387],
   #[387,127],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨9, #[503,15],
   #[4,5,6,7,8,0,1,2,3],
   #[255,480],
   #[287,255],
   #[[0,1],[0]],
   #[[1],[0,1]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨9, #[504],
   #[3,4,5,6,7,8],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨9, #[505],
   #[0,3,4,5,6,7,8],
   #[127],
   #[127],
   #[[0]],
   #[[0]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨9, #[505,3],
   #[0,3,4,5,6,7,8,1],
   #[127,129],
   #[129,127],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨9, #[505,3],
   #[3,4,5,6,7,8,1,0],
   #[191,192],
   #[191,127],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨9, #[505,5],
   #[0,3,4,5,6,7,8,2],
   #[127,129],
   #[129,127],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨9, #[505,5,3],
   #[3,4,5,6,7,8,2,1,0],
   #[319,320,384],
   #[319,191,127],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨9, #[505,7],
   #[0,3,4,5,6,7,8,1,2],
   #[127,385],
   #[385,127],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨9, #[506,6],
   #[3,4,5,6,7,8,2,1],
   #[191,192],
   #[191,127],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨9, #[507,6],
   #[0,3,4,5,6,7,8,2,1],
   #[383,384],
   #[383,255],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨9, #[508],
   #[2,3,4,5,6,7,8],
   #[127],
   #[127],
   #[[0]],
   #[[0]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨9, #[509],
   #[0,2,3,4,5,6,7,8],
   #[255],
   #[255],
   #[[0]],
   #[[0]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨9, #[509,3],
   #[0,2,3,4,5,6,7,8,1],
   #[255,257],
   #[257,255],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨9, #[510],
   #[1,2,3,4,5,6,7,8],
   #[255],
   #[255],
   #[[0]],
   #[[0]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨9, #[510,1],
   #[1,2,3,4,5,6,7,8,0],
   #[255,256],
   #[256,255],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨9, #[511],
   #[0,1,2,3,4,5,6,7,8],
   #[511],
   #[511],
   #[[0]],
   #[[0]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨10, #[513,65,33,17,9,5,3],
   #[0,1,2,3,4,5,6,9],
   #[129,65,33,17,9,5,3],
   #[129,65,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5],[6]],
   #[[0],[1],[2],[3],[4],[5],[6]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨10, #[513,65,33,17,9,5,3],
   #[0,2,4,6,1,3,5,9],
   #[129,9,65,5,33,3,17],
   #[129,65,33,17,9,5,3],
   #[[0],[2],[4],[6],[1],[3],[5]],
   #[[0],[4],[1],[5],[2],[6],[3]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨10, #[513,65,33,17,9,5,3],
   #[1,3,5,9,0,2,4,6],
   #[24,144,20,80,18,48,17],
   #[129,65,33,17,9,5,3],
   #[[1,6],[3,6],[5,6],[6],[0,6],[2,6],[4,6]],
   #[[3,4],[0,3],[3,5],[1,3],[3,6],[2,3],[3]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨10, #[513,97,17,9,5,3],
   #[0,1,2,3,4,9,6,5],
   #[33,193,17,9,5,3],
   #[193,33,17,9,5,3],
   #[[1],[0],[2],[3],[4],[5]],
   #[[1],[0],[2],[3],[4],[5]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨10, #[513,97,31],
   #[0,1,2,3,4,5,6,9],
   #[129,97,31],
   #[129,97,31],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨10, #[513,129,33,17,9,5,3],
   #[0,1,2,3,4,5,7,9],
   #[129,65,33,17,9,5,3],
   #[129,65,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5],[6]],
   #[[0],[1],[2],[3],[4],[5],[6]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows1200
