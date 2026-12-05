import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows1950

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨12, #[3201,640,384,65,33,17,9,5,3],
   #[0,1,2,3,4,5,6,7,8,9,11,10],
   #[3201,640,384,65,33,17,9,5,3],
   #[3201,640,384,65,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5],[6],[7],[8]],
   #[[0],[1],[2],[3],[4],[5],[6],[7],[8]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨12, #[3201,640,384,65,51,10,6],
   #[10,11,4,5,7,8,9,0,6,1,2,3],
   #[147,80,48,384,652,2560,1536],
   #[2079,1055,543,275,147,80,48],
   #[[0,4,5],[0,4,6],[0,4],[0,3],[0],[1],[2]],
   #[[4],[5],[6],[3,4],[2,4],[0,2],[1,2]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨12, #[3225,640,384,5,3],
   #[3,4,10,11,7,8,9,0,1,2],
   #[159,80,48,640,384],
   #[543,287,159,80,48],
   #[[0,3],[0,4],[0],[1],[2]],
   #[[2],[3],[4],[0,2],[1,2]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨12, #[3225,640,384,89,57,5,3],
   #[10,11,3,4,7,8,9,5,6,0,1,2],
   #[543,80,48,780,652,2560,1536],
   #[2079,1055,543,275,147,80,48],
   #[[0,5],[0,6],[0],[0,3],[0,4],[1],[2]],
   #[[2],[5],[6],[2,3],[2,4],[0,2],[1,2]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨12, #[3232,640,384],
   #[5,10,11,9,8,7],
   #[39,40,48],
   #[39,23,15],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨12, #[3264,640,384],
   #[6,10,11,9,8,7],
   #[39,40,48],
   #[39,23,15],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨12, #[3321,640,384,5,3],
   #[3,4,5,6,10,11,7,8,9,0,1,2],
   #[639,320,192,2560,1536],
   #[2175,1151,639,320,192],
   #[[0,3],[0,4],[0],[1],[2]],
   #[[2],[3],[4],[0,2],[1,2]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨12, #[3327],
   #[0,1,2,3,4,5,6,7,10,11],
   #[1023],
   #[1023],
   #[[0]],
   #[[0]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨12, #[3328],
   #[8,10,11],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨12, #[3360,768,96],
   #[10,11,9,8,6,5],
   #[43,12,48],
   #[39,23,12],
   #[[0,1],[0,1,2],[1]],
   #[[0,2],[2],[0,1]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨12, #[3392,768],
   #[6,10,11,9,8],
   #[23,24],
   #[23,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨12, #[3520,960],
   #[6,7,8,10,11,9],
   #[31,39],
   #[39,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨12, #[3583],
   #[0,1,2,3,4,5,6,7,8,10,11],
   #[2047],
   #[2047],
   #[[0]],
   #[[0]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨12, #[3583,513],
   #[0,1,2,3,4,5,6,7,8,10,11,9],
   #[2047,2049],
   #[2049,2047],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨12, #[3584],
   #[9,10,11],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨12, #[3585,257,193],
   #[9,10,11,6,7,8,0],
   #[71,96,88],
   #[71,39,31],
   #[[0],[0,1],[0,2]],
   #[[0],[0,1],[0,2]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨12, #[3585,257,193,49,15],
   #[1,2,3,9,10,11,4,5,6,7,0,8],
   #[1080,3072,1792,1216,1031],
   #[2055,1031,775,199,63],
   #[[1,4],[4],[2,4],[3,4],[0,4]],
   #[[1,4],[0,1],[1,2],[1,3],[1]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨12, #[3585,385],
   #[0,9,10,11,7,8],
   #[15,49],
   #[49,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨12, #[3585,385,65,57,7],
   #[3,4,5,9,10,11,1,2,7,8,0,6],
   #[1080,1792,3072,1031,1216],
   #[2055,1031,775,199,63],
   #[[2,3],[3],[1,3],[3,4],[0,3]],
   #[[1,4],[1,2],[0,1],[1],[1,3]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨12, #[3587,387,31],
   #[9,10,11,2,3,4,7,8,0,1],
   #[775,960,824],
   #[775,199,63],
   #[[0],[0,1],[0,2]],
   #[[0],[0,1],[0,2]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨12, #[3587,387,35,31],
   #[9,10,11,2,3,4,7,8,0,1,5],
   #[775,960,1792,824],
   #[1031,775,199,63],
   #[[0,2],[0],[0,1],[0,3]],
   #[[1],[1,2],[0,1],[1,3]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨12, #[3587,387,67,35,31],
   #[2,3,4,9,10,11,0,1,7,8,5,6],
   #[248,960,2240,1216,199],
   #[2055,1031,775,199,63],
   #[[2,4],[3,4],[1,4],[4],[0,4]],
   #[[3,4],[2,3],[0,3],[1,3],[3]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨12, #[3587,387,114,14],
   #[0,9,10,11,7,8,4,5,6,2,3,1],
   #[2063,2097,2496,3584],
   #[2063,1551,463,62],
   #[[0],[0,3],[0,2],[0,1]],
   #[[0],[0,3],[0,2],[0,1]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨12, #[3591],
   #[0,1,2,9,10,11],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨12, #[3591,455,63],
   #[9,10,11,6,7,8,3,4,5,0,1,2],
   #[3591,3640,4032],
   #[3591,455,63],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨12, #[3597,397,124],
   #[0,9,10,11,7,8,4,5,6,2,3],
   #[1551,1585,1984],
   #[1551,463,62],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨12, #[3616,416],
   #[9,10,11,7,8,5],
   #[39,56],
   #[39,31],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨12, #[3640],
   #[3,4,5,9,10,11],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨12, #[3648,448],
   #[9,10,11,7,8,6],
   #[39,56],
   #[39,31],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨12, #[3655,455,62],
   #[9,10,11,3,4,5,0,6,7,8,1,2],
   #[3271,4032,3128],
   #[3128,775,255],
   #[[2],[0,1],[0,2]],
   #[[0,2],[0,1,2],[0]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows1950
