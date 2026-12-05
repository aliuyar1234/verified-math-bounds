import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows2220

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨13, #[7711,510],
   #[0,9,10,11,12,5,6,7,8,1,2,3,4],
   #[7711,8160],
   #[7711,511],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨13, #[7711,511],
   #[0,1,2,3,4,9,10,11,12,5,6,7,8],
   #[511,7711],
   #[7711,511],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨13, #[7747,320,192],
   #[0,1,9,10,11,12,8,7,6],
   #[319,320,384],
   #[319,191,127],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨13, #[7807,320,192],
   #[0,1,2,3,4,5,9,10,11,12,8,7,6],
   #[5119,5120,6144],
   #[5119,3071,2047],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨13, #[7936],
   #[8,9,10,11,12],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨13, #[7969,161,97],
   #[0,5,8,9,10,11,12,7,6],
   #[127,131,259],
   #[259,131,127],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨13, #[7999,161,97],
   #[0,5,1,2,3,4,8,9,10,11,12,7,6],
   #[2047,2051,4099],
   #[4099,2051,2047],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨13, #[7999,191,126],
   #[0,8,9,10,11,12,7,1,2,3,4,5,6],
   #[4031,4033,8064],
   #[4159,4031,126],
   #[[0,2],[0],[0,1]],
   #[[1],[1,2],[0,1]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨13, #[8001,191],
   #[0,6,8,9,10,11,12,1,2,3,4,5,7],
   #[127,8065],
   #[8065,127],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨13, #[8064],
   #[7,8,9,10,11,12],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨13, #[8065],
   #[0,7,8,9,10,11,12],
   #[127],
   #[127],
   #[[0]],
   #[[0]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨13, #[8065,127],
   #[0,7,8,9,10,11,12,1,2,3,4,5,6],
   #[127,8065],
   #[8065,127],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨13, #[8065,127],
   #[7,8,9,10,11,12,1,2,3,4,5,6,0],
   #[4159,8128],
   #[4159,4095],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨13, #[8137,5,3],
   #[3,6,7,8,9,10,11,12,2,1,0],
   #[1279,1280,1536],
   #[1279,767,511],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨13, #[8137,40,24,5,3],
   #[6,7,8,9,10,11,12,3,4,5,0,1,2],
   #[1279,640,384,5120,3072],
   #[4351,2303,1279,640,384],
   #[[0,3],[0,4],[0],[1],[2]],
   #[[2],[3],[4],[0,2],[1,2]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨13, #[8160],
   #[5,6,7,8,9,10,11,12],
   #[255],
   #[255],
   #[[0]],
   #[[0]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨13, #[8161],
   #[0,5,6,7,8,9,10,11,12],
   #[511],
   #[511],
   #[[0]],
   #[[0]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨13, #[8163,18,10,6],
   #[0,5,6,7,8,9,10,11,12,4,3,2,1],
   #[4607,4608,5120,6144],
   #[4607,2559,1535,1023],
   #[[0],[0,3],[0,2],[0,1]],
   #[[0],[0,3],[0,2],[0,1]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨13, #[8176],
   #[4,5,6,7,8,9,10,11,12],
   #[511],
   #[511],
   #[[0]],
   #[[0]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨13, #[8177],
   #[0,4,5,6,7,8,9,10,11,12],
   #[1023],
   #[1023],
   #[[0]],
   #[[0]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨13, #[8177,3],
   #[0,4,5,6,7,8,9,10,11,12,1],
   #[1023,1025],
   #[1025,1023],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨13, #[8178,11,6],
   #[0,3,4,5,6,7,8,9,10,11,12,2,1],
   #[6140,4099,6144],
   #[4099,2051,2047],
   #[[1],[1,2],[0,1]],
   #[[0,2],[0],[0,1]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨13, #[8178,11,7],
   #[0,4,5,6,7,8,9,10,11,12,1,3,2],
   #[2046,3073,5121],
   #[5119,3071,2046],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨13, #[8179,10,6],
   #[0,4,5,6,7,8,9,10,11,12,3,2,1],
   #[5119,5120,6144],
   #[5119,3071,2047],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨13, #[8184],
   #[3,4,5,6,7,8,9,10,11,12],
   #[1023],
   #[1023],
   #[[0]],
   #[[0]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨13, #[8185],
   #[0,3,4,5,6,7,8,9,10,11,12],
   #[2047],
   #[2047],
   #[[0]],
   #[[0]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨13, #[8185,3],
   #[0,3,4,5,6,7,8,9,10,11,12,1],
   #[2047,2049],
   #[2049,2047],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨13, #[8185,5],
   #[0,3,4,5,6,7,8,9,10,11,12,2],
   #[2047,2049],
   #[2049,2047],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨13, #[8185,5,3],
   #[0,3,4,5,6,7,8,9,10,11,12,2,1],
   #[2047,2049,4097],
   #[4097,2049,2047],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨13, #[8185,5,3],
   #[3,4,5,6,7,8,9,10,11,12,2,1,0],
   #[5119,5120,6144],
   #[5119,3071,2047],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows2220
