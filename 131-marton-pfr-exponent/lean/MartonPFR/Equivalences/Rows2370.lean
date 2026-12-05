import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows2370

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨14, #[9216,5120,3072],
   #[10,11,12,13],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨14, #[9219,5123,3075],
   #[0,1,10,13,12,11],
   #[15,23,39],
   #[39,23,15],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨14, #[9219,5123,3075,579,323,195],
   #[0,11,12,13,7,8,9,1,10,6],
   #[393,389,387,705,673,657],
   #[657,387,80,48,10,6],
   #[[5],[2],[3,5],[4,5],[0,2],[1,2]],
   #[[1,4],[1,5],[1],[0,2],[0,3],[0]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨14, #[9288,5120,3072,40,24],
   #[10,11,12,3,4,5,13,6],
   #[201,5,3,40,24],
   #[201,40,24,5,3],
   #[[0],[3],[4],[1],[2]],
   #[[0],[3],[4],[1],[2]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨14, #[9361,3],
   #[0,4,7,10,13,1],
   #[31,33],
   #[33,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨14, #[9471,5375,3327,640,384],
   #[0,1,2,3,4,5,6,10,11,12,13,7,8,9],
   #[3327,2815,2559,10240,6144],
   #[8703,4607,2559,1280,768],
   #[[2,3],[2,4],[2],[0,2],[1,2]],
   #[[2,3],[2,4],[2],[0,2],[1,2]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨14, #[10209,6113,4065],
   #[0,5,6,7,8,9,10,13,12,11],
   #[255,383,639],
   #[639,383,255],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨14, #[10211,6115,4067,18,10,6],
   #[0,5,6,7,8,9,10,1,2,3,4,11,12,13],
   #[8447,4351,2303,1152,640,384],
   #[8447,4351,2303,1152,640,384],
   #[[0],[1],[2],[3],[4],[5]],
   #[[0],[1],[2],[3],[4],[5]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨14, #[10239,6143,4095],
   #[0,1,2,3,4,5,6,7,8,9,10,13,12,11],
   #[4095,6143,10239],
   #[10239,6143,4095],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨14, #[10240],
   #[11,13],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨14, #[10240,6144],
   #[11,12,13],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨14, #[10753,129,65,33,17,9,5,3],
   #[0,2,4,6,1,3,5,7,13,11,9],
   #[1793,129,9,65,5,33,3,17],
   #[1793,129,65,33,17,9,5,3],
   #[[0],[1],[3],[5],[7],[2],[4],[6]],
   #[[0],[1],[5],[2],[6],[3],[7],[4]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨14, #[10753,129,65,33,17,9,5,3],
   #[1,3,5,7,0,2,4,6,13,11,9],
   #[1808,24,144,20,80,18,48,17],
   #[1793,129,65,33,17,9,5,3],
   #[[0,7],[2,7],[4,7],[6,7],[7],[1,7],[3,7],[5,7]],
   #[[0,4],[4,5],[1,4],[4,6],[2,4],[4,7],[3,4],[4]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨14, #[10753,169,3],
   #[0,9,11,13,3,5,7,1],
   #[15,113,129],
   #[129,113,15],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨14, #[10883],
   #[0,1,7,9,11,13],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨14, #[10921,3],
   #[0,3,5,7,9,11,13,1],
   #[127,129],
   #[129,127],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨14, #[10923],
   #[0,1,3,5,7,9,11,13],
   #[255],
   #[255],
   #[[0]],
   #[[0]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨14, #[11264,7168],
   #[10,11,13,12],
   #[7,11],
   #[11,7],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨14, #[12032,7936],
   #[8,9,10,11,13,12],
   #[31,47],
   #[47,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨14, #[12033,7937,129,95,63],
   #[8,9,10,11,1,2,3,4,0,7,12,13,5,6],
   #[2319,1295,768,8688,4592],
   #[8688,4592,2319,1295,768],
   #[[3],[4],[0],[1],[2]],
   #[[2],[3],[4],[0],[1]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨14, #[12160,8064],
   #[7,8,9,10,11,13,12],
   #[63,95],
   #[95,63],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨14, #[12287,8191],
   #[0,1,2,3,4,5,6,7,8,9,10,11,13,12],
   #[8191,12287],
   #[12287,8191],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨14, #[12288],
   #[12,13],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨14, #[12289],
   #[0,12,13],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨14, #[12289,33,17,9,5,3],
   #[0,1,2,3,4,5,13,12],
   #[193,33,17,9,5,3],
   #[193,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5]],
   #[[0],[1],[2],[3],[4],[5]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨14, #[12289,3073,3],
   #[12,13,10,11,1,0],
   #[35,44,48],
   #[35,19,15],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨14, #[12289,3073,61,3],
   #[2,3,4,5,12,13,10,11,1,0],
   #[560,704,527,768],
   #[527,271,207,63],
   #[[2],[2,3],[1,2],[0,2]],
   #[[0,3],[0,2],[0],[0,1]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨14, #[12289,3073,961,3],
   #[6,7,8,9,12,13,10,11,1,0],
   #[560,704,527,768],
   #[527,271,207,63],
   #[[2],[2,3],[1,2],[0,2]],
   #[[0,3],[0,2],[0],[0,1]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨14, #[12289,3073,961,61,3],
   #[2,3,4,5,6,7,8,9,10,11,12,13,0,1],
   #[7168,4864,4336,4111,12288],
   #[8207,4111,3087,783,255],
   #[[3,4],[3],[0,3],[1,3],[2,3]],
   #[[1,2],[1,3],[1,4],[1],[0,1]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨14, #[12290,2050,1026,514,258,131,66,34,18,10,6],
   #[0,1,2,3,4,5,6,8,9,10,11,7,13,12],
   #[12290,1026,514,258,130,2051,66,34,18,10,6],
   #[12290,2051,1026,514,258,130,66,34,18,10,6],
   #[[0],[5],[1],[2],[3],[4],[6],[7],[8],[9],[10]],
   #[[0],[2],[3],[4],[5],[1],[6],[7],[8],[9],[10]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows2370
