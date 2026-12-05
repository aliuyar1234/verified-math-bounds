import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows2760

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨16, #[40960],
   #[13,15],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨16, #[40960,24576],
   #[13,14,15],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨16, #[40961,2731],
   #[0,1,3,5,7,9,11,13,15],
   #[385,127],
   #[385,127],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨16, #[40965,2565,85],
   #[4,6,0,2,13,15,9,11],
   #[60,204,15],
   #[195,51,15],
   #[[1,2],[0,2],[2]],
   #[[1,2],[0,2],[2]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨16, #[40965,2565,85],
   #[13,15,9,11,4,6,0,2],
   #[195,204,240],
   #[195,51,15],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨16, #[41120],
   #[5,7,13,15],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨16, #[43041,545,160],
   #[0,11,13,15,9,7,5],
   #[79,81,96],
   #[79,47,30],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨16, #[43051,555,170],
   #[0,11,13,15,9,1,3,5,7],
   #[239,241,480],
   #[271,239,30],
   #[[0,2],[0],[0,1]],
   #[[1],[1,2],[0,1]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨16, #[43137,555],
   #[0,7,11,13,15,1,3,5,9],
   #[31,481],
   #[481,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨16, #[43178],
   #[1,3,5,7,11,13,15],
   #[127],
   #[127],
   #[[0]],
   #[[0]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨16, #[43520],
   #[9,11,13,15],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨16, #[43521,171],
   #[0,9,11,13,15,1,3,5,7],
   #[31,481],
   #[481,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨16, #[43605],
   #[0,2,4,6,9,11,13,15],
   #[255],
   #[255],
   #[[0]],
   #[[0]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨16, #[43605],
   #[9,11,13,15,0,2,4,6],
   #[255],
   #[255],
   #[[0]],
   #[[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨16, #[49152],
   #[14,15],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨16, #[49159,71,63],
   #[3,4,5,0,1,2,14,15,6],
   #[248,312,63],
   #[263,199,63],
   #[[1,2],[0,2],[2]],
   #[[1,2],[0,2],[2]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨16, #[49167,79,47,31],
   #[0,1,2,3,14,15,6,5,4],
   #[63,79,143,271],
   #[271,143,79,63],
   #[[3],[2],[1],[0]],
   #[[3],[2],[1],[0]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨16, #[49280,14464,1920],
   #[11,12,13,8,9,10,14,15,7],
   #[448,263,312],
   #[263,199,63],
   #[[1],[0,1],[1,2]],
   #[[0,1],[0],[0,2]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨16, #[49287,14464,1920,71,63],
   #[8,9,10,11,12,13,7,0,1,2,3,4,5,6,14,15],
   #[50112,120,71,9088,8064],
   #[50055,9088,8064,71,63],
   #[[0,2],[3],[4],[2],[1,2]],
   #[[0,3],[3,4],[3],[1],[2]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨16, #[49928],
   #[3,8,9,14,15],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨16, #[49934],
   #[1,2,3,8,9,14,15],
   #[127],
   #[127],
   #[[0]],
   #[[0]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨16, #[50915,9216,5120,3072,18,10,6],
   #[0,5,6,7,9,14,15,10,11,12,13,1,2,3,4],
   #[2303,1152,640,384,18432,10240,6144],
   #[16639,8447,4351,2303,1152,640,384],
   #[[0,4],[0,5],[0,6],[0],[1],[2],[3]],
   #[[3],[4],[5],[6],[0,3],[1,3],[2,3]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨16, #[50915,9216,5120,3072,482,18,10,6],
   #[0,9,14,15,5,6,7,10,11,12,13,8,1,2,3,4],
   #[4351,1152,640,384,6256,36864,20480,12288],
   #[33023,16639,8447,4351,2191,1152,640,384],
   #[[0,5],[0,6],[0,7],[0],[0,4],[1],[2],[3]],
   #[[3],[5],[6],[7],[3,4],[0,3],[1,3],[2,3]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨16, #[50975,9216,5120,3072,144,80,48],
   #[0,1,2,3,8,9,14,15,10,11,12,13,4,5,6,7],
   #[4607,2304,1280,768,36864,20480,12288],
   #[33279,16895,8703,4607,2304,1280,768],
   #[[0,4],[0,5],[0,6],[0],[1],[2],[3]],
   #[[3],[4],[5],[6],[0,3],[1,3],[2,3]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨16, #[51072,10112,6016,3968],
   #[7,8,9,10,14,15,13,12,11],
   #[63,79,143,271],
   #[271,143,79,63],
   #[[3],[2],[1],[0]],
   #[[3],[2],[1],[0]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨16, #[51087,10112,6016,3968,79,47,31],
   #[7,8,9,10,11,12,13,0,1,2,3,4,5,6,14,15],
   #[51087,79,47,31,10112,6016,3968],
   #[51087,10112,6016,3968,79,47,31],
   #[[0],[4],[5],[6],[1],[2],[3]],
   #[[0],[4],[5],[6],[1],[2],[3]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨16, #[57343,8193],
   #[0,1,2,3,4,5,6,7,8,9,10,11,12,14,15,13],
   #[32767,32769],
   #[32769,32767],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨16, #[57344],
   #[13,14,15],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨16, #[57351,4100,2052,1028,516,260,132,68,20],
   #[0,1,13,15,14,7,9,11,2,4,6,8,10,12],
   #[287,8448,384,4352,320,2304,288,1280,768],
   #[8223,4127,2079,1055,543,287,159,95,63],
   #[[0,1],[0,3],[0,5],[0,7],[0,8],[0],[0,2],[0,4],[0,6]],
   #[[5],[0,5],[5,6],[1,5],[5,7],[2,5],[5,8],[3,5],[4,5]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨16, #[57351,4100,2052,1028,516,260,132,68,20],
   #[0,14,1,13,15,2,4,6,8,10,12,7,9,11],
   #[63,1056,8224,544,4128,288,2080,160,96],
   #[8223,4127,2079,1055,543,287,159,95,63],
   #[[0,2],[0,4],[0,6],[0,1],[0,3],[0,5],[0,7],[0,8],[0]],
   #[[8],[3,8],[0,8],[4,8],[1,8],[5,8],[2,8],[6,8],[7,8]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows2760
