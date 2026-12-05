import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows2820

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨16, #[61895,2304,1280,768,36,20,12],
   #[0,1,6,7,12,13,14,15,8,9,10,11,2,3,4,5],
   #[4607,2304,1280,768,36864,20480,12288],
   #[33279,16895,8703,4607,2304,1280,768],
   #[[0,4],[0,5],[0,6],[0],[1],[2],[3]],
   #[[3],[4],[5],[6],[0,3],[1,3],[2,3]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨16, #[62463],
   #[0,1,2,3,4,5,6,7,8,9,12,13,14,15],
   #[16383],
   #[16383],
   #[[0]],
   #[[0]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨16, #[63488],
   #[11,12,13,14,15],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨16, #[64543],
   #[0,1,2,3,4,10,11,12,13,14,15],
   #[2047],
   #[2047],
   #[[0]],
   #[[0]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨16, #[65280],
   #[8,9,10,11,12,13,14,15],
   #[255],
   #[255],
   #[[0]],
   #[[0]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨16, #[65281],
   #[0,8,9,10,11,12,13,14,15],
   #[511],
   #[511],
   #[[0]],
   #[[0]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨16, #[65281,255],
   #[8,9,10,11,12,13,14,15,1,2,3,4,5,6,7,0],
   #[33023,65280],
   #[33023,32767],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨16, #[65408],
   #[7,8,9,10,11,12,13,14,15],
   #[511],
   #[511],
   #[[0]],
   #[[0]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨16, #[65472],
   #[6,7,8,9,10,11,12,13,14,15],
   #[1023],
   #[1023],
   #[[0]],
   #[[0]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨16, #[65479],
   #[0,1,2,6,7,8,9,10,11,12,13,14,15],
   #[8191],
   #[8191],
   #[[0]],
   #[[0]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨16, #[65481,5,3],
   #[3,6,7,8,9,10,11,12,13,14,15,2,1,0],
   #[10239,10240,12288],
   #[10239,6143,4095],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨16, #[65481,40,24,5,3],
   #[6,7,8,9,10,11,12,13,14,15,3,4,5,0,1,2],
   #[10239,5120,3072,40960,24576],
   #[34815,18431,10239,5120,3072],
   #[[0,3],[0,4],[0],[1],[2]],
   #[[2],[3],[4],[0,2],[1,2]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨16, #[65503],
   #[0,1,2,3,4,6,7,8,9,10,11,12,13,14,15],
   #[32767],
   #[32767],
   #[[0]],
   #[[0]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨16, #[65504],
   #[5,6,7,8,9,10,11,12,13,14,15],
   #[2047],
   #[2047],
   #[[0]],
   #[[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨16, #[65507],
   #[0,1,5,6,7,8,9,10,11,12,13,14,15],
   #[8191],
   #[8191],
   #[[0]],
   #[[0]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨16, #[65507,31],
   #[5,6,7,8,9,10,11,12,13,14,15,2,3,4,0,1],
   #[51199,63488],
   #[51199,16383],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨16, #[65520],
   #[4,5,6,7,8,9,10,11,12,13,14,15],
   #[4095],
   #[4095],
   #[[0]],
   #[[0]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨16, #[65521],
   #[0,4,5,6,7,8,9,10,11,12,13,14,15],
   #[8191],
   #[8191],
   #[[0]],
   #[[0]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨16, #[65521,15],
   #[0,4,5,6,7,8,9,10,11,12,13,14,15,1,2,3],
   #[8191,57345],
   #[57345,8191],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨16, #[65523],
   #[0,1,4,5,6,7,8,9,10,11,12,13,14,15],
   #[16383],
   #[16383],
   #[[0]],
   #[[0]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨16, #[65527],
   #[0,1,2,4,5,6,7,8,9,10,11,12,13,14,15],
   #[32767],
   #[32767],
   #[[0]],
   #[[0]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨16, #[65528],
   #[3,4,5,6,7,8,9,10,11,12,13,14,15],
   #[8191],
   #[8191],
   #[[0]],
   #[[0]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨16, #[65529],
   #[0,3,4,5,6,7,8,9,10,11,12,13,14,15],
   #[16383],
   #[16383],
   #[[0]],
   #[[0]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨16, #[65532],
   #[2,3,4,5,6,7,8,9,10,11,12,13,14,15],
   #[16383],
   #[16383],
   #[[0]],
   #[[0]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨16, #[65533],
   #[0,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
   #[32767],
   #[32767],
   #[[0]],
   #[[0]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨16, #[65533,3],
   #[0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,1],
   #[32767,32769],
   #[32769,32767],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨16, #[65534],
   #[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
   #[32767],
   #[32767],
   #[[0]],
   #[[0]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨16, #[65534,1],
   #[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,0],
   #[32767,32768],
   #[32768,32767],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨16, #[65535],
   #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
   #[65535],
   #[65535],
   #[[0]],
   #[[0]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨17, #[65537,129,65,33,17,9,5,3],
   #[0,1,2,3,4,5,6,7,16],
   #[257,129,65,33,17,9,5,3],
   #[257,129,65,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5],[6],[7]],
   #[[0],[1],[2],[3],[4],[5],[6],[7]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows2820
