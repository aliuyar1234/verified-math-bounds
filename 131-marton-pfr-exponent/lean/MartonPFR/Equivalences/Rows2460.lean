import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows2460

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨14, #[16257,127],
   #[7,8,9,10,11,12,13,1,2,3,4,5,6,0],
   #[8319,16256],
   #[8319,8191],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨14, #[16274,81,49,10,6],
   #[7,8,9,10,11,12,13,0,1,2,3,4,5,6],
   #[2431,10368,6272,1280,768],
   #[8703,4607,2431,1280,768],
   #[[0,1],[0,2],[0],[3],[4]],
   #[[2],[0,2],[1,2],[3],[4]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨14, #[16320],
   #[6,7,8,9,10,11,12,13],
   #[255],
   #[255],
   #[[0]],
   #[[0]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨14, #[16321],
   #[0,6,7,8,9,10,11,12,13],
   #[511],
   #[511],
   #[[0]],
   #[[0]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨14, #[16327],
   #[0,1,2,6,7,8,9,10,11,12,13],
   #[2047],
   #[2047],
   #[[0]],
   #[[0]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨14, #[16329,5,3],
   #[3,6,7,8,9,10,11,12,13,2,1,0],
   #[2559,2560,3072],
   #[2559,1535,1023],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨14, #[16329,40,24,5,3],
   #[6,7,8,9,10,11,12,13,3,4,5,0,1,2],
   #[2559,1280,768,10240,6144],
   #[8703,4607,2559,1280,768],
   #[[0,3],[0,4],[0],[1],[2]],
   #[[2],[3],[4],[0,2],[1,2]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨14, #[16335,40,24],
   #[0,1,2,6,7,8,9,10,11,12,13,5,4,3],
   #[10239,10240,12288],
   #[10239,6143,4095],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨14, #[16353],
   #[0,5,6,7,8,9,10,11,12,13],
   #[1023],
   #[1023],
   #[[0]],
   #[[0]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨14, #[16369,15],
   #[0,4,5,6,7,8,9,10,11,12,13,1,2,3],
   #[2047,14337],
   #[14337,2047],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨14, #[16370,11,7],
   #[0,4,5,6,7,8,9,10,11,12,13,1,3,2],
   #[4094,6145,10241],
   #[10239,6143,4094],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨14, #[16376],
   #[3,4,5,6,7,8,9,10,11,12,13],
   #[2047],
   #[2047],
   #[[0]],
   #[[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨14, #[16377],
   #[0,3,4,5,6,7,8,9,10,11,12,13],
   #[4095],
   #[4095],
   #[[0]],
   #[[0]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨14, #[16377,3],
   #[0,3,4,5,6,7,8,9,10,11,12,13,1],
   #[4095,4097],
   #[4097,4095],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨14, #[16377,5],
   #[0,3,4,5,6,7,8,9,10,11,12,13,2],
   #[4095,4097],
   #[4097,4095],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨14, #[16377,5,3],
   #[0,3,4,5,6,7,8,9,10,11,12,13,2,1],
   #[4095,4097,8193],
   #[8193,4097,4095],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨14, #[16377,5,3],
   #[3,4,5,6,7,8,9,10,11,12,13,2,1,0],
   #[10239,10240,12288],
   #[10239,6143,4095],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨14, #[16379,5],
   #[0,1,3,4,5,6,7,8,9,10,11,12,13,2],
   #[8191,8193],
   #[8193,8191],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨14, #[16380],
   #[2,3,4,5,6,7,8,9,10,11,12,13],
   #[4095],
   #[4095],
   #[[0]],
   #[[0]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨14, #[16381],
   #[0,2,3,4,5,6,7,8,9,10,11,12,13],
   #[8191],
   #[8191],
   #[[0]],
   #[[0]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨14, #[16381],
   #[2,3,4,5,6,7,8,9,10,11,12,13,0],
   #[8191],
   #[8191],
   #[[0]],
   #[[0]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨14, #[16381,3],
   #[0,2,3,4,5,6,7,8,9,10,11,12,13,1],
   #[8191,8193],
   #[8193,8191],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨14, #[16381,3],
   #[2,3,4,5,6,7,8,9,10,11,12,13,1,0],
   #[12287,12288],
   #[12287,8191],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨14, #[16382],
   #[1,2,3,4,5,6,7,8,9,10,11,12,13],
   #[8191],
   #[8191],
   #[[0]],
   #[[0]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨14, #[16382,1],
   #[1,2,3,4,5,6,7,8,9,10,11,12,13,0],
   #[8191,8192],
   #[8192,8191],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨14, #[16383],
   #[0,1,2,3,4,5,6,7,8,9,10,11,12,13],
   #[16383],
   #[16383],
   #[[0]],
   #[[0]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨15, #[16384,16381],
   #[2,3,4,5,6,7,8,9,10,11,12,13,0,14],
   #[8192,8191],
   #[8192,8191],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨15, #[16385,4097,1025,257,129,33],
   #[0,8,10,12,14,5,7],
   #[17,9,5,3,65,33],
   #[65,33,17,9,5,3],
   #[[4],[5],[0],[1],[2],[3]],
   #[[2],[3],[4],[5],[0],[1]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨15, #[16385,4097,1025,257,129,33],
   #[5,7,0,8,10,12,14],
   #[68,36,20,12,6,5],
   #[65,33,17,9,5,3],
   #[[0,5],[1,5],[2,5],[3,5],[5],[4,5]],
   #[[0,4],[1,4],[2,4],[3,4],[4,5],[4]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨15, #[16385,4097,1025,257,129,65,33,17,9,5,3],
   #[0,2,4,6,8,10,12,14,1,3,5,7],
   #[129,65,33,17,2049,9,1025,5,513,3,257],
   #[2049,1025,513,257,129,65,33,17,9,5,3],
   #[[4],[6],[8],[10],[0],[1],[2],[3],[5],[7],[9]],
   #[[4],[5],[6],[7],[0],[8],[1],[9],[2],[10],[3]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows2460
