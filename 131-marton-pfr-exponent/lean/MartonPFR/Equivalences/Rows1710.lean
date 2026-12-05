import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows1710

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨11, #[2017,3],
   #[0,5,6,7,8,9,10,1],
   #[127,129],
   #[129,127],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨11, #[2019,18,10,6],
   #[0,5,6,7,8,9,10,4,3,2,1],
   #[1151,1152,1280,1536],
   #[1151,639,383,255],
   #[[0],[0,3],[0,2],[0,1]],
   #[[0],[0,3],[0,2],[0,1]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨11, #[2021,20,12],
   #[0,5,6,7,8,9,10,4,3,2],
   #[639,640,768],
   #[639,383,255],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨11, #[2023,20,12],
   #[0,1,5,6,7,8,9,10,4,3,2],
   #[1279,1280,1536],
   #[1279,767,511],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨11, #[2032],
   #[4,5,6,7,8,9,10],
   #[127],
   #[127],
   #[[0]],
   #[[0]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨11, #[2034,11,6],
   #[0,3,4,5,6,7,8,9,10,2,1],
   #[1532,1027,1536],
   #[1027,515,511],
   #[[1],[1,2],[0,1]],
   #[[0,2],[0],[0,1]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨11, #[2034,11,7],
   #[0,4,5,6,7,8,9,10,1,3,2],
   #[510,769,1281],
   #[1279,767,510],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨11, #[2035],
   #[0,1,4,5,6,7,8,9,10],
   #[511],
   #[511],
   #[[0]],
   #[[0]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨11, #[2035,10,6],
   #[0,4,5,6,7,8,9,10,3,2,1],
   #[1279,1280,1536],
   #[1279,767,511],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨11, #[2041],
   #[0,3,4,5,6,7,8,9,10],
   #[511],
   #[511],
   #[[0]],
   #[[0]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨11, #[2041,3],
   #[0,3,4,5,6,7,8,9,10,1],
   #[511,513],
   #[513,511],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨11, #[2041,5],
   #[0,3,4,5,6,7,8,9,10,2],
   #[511,513],
   #[513,511],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨11, #[2041,5,3],
   #[3,4,5,6,7,8,9,10,2,1,0],
   #[1279,1280,1536],
   #[1279,767,511],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨11, #[2043,5],
   #[0,1,3,4,5,6,7,8,9,10,2],
   #[1023,1025],
   #[1025,1023],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨11, #[2043,6],
   #[0,3,4,5,6,7,8,9,10,2,1],
   #[1535,1536],
   #[1535,1023],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨11, #[2044],
   #[2,3,4,5,6,7,8,9,10],
   #[511],
   #[511],
   #[[0]],
   #[[0]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨11, #[2045],
   #[0,2,3,4,5,6,7,8,9,10],
   #[1023],
   #[1023],
   #[[0]],
   #[[0]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨11, #[2045,3],
   #[0,2,3,4,5,6,7,8,9,10,1],
   #[1023,1025],
   #[1025,1023],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨11, #[2045,3],
   #[2,3,4,5,6,7,8,9,10,1,0],
   #[1535,1536],
   #[1535,1023],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨11, #[2046],
   #[1,2,3,4,5,6,7,8,9,10],
   #[1023],
   #[1023],
   #[[0]],
   #[[0]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨11, #[2046,1],
   #[1,2,3,4,5,6,7,8,9,10,0],
   #[1023,1024],
   #[1024,1023],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨11, #[2047],
   #[0,1,2,3,4,5,6,7,8,9,10],
   #[2047],
   #[2047],
   #[[0]],
   #[[0]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨12, #[2049,257,129,65,33,17,9,5,3],
   #[0,1,2,3,4,5,6,7,8,11],
   #[513,257,129,65,33,17,9,5,3],
   #[513,257,129,65,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5],[6],[7],[8]],
   #[[0],[1],[2],[3],[4],[5],[6],[7],[8]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨12, #[2049,385,65,33,17,9,5,3],
   #[0,1,2,3,4,5,6,11,8,7],
   #[129,769,65,33,17,9,5,3],
   #[769,129,65,33,17,9,5,3],
   #[[1],[0],[2],[3],[4],[5],[6],[7]],
   #[[1],[0],[2],[3],[4],[5],[6],[7]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨12, #[2049,513,65,17,9,5,3],
   #[0,2,4,6,1,3,9,11],
   #[129,65,9,5,33,3,17],
   #[129,65,33,17,9,5,3],
   #[[0],[1],[4],[6],[2],[3],[5]],
   #[[0],[1],[4],[5],[2],[6],[3]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨12, #[2049,513,65,17,9,5,3],
   #[1,3,9,11,0,2,4,6],
   #[24,20,144,80,18,48,17],
   #[129,65,33,17,9,5,3],
   #[[2,6],[3,6],[5,6],[6],[0,6],[1,6],[4,6]],
   #[[3,4],[3,5],[0,3],[1,3],[3,6],[2,3],[3]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨12, #[2049,513,129,17,5],
   #[0,2,4,7,9,11],
   #[33,17,9,5,3],
   #[33,17,9,5,3],
   #[[0],[1],[2],[3],[4]],
   #[[0],[1],[2],[3],[4]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨12, #[2049,513,129,17,5],
   #[7,9,11,0,2,4],
   #[12,10,9,40,24],
   #[33,17,9,5,3],
   #[[2,3],[2,4],[2],[0,2],[1,2]],
   #[[2,3],[2,4],[2],[0,2],[1,2]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨12, #[2049,513,257,129,65,33,17,9,5,3],
   #[0,1,2,3,4,5,6,7,8,9,11],
   #[1025,513,257,129,65,33,17,9,5,3],
   #[1025,513,257,129,65,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9]],
   #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨12, #[2049,769,129,33,17,9,3],
   #[0,1,3,4,5,7,11,9,8],
   #[65,385,33,17,9,5,3],
   #[385,65,33,17,9,5,3],
   #[[1],[0],[2],[3],[4],[5],[6]],
   #[[1],[0],[2],[3],[4],[5],[6]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows1710
