import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows1680

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨11, #[1542,390,71,38,30],
   #[0,6,1,2,3,4,7,8,9,10,5],
   #[780,204,15,1036,60],
   #[1027,771,195,51,15],
   #[[2,3],[0,2],[1,2],[2,4],[2]],
   #[[1,4],[2,4],[4],[0,4],[3,4]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨11, #[1544,264,136,72,40,24],
   #[3,4,5,6,7,8,10,9],
   #[193,33,17,9,5,3],
   #[193,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5]],
   #[[0],[1],[2],[3],[4],[5]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨11, #[1545,264,136,72,40,24,5,3],
   #[3,4,5,6,7,8,0,1,2,10,9],
   #[1601,33,17,9,5,3,320,192],
   #[1601,320,192,33,17,9,5,3],
   #[[0],[6],[7],[1],[2],[3],[4],[5]],
   #[[0],[3],[4],[5],[6],[7],[1],[2]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨11, #[1560,408,89,56],
   #[0,6,9,10,7,8,3,4,5],
   #[204,240,195,448],
   #[259,195,51,15],
   #[[2,3],[2],[1,2],[0,2]],
   #[[1,3],[1,2],[1],[0,1]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨11, #[1666,106,25,6],
   #[0,4,7,9,10,5,6,3,2,1],
   #[540,736,131,768],
   #[540,284,131,127],
   #[[0],[0,3],[2],[0,1,2]],
   #[[0],[0,2,3],[2],[0,1]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨11, #[1667,384,106,6],
   #[0,9,10,3,5,6,8,7,2,1],
   #[647,192,568,768],
   #[568,312,191,127],
   #[[2],[2,3],[0,2],[0,1,2]],
   #[[0,2],[2,3],[0],[0,1]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨11, #[1667,384,106,24,6],
   #[0,9,10,5,6,1,2,7,8,3,4],
   #[167,384,568,1536,96],
   #[1080,568,295,167,96],
   #[[2,3],[2],[0,1],[0],[4]],
   #[[3],[2,3],[1],[0,1],[4]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨11, #[1667,384,114,6],
   #[0,9,10,4,5,6,8,7,2,1],
   #[647,192,568,768],
   #[568,312,191,127],
   #[[2],[2,3],[0,2],[0,1,2]],
   #[[0,2],[2,3],[0],[0,1]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨11, #[1791],
   #[0,1,2,3,4,5,6,7,9,10],
   #[1023],
   #[1023],
   #[[0]],
   #[[0]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨11, #[1792],
   #[8,9,10],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨11, #[1793,193,57,7],
   #[8,9,10,3,4,5,6,7,1,2,0],
   #[1031,1216,1080,1792],
   #[1031,775,199,63],
   #[[0],[0,3],[0,1],[0,2]],
   #[[0],[0,2],[0,3],[0,1]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨11, #[1793,249,3],
   #[0,3,4,5,6,7,8,9,10,1],
   #[449,63,513],
   #[513,449,63],
   #[[2],[0],[1]],
   #[[1],[2],[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨11, #[1794,131,67,35,19,11,7],
   #[0,2,3,4,5,6,7,1,10,9,8],
   #[1920,193,161,145,137,133,131],
   #[1795,131,66,34,18,10,6],
   #[[0,6],[6],[1,6],[2,6],[3,6],[4,6],[5,6]],
   #[[0,1],[1,2],[1,3],[1,4],[1,5],[1,6],[1]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨11, #[1795,227],
   #[0,1,8,9,10,5,6,7],
   #[31,227],
   #[227,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨11, #[1798,198,62],
   #[8,9,10,3,4,5,6,7,1,2],
   #[775,960,824],
   #[775,199,63],
   #[[0],[0,1],[0,2]],
   #[[0],[0,1],[0,2]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨11, #[1807,143,46],
   #[0,8,9,10,7,1,2,3,5],
   #[239,241,480],
   #[271,239,30],
   #[[0,2],[0],[0,1]],
   #[[1],[1,2],[0,1]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨11, #[1807,207,62],
   #[0,8,9,10,6,7,1,2,3,4,5],
   #[463,497,1984],
   #[1551,463,62],
   #[[0,2],[0],[0,1]],
   #[[1],[1,2],[0,1]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨11, #[1920],
   #[7,8,9,10],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨11, #[1921],
   #[0,7,8,9,10],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨11, #[1921,65,33,17,9,5,3],
   #[0,1,2,3,4,5,6,10,9,8,7],
   #[1921,65,33,17,9,5,3],
   #[1921,65,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5],[6]],
   #[[0],[1],[2],[3],[4],[5],[6]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨11, #[1923,98,18,10,6],
   #[0,7,8,9,10,5,6,1,2,3,4],
   #[159,224,1152,640,384],
   #[1055,543,287,159,127],
   #[[0,2],[0,3],[0,4],[0],[0,1]],
   #[[3],[3,4],[0,3],[1,3],[2,3]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨11, #[1935,72,40,24],
   #[0,1,2,7,8,9,10,6,5,4,3],
   #[1151,1152,1280,1536],
   #[1151,639,383,255],
   #[[0],[0,3],[0,2],[0,1]],
   #[[0],[0,3],[0,2],[0,1]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨11, #[1938,81,49,10,6],
   #[7,8,9,10,0,1,2,3,4,5,6],
   #[303,1296,784,160,96],
   #[1087,575,303,160,96],
   #[[0,1],[0,2],[0],[3],[4]],
   #[[2],[0,2],[1,2],[3],[4]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨11, #[1943,80,48],
   #[0,1,2,7,8,9,10,6,5,4],
   #[639,640,768],
   #[639,383,255],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨11, #[1984],
   #[6,7,8,9,10],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨11, #[1985],
   #[0,6,7,8,9,10],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨11, #[1993,5,3],
   #[3,6,7,8,9,10,2,1,0],
   #[319,320,384],
   #[319,191,127],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨11, #[1993,40,24,5,3],
   #[6,7,8,9,10,3,4,5,0,1,2],
   #[319,160,96,1280,768],
   #[1087,575,319,160,96],
   #[[0,3],[0,4],[0],[1],[2]],
   #[[2],[3],[4],[0,2],[1,2]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨11, #[2015,33],
   #[0,1,2,3,4,6,7,8,9,10,5],
   #[1023,1025],
   #[1025,1023],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨11, #[2017],
   #[0,5,6,7,8,9,10],
   #[127],
   #[127],
   #[[0]],
   #[[0]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows1680
