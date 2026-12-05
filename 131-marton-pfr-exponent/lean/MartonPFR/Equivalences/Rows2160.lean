import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows2160

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨13, #[4609,2561,1536],
   #[0,11,12,9,10],
   #[13,11,24],
   #[19,11,6],
   #[[1,2],[1],[0,1]],
   #[[1,2],[1],[0,1]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨13, #[4609,2561,1537,289,161,97],
   #[10,11,12,6,7,8,0,9,5],
   #[196,194,193,352,336,328],
   #[328,193,40,24,5,3],
   #[[5],[2],[3,5],[4,5],[0,2],[1,2]],
   #[[1,4],[1,5],[1],[0,2],[0,3],[0]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨13, #[4639,2591,1567,510],
   #[0,9,5,6,7,8,1,2,3,4,12,11,10],
   #[1987,3011,5059,1020],
   #[4159,2111,1087,1020],
   #[[2,3],[1,3],[0,3],[3]],
   #[[2,3],[1,3],[0,3],[3]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨13, #[4680],
   #[3,6,9,12],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨13, #[4681],
   #[0,3,6,9,12],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨13, #[4704,2656,1632,320,192],
   #[10,11,12,6,7,8,9,5],
   #[204,202,201,40,24],
   #[201,40,24,5,3],
   #[[2],[3],[4],[0,2],[1,2]],
   #[[0,3],[0,4],[0],[1],[2]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨13, #[4993,2945,1920],
   #[0,7,8,9,10,12,11],
   #[47,79,30],
   #[79,47,30],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨13, #[5104,3056,2032],
   #[4,5,6,7,8,9,12,11,10],
   #[127,191,319],
   #[319,191,127],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨13, #[5105,3057,2032],
   #[0,4,5,6,7,8,9,10,12,11],
   #[383,639,254],
   #[639,383,254],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨13, #[5105,3057,2033,9,5,3],
   #[4,5,6,7,8,9,0,1,2,3,10,11,12],
   #[4223,2175,1151,576,320,192],
   #[4223,2175,1151,576,320,192],
   #[[0],[1],[2],[3],[4],[5]],
   #[[0],[1],[2],[3],[4],[5]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨13, #[5119,3070,2046],
   #[0,12,1,2,3,4,5,6,7,8,9,11,10],
   #[2047,4092,6140],
   #[4099,2051,2047],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨13, #[5119,3071,2046],
   #[0,1,2,3,4,5,6,7,8,9,10,12,11],
   #[3071,5119,2046],
   #[5119,3071,2046],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨13, #[5120,3072],
   #[10,11,12],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨13, #[5121,3071],
   #[0,1,2,3,4,5,6,7,8,9,11,10,12],
   #[6145,2047],
   #[6145,2047],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨13, #[5121,3073],
   #[0,10,12,11],
   #[7,11],
   #[11,7],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨13, #[5376],
   #[8,10,12],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨13, #[5377,85],
   #[8,10,12,2,4,6,0],
   #[71,120],
   #[71,63],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨13, #[5377,129,65,33,17,9,5,3],
   #[0,2,4,6,1,3,5,7,12,10,8],
   #[1793,129,9,65,5,33,3,17],
   #[1793,129,65,33,17,9,5,3],
   #[[0],[1],[3],[5],[7],[2],[4],[6]],
   #[[0],[1],[5],[2],[6],[3],[7],[4]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨13, #[5377,129,65,33,17,9,5,3],
   #[1,3,5,7,0,2,4,6,12,10,8],
   #[1808,24,144,20,80,18,48,17],
   #[1793,129,65,33,17,9,5,3],
   #[[0,7],[2,7],[4,7],[6,7],[7],[1,7],[3,7],[5,7]],
   #[[0,4],[4,5],[1,4],[4,6],[2,4],[4,7],[3,4],[4]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨13, #[5441],
   #[0,6,8,10,12],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨13, #[5461],
   #[0,2,4,6,8,10,12],
   #[127],
   #[127],
   #[[0]],
   #[[0]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨13, #[5632,3584],
   #[9,10,12,11],
   #[7,11],
   #[11,7],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨13, #[6143],
   #[0,1,2,3,4,5,6,7,8,9,10,12],
   #[4095],
   #[4095],
   #[[0]],
   #[[0]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨13, #[6144],
   #[11,12],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨13, #[6145,1025,513,257,129,33,17,9,5,3],
   #[0,1,2,3,4,5,7,8,9,10,12,11],
   #[3073,513,257,129,65,33,17,9,5,3],
   #[3073,513,257,129,65,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9]],
   #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨13, #[6145,1025,513,257,129,65,33,17,9,5,3],
   #[0,1,2,3,4,5,6,7,8,9,10,12,11],
   #[6145,1025,513,257,129,65,33,17,9,5,3],
   #[6145,1025,513,257,129,65,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10]],
   #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨13, #[6145,2047],
   #[0,1,2,3,4,5,6,7,8,9,10,11,12],
   #[6145,2047],
   #[6145,2047],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨13, #[6147,18,10,6],
   #[0,1,2,3,4,12,11],
   #[99,18,10,6],
   #[99,18,10,6],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨13, #[6147,386,66,34,18,10,6],
   #[0,1,2,3,4,5,6,8,7,12,11],
   #[1539,386,66,34,18,10,6],
   #[1539,386,66,34,18,10,6],
   #[[0],[1],[2],[3],[4],[5],[6]],
   #[[0],[1],[2],[3],[4],[5],[6]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨13, #[6147,1026,258,66,34,18,10,6],
   #[0,1,2,3,4,5,6,8,10,12,11],
   #[1539,258,130,66,34,18,10,6],
   #[1539,258,130,66,34,18,10,6],
   #[[0],[1],[2],[3],[4],[5],[6],[7]],
   #[[0],[1],[2],[3],[4],[5],[6],[7]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows2160
