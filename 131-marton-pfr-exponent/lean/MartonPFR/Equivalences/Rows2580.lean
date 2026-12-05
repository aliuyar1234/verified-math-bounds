import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows2580

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨15, #[17749],
   #[0,2,4,6,8,10,14],
   #[127],
   #[127],
   #[[0]],
   #[[0]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨15, #[18424],
   #[3,4,5,6,7,8,9,10,14],
   #[511],
   #[511],
   #[[0]],
   #[[0]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨15, #[18425,5,3],
   #[3,4,5,6,7,8,9,10,14,2,1,0],
   #[2559,2560,3072],
   #[2559,1535,1023],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨15, #[18943,10751,6655,1280,768],
   #[0,1,2,3,4,5,6,7,11,12,13,14,8,9,10],
   #[6655,5631,5119,20480,12288],
   #[17407,9215,5119,2560,1536],
   #[[2,3],[2,4],[2],[0,2],[1,2]],
   #[[2,3],[2,4],[2],[0,2],[1,2]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨15, #[19456,11264,7168],
   #[12,13,14,11,10],
   #[28,26,25],
   #[25,5,3],
   #[[2],[0,2],[1,2]],
   #[[0,1],[0,2],[0]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨15, #[19967,11775,7679],
   #[0,1,2,3,4,5,6,7,8,10,11,14,13,12],
   #[4095,6143,10239],
   #[10239,6143,4095],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨15, #[20472,10240,6144],
   #[3,4,5,6,7,8,9,10,14,13,12,11],
   #[2559,2560,3072],
   #[2559,1535,1023],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨15, #[20473,10240,6144,5,3],
   #[3,4,5,6,7,8,9,10,14,11,12,13,0,1,2],
   #[5119,2560,1536,20480,12288],
   #[17407,9215,5119,2560,1536],
   #[[0,3],[0,4],[0],[1],[2]],
   #[[2],[3],[4],[0,2],[1,2]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨15, #[20479,12287,8190],
   #[0,1,2,3,4,5,6,7,8,9,10,11,12,14,13],
   #[12287,20479,8190],
   #[20479,12287,8190],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨15, #[20479,12287,8191],
   #[0,1,2,3,4,5,6,7,8,9,10,11,14,13,12],
   #[8191,12287,20479],
   #[20479,12287,8191],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨15, #[20480],
   #[12,14],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨15, #[20480,12288],
   #[12,13,14],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨15, #[20481,12287],
   #[0,1,2,3,4,5,6,7,8,9,10,11,13,12,14],
   #[24577,8191],
   #[24577,8191],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨15, #[20481,12289],
   #[0,12,14,13],
   #[7,11],
   #[11,7],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨15, #[20501,1365],
   #[6,8,10,0,2,4,12,14],
   #[248,63],
   #[199,63],
   #[[0,1],[1]],
   #[[0,1],[1]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨15, #[20736],
   #[8,12,14],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨15, #[21509,341],
   #[10,12,14,4,6,8,0,2],
   #[199,248],
   #[199,63],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨15, #[21520,272,80],
   #[10,12,14,8,6,4],
   #[39,40,48],
   #[39,23,15],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨15, #[21525],
   #[0,2,4,10,12,14],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨15, #[21525,277,85],
   #[10,12,14,0,2,4,8,6],
   #[63,120,184],
   #[135,71,63],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨15, #[21568],
   #[6,10,12,14],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨15, #[21760],
   #[8,10,12,14],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨15, #[21761],
   #[0,8,10,12,14],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨15, #[21840],
   #[4,6,8,10,12,14],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨15, #[21844],
   #[2,4,6,8,10,12,14],
   #[127],
   #[127],
   #[[0]],
   #[[0]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨15, #[21845],
   #[0,2,4,6,8,10,12,14],
   #[255],
   #[255],
   #[[0]],
   #[[0]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨15, #[22528,14336],
   #[11,12,14,13],
   #[7,11],
   #[11,7],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨15, #[24576],
   #[13,14],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨15, #[24975,72,40,24],
   #[0,1,2,7,8,13,14,6,5,4,3],
   #[1151,1152,1280,1536],
   #[1151,639,383,255],
   #[[0],[0,3],[0,2],[0,1]],
   #[[0],[0,3],[0,2],[0,1]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨15, #[25186,4608,2560,1536,355,226,18,10,6],
   #[0,8,7,13,14,9,10,11,12,5,6,1,2,3,4],
   #[3640,288,160,96,3587,3588,18432,10240,6144],
   #[17923,9731,5635,3587,283,155,91,59,7],
   #[[4,6],[4,7],[4,8],[4],[0,1,4],[0,2,4],[0,3,4],[0,4],[4,5]],
   #[[3,7],[4,7],[5,7],[6,7],[3],[3,8],[0,3],[1,3],[2,3]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows2580
