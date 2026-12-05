import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows3090

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨18, #[245791,15390,542,510],
   #[0,14,15,16,17,10,11,12,13,5,6,7,8,1,2,3,4,9],
   #[122911,123360,253952,130560],
   #[131103,122911,7711,511],
   #[[0,2],[0],[0,3],[0,1]],
   #[[1],[1,3],[0,1],[1,2]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨18, #[245820,15420,1020],
   #[14,15,16,17,10,11,12,13,6,7,8,9,2,3,4,5],
   #[61455,61680,65280],
   #[61455,3855,255],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨18, #[245820,15422,1022],
   #[14,15,16,17,2,3,4,5,1,10,11,12,13,6,7,8,9],
   #[255,8176,123376],
   #[123151,7951,255],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨18, #[245820,15423,1023],
   #[14,15,16,17,2,3,4,5,0,1,10,11,12,13,6,7,8,9],
   #[255,16368,246768],
   #[246543,16143,255],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨18, #[245822,15422,1020],
   #[14,15,16,17,10,11,12,13,1,6,7,8,9,2,3,4,5],
   #[123151,123376,130560],
   #[123151,7951,255],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨18, #[245823,15423,1020],
   #[14,15,16,17,10,11,12,13,0,1,6,7,8,9,2,3,4,5],
   #[246543,246768,261120],
   #[246543,16143,255],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨18, #[246272,15872],
   #[14,15,16,17,10,11,12,13,9],
   #[271,496],
   #[271,255],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨18, #[253440,15872],
   #[14,15,16,17,9,10,11,12,13],
   #[255,496],
   #[271,255],
   #[[0,1],[0]],
   #[[1],[0,1]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨18, #[253952],
   #[13,14,15,16,17],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨18, #[253953],
   #[0,13,14,15,16,17],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨18, #[253955,4098,3074,514,258,130,66,34,18,10,6],
   #[0,13,14,15,16,17,10,11,1,2,3,4,5,6,7,8,9,12],
   #[319,131328,448,65792,33024,16640,8448,4352,2304,1280,768],
   #[131135,65599,32831,16447,8255,4159,2111,1087,575,319,255],
   #[[0,1],[0,3],[0,4],[0,5],[0,6],[0,7],[0,8],[0,9],[0,10],[0],[0,2]],
   #[[9],[0,9],[9,10],[1,9],[2,9],[3,9],[4,9],[5,9],[6,9],[7,9],[8,9]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨18, #[258048],
   #[12,13,14,15,16,17],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨18, #[258111],
   #[0,1,2,3,4,5,12,13,14,15,16,17],
   #[4095],
   #[4095],
   #[[0]],
   #[[0]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨18, #[260323],
   #[0,1,5,6,7,11,12,13,14,15,16,17],
   #[4095],
   #[4095],
   #[[0]],
   #[[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨18, #[260583,1280,768,20,12],
   #[0,1,5,6,7,11,12,13,14,15,16,17,8,9,10,2,3,4],
   #[40959,20480,12288,163840,98304],
   #[139263,73727,40959,20480,12288],
   #[[0,3],[0,4],[0],[1],[2]],
   #[[2],[3],[4],[0,2],[1,2]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨18, #[261120],
   #[10,11,12,13,14,15,16,17],
   #[255],
   #[255],
   #[[0]],
   #[[0]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨18, #[261121,1021],
   #[0,10,11,12,13,14,15,16,17,2,3,4,5,6,7,8,9],
   #[511,130561],
   #[130561,511],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨18, #[261632],
   #[9,10,11,12,13,14,15,16,17],
   #[511],
   #[511],
   #[[0]],
   #[[0]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨18, #[262080],
   #[6,7,8,9,10,11,12,13,14,15,16,17],
   #[4095],
   #[4095],
   #[[0]],
   #[[0]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨18, #[262089,5,3],
   #[3,6,7,8,9,10,11,12,13,14,15,16,17,2,1,0],
   #[40959,40960,49152],
   #[40959,24575,16383],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨18, #[262089,40,24,5,3],
   #[6,7,8,9,10,11,12,13,14,15,16,17,3,4,5,0,1,2],
   #[40959,20480,12288,163840,98304],
   #[139263,73727,40959,20480,12288],
   #[[0,3],[0,4],[0],[1],[2]],
   #[[2],[3],[4],[0,2],[1,2]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨18, #[262137],
   #[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,0],
   #[65535],
   #[65535],
   #[[0]],
   #[[0]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨18, #[262137,4],
   #[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,0,2],
   #[65535,65536],
   #[65536,65535],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨18, #[262137,5],
   #[0,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,2],
   #[65535,65537],
   #[65537,65535],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨18, #[262139,5],
   #[0,1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,2],
   #[131071,131073],
   #[131073,131071],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨18, #[262140],
   #[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],
   #[65535],
   #[65535],
   #[[0]],
   #[[0]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨18, #[262141],
   #[0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],
   #[131071],
   #[131071],
   #[[0]],
   #[[0]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨18, #[262141,3],
   #[0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,1],
   #[131071,131073],
   #[131073,131071],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨18, #[262142],
   #[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],
   #[131071],
   #[131071],
   #[[0]],
   #[[0]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨18, #[262142,1],
   #[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,0],
   #[131071,131072],
   #[131072,131071],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows3090
