import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows1350

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨10, #[560,304,240],
   #[6,7,4,5,9,8],
   #[28,44,15],
   #[35,19,15],
   #[[1,2],[0,2],[2]],
   #[[1,2],[0,2],[2]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨10, #[561,288,160,96,9,5,3],
   #[5,6,7,8,0,1,2,3,9,4],
   #[785,9,5,3,144,80,48],
   #[785,144,80,48,9,5,3],
   #[[0],[4],[5],[6],[1],[2],[3]],
   #[[0],[4],[5],[6],[1],[2],[3]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨10, #[561,305,9,5,3],
   #[0,1,2,3,8,9,5,4],
   #[225,209,9,5,3],
   #[209,48,9,5,3],
   #[[1],[0,1],[2],[3],[4]],
   #[[0,1],[0],[2],[3],[4]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨10, #[561,305,177,113,9,5,3],
   #[6,7,8,9,0,1,2,3,5,4],
   #[792,788,786,785,144,80,48],
   #[785,144,80,48,9,5,3],
   #[[3],[4],[5],[6],[0,3],[1,3],[2,3]],
   #[[0,4],[0,5],[0,6],[0],[1],[2],[3]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨10, #[561,305,241,9,5,3],
   #[0,1,2,3,8,9,7,6,5,4],
   #[801,785,961,9,5,3],
   #[785,208,48,9,5,3],
   #[[1],[1,2],[0,1],[3],[4],[5]],
   #[[0,2],[0],[0,1],[3],[4],[5]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨10, #[563,307,179,115,11,6],
   #[0,6,7,8,9,1,2,3,5,4],
   #[817,809,805,803,161,96],
   #[803,161,96,18,10,6],
   #[[3],[4],[5],[0,3],[1,3],[2,3]],
   #[[0,3],[0,4],[0,5],[0],[1],[2]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨10, #[563,307,243,11,7],
   #[6,7,8,9,0,1,2,3,4,5],
   #[824,820,819,176,112],
   #[819,176,112,11,7],
   #[[2],[3],[4],[0,2],[1,2]],
   #[[0,3],[0,4],[0],[1],[2]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨10, #[568,312],
   #[3,4,5,9,8],
   #[15,23],
   #[23,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨10, #[568,312,248],
   #[3,4,5,6,7,9,8],
   #[39,71,31],
   #[71,39,31],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨10, #[569,313,5,3],
   #[3,4,5,9,8,2,1,0],
   #[143,151,160,192],
   #[143,79,47,24],
   #[[0],[0,3],[0,2],[0,1]],
   #[[0],[0,3],[0,2],[0,1]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨10, #[569,313,249,5,3],
   #[3,4,5,6,7,8,9,0,1,2],
   #[199,167,159,640,384],
   #[543,287,159,88,56],
   #[[2,3],[2,4],[2],[0,2],[1,2]],
   #[[2,3],[2,4],[2],[0,2],[1,2]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨10, #[575,318],
   #[0,9,1,2,3,4,5,8],
   #[127,252],
   #[131,127],
   #[[0,1],[0]],
   #[[1],[0,1]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨10, #[575,318,254],
   #[0,9,1,2,3,4,5,6,7,8],
   #[127,636,508],
   #[515,387,127],
   #[[0,1],[0,2],[0]],
   #[[2],[0,2],[1,2]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨10, #[576,320,192],
   #[6,7,8,9],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨10, #[577,320,192],
   #[0,6,7,8,9],
   #[19,10,6],
   #[19,10,6],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨10, #[608,352,224],
   #[7,8,9,6,5],
   #[28,26,25],
   #[25,5,3],
   #[[2],[0,2],[1,2]],
   #[[0,1],[0,2],[0]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨10, #[609,352,224],
   #[0,9,5,6,8,7],
   #[15,28,44],
   #[35,19,15],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨10, #[609,353,224],
   #[0,5,6,7,9,8],
   #[23,39,14],
   #[39,23,14],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨10, #[625,352,224,9,5,3],
   #[0,1,2,3,7,8,6,5,9,4],
   #[961,224,208,9,5,3],
   #[785,208,48,9,5,3],
   #[[0,2],[2],[1,2],[3],[4],[5]],
   #[[0,1],[1,2],[1],[3],[4],[5]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨10, #[625,369,240],
   #[0,4,5,6,7,9,8],
   #[47,79,30],
   #[79,47,30],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨10, #[627,242,6],
   #[0,9,4,5,6,7,2,1],
   #[159,188,192],
   #[159,95,35],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨10, #[627,242,10,6],
   #[0,9,4,5,6,7,3,2,1],
   #[287,316,320,384],
   #[287,159,95,35],
   #[[0],[0,3],[0,2],[0,1]],
   #[[0],[0,3],[0,2],[0,1]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨10, #[627,370,242],
   #[0,9,1,4,5,6,8,7],
   #[63,124,188],
   #[131,67,63],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨10, #[627,370,242,10,6],
   #[0,9,7,8,4,5,6,1,2,3],
   #[243,248,244,640,384],
   #[627,371,243,11,7],
   #[[0,3],[0,4],[0],[0,1],[0,2]],
   #[[2],[2,3],[2,4],[0,2],[1,2]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨10, #[633,248],
   #[0,9,3,4,5,6,7],
   #[63,124],
   #[67,63],
   #[[0,1],[0]],
   #[[1],[0,1]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨10, #[633,377,248],
   #[0,3,4,5,6,7,9,8],
   #[95,159,62],
   #[159,95,62],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨10, #[636,380,252],
   #[2,3,4,5,6,9,8,7],
   #[63,95,159],
   #[159,95,63],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨10, #[639,271,142],
   #[0,4,5,6,9,8,1,2,3,7],
   #[479,481,960],
   #[543,479,62],
   #[[0,2],[0],[0,1]],
   #[[1],[1,2],[0,1]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨10, #[639,383,254],
   #[0,1,2,3,4,5,6,7,9,8],
   #[383,639,254],
   #[639,383,254],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨10, #[639,383,255],
   #[0,1,2,3,4,5,6,9,8,7],
   #[255,383,639],
   #[639,383,255],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows1350
