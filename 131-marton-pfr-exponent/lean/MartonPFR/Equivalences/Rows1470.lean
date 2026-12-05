import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows1470

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨10, #[1008],
   #[4,5,6,7,8,9],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨10, #[1009],
   #[0,4,5,6,7,8,9],
   #[127],
   #[127],
   #[[0]],
   #[[0]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨10, #[1009,9,5,3],
   #[4,5,6,7,8,9,3,2,1,0],
   #[575,576,640,768],
   #[575,319,191,127],
   #[[0],[0,3],[0,2],[0,1]],
   #[[0],[0,3],[0,2],[0,1]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨10, #[1009,13],
   #[0,4,5,6,7,8,9,2,3],
   #[127,385],
   #[385,127],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨10, #[1010,10,6],
   #[4,5,6,7,8,9,3,2,1],
   #[319,320,384],
   #[319,191,127],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨10, #[1010,11,6],
   #[0,3,4,5,6,7,8,9,2,1],
   #[764,515,768],
   #[515,259,255],
   #[[1],[1,2],[0,1]],
   #[[0,2],[0],[0,1]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨10, #[1010,11,7],
   #[0,4,5,6,7,8,9,1,3,2],
   #[254,385,641],
   #[639,383,254],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨10, #[1011,10,6],
   #[0,4,5,6,7,8,9,3,2,1],
   #[639,640,768],
   #[639,383,255],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨10, #[1011,13],
   #[0,1,4,5,6,7,8,9,2,3],
   #[255,769],
   #[769,255],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨10, #[1013,12,3],
   #[0,4,5,6,7,8,9,1,3,2],
   #[639,768,129],
   #[639,383,129],
   #[[0],[0,1],[2]],
   #[[0],[0,1],[2]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨10, #[1016],
   #[3,4,5,6,7,8,9],
   #[127],
   #[127],
   #[[0]],
   #[[0]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨10, #[1017],
   #[0,3,4,5,6,7,8,9],
   #[255],
   #[255],
   #[[0]],
   #[[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨10, #[1017,3],
   #[0,3,4,5,6,7,8,9,1],
   #[255,257],
   #[257,255],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨10, #[1017,3],
   #[3,4,5,6,7,8,9,1,0],
   #[383,384],
   #[383,255],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨10, #[1017,5,3],
   #[3,4,5,6,7,8,9,2,1,0],
   #[639,640,768],
   #[639,383,255],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨10, #[1020],
   #[2,3,4,5,6,7,8,9],
   #[255],
   #[255],
   #[[0]],
   #[[0]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨10, #[1021],
   #[0,2,3,4,5,6,7,8,9],
   #[511],
   #[511],
   #[[0]],
   #[[0]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨10, #[1021,3],
   #[0,2,3,4,5,6,7,8,9,1],
   #[511,513],
   #[513,511],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨10, #[1021,3],
   #[2,3,4,5,6,7,8,9,1,0],
   #[767,768],
   #[767,511],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨10, #[1022],
   #[1,2,3,4,5,6,7,8,9],
   #[511],
   #[511],
   #[[0]],
   #[[0]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨10, #[1022,1],
   #[1,2,3,4,5,6,7,8,9,0],
   #[511,512],
   #[512,511],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨10, #[1023],
   #[0,1,2,3,4,5,6,7,8,9],
   #[1023],
   #[1023],
   #[[0]],
   #[[0]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨11, #[1024,1023],
   #[0,1,2,3,4,5,6,7,8,9,10],
   #[1024,1023],
   #[1024,1023],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨11, #[1025],
   #[0,10],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨11, #[1025],
   #[10,0],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨11, #[1025,33],
   #[0,5,10],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨11, #[1025,129,65,33,17,9,5,3],
   #[0,1,2,3,4,5,6,7,10],
   #[257,129,65,33,17,9,5,3],
   #[257,129,65,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5],[6],[7]],
   #[[0],[1],[2],[3],[4],[5],[6],[7]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨11, #[1025,129,65,33,17,9,5,3],
   #[0,2,4,6,10,1,3,5,7],
   #[17,257,9,129,5,65,3,33],
   #[257,129,65,33,17,9,5,3],
   #[[1],[3],[5],[7],[0],[2],[4],[6]],
   #[[4],[0],[5],[1],[6],[2],[7],[3]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨11, #[1025,129,65,33,17,9,5,3],
   #[1,3,5,7,0,2,4,6,10],
   #[272,24,144,20,80,18,48,17],
   #[257,129,65,33,17,9,5,3],
   #[[0,7],[2,7],[4,7],[6,7],[7],[1,7],[3,7],[5,7]],
   #[[0,4],[4,5],[1,4],[4,6],[2,4],[4,7],[3,4],[4]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨11, #[1025,257,65,17,5],
   #[0,2,4,6,8,10],
   #[33,17,9,5,3],
   #[33,17,9,5,3],
   #[[0],[1],[2],[3],[4]],
   #[[0],[1],[2],[3],[4]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows1470
