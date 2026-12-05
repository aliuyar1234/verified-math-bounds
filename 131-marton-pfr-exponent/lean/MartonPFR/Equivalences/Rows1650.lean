import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows1650

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨11, #[1344],
   #[6,8,10],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨11, #[1345],
   #[0,6,8,10],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨11, #[1345,17,5],
   #[6,8,10,4,2,0],
   #[39,40,48],
   #[39,23,15],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨11, #[1348],
   #[2,6,8,10],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨11, #[1360],
   #[4,6,8,10],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨11, #[1365],
   #[0,2,4,6,8,10],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨11, #[1408],
   #[7,8,10],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨11, #[1408],
   #[8,10,7],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨11, #[1408,896],
   #[7,8,10,9],
   #[7,11],
   #[11,7],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨11, #[1409,65,23],
   #[7,8,10,1,2,4,6,0],
   #[135,192,184],
   #[135,71,63],
   #[[0],[0,1],[0,2]],
   #[[0],[0,1],[0,2]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨11, #[1409,65,23],
   #[8,10,7,2,4,1,6,0],
   #[135,192,184],
   #[135,71,63],
   #[[0],[0,1],[0,2]],
   #[[0],[0,1],[0,2]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨11, #[1472],
   #[6,7,8,10],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨11, #[1472],
   #[6,8,10,7],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨11, #[1472],
   #[7,6,8,10],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨11, #[1535],
   #[0,1,2,3,4,5,6,7,8,10],
   #[1023],
   #[1023],
   #[[0]],
   #[[0]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨11, #[1535],
   #[0,2,4,6,8,10,1,3,5,7],
   #[1023],
   #[1023],
   #[[0]],
   #[[0]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨11, #[1535],
   #[1,3,5,7,0,2,4,6,8,10],
   #[1023],
   #[1023],
   #[[0]],
   #[[0]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨11, #[1535,1023],
   #[0,1,2,3,4,5,6,7,8,10,9],
   #[1023,1535],
   #[1535,1023],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨11, #[1536],
   #[9,10],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨11, #[1537],
   #[0,9,10],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨11, #[1537,5,3],
   #[0,1,2,10,9],
   #[25,5,3],
   #[25,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨11, #[1537,129,65,33,17,9,5,3],
   #[0,1,2,3,4,5,6,7,10,9],
   #[769,129,65,33,17,9,5,3],
   #[769,129,65,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5],[6],[7]],
   #[[0],[1],[2],[3],[4],[5],[6],[7]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨11, #[1537,257,129,65,33,17,9,5,3],
   #[0,1,2,3,4,5,6,7,8,10,9],
   #[1537,257,129,65,33,17,9,5,3],
   #[1537,257,129,65,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5],[6],[7],[8]],
   #[[0],[1],[2],[3],[4],[5],[6],[7],[8]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨11, #[1537,385,65,33,17,9,5,3],
   #[0,1,2,3,4,5,6,10,9,8,7],
   #[385,1537,65,33,17,9,5,3],
   #[1537,385,65,33,17,9,5,3],
   #[[1],[0],[2],[3],[4],[5],[6],[7]],
   #[[1],[0],[2],[3],[4],[5],[6],[7]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨11, #[1537,509],
   #[0,2,3,4,5,6,7,8,9,10],
   #[769,255],
   #[769,255],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨11, #[1537,511],
   #[0,1,2,3,4,5,6,7,8,9,10],
   #[1537,511],
   #[1537,511],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨11, #[1538,259,130,66,34,18,10,6],
   #[1,2,3,4,5,6,7,10,9,8,0],
   #[385,1537,65,33,17,9,5,3],
   #[1537,385,65,33,17,9,5,3],
   #[[1],[0],[2],[3],[4],[5],[6],[7]],
   #[[1],[0],[2],[3],[4],[5],[6],[7]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨11, #[1539,259,131,99,27,7],
   #[0,1,3,4,5,6,9,10,2,7,8],
   #[195,1027,515,51,15,259],
   #[1027,515,259,195,51,15],
   #[[1],[2],[5],[0],[3],[4]],
   #[[3],[0],[1],[4],[5],[2]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨11, #[1539,259,195,35],
   #[0,1,9,10,6,7,8,5],
   #[15,67,51,131],
   #[131,67,51,15],
   #[[3],[1],[2],[0]],
   #[[3],[1],[2],[0]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨11, #[1539,387,99,19,11,7],
   #[0,1,5,6,7,8,9,10,2,3,4],
   #[195,51,15,1027,515,259],
   #[1027,515,259,195,51,15],
   #[[3],[4],[5],[0],[1],[2]],
   #[[3],[4],[5],[0],[1],[2]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows1650
