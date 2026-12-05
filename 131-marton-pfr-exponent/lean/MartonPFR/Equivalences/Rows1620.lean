import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows1620

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨11, #[1056,288,160],
   #[8,10,5,7],
   #[6,5,12],
   #[9,5,3],
   #[[1,2],[1],[0,1]],
   #[[1,2],[1],[0,1]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨11, #[1056,544,288,160,96],
   #[5,6,7,8,9,10],
   #[33,17,9,5,3],
   #[33,17,9,5,3],
   #[[0],[1],[2],[3],[4]],
   #[[0],[1],[2],[3],[4]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨11, #[1056,544,288,160,96],
   #[5,7,9,6,8,10],
   #[33,5,17,3,9],
   #[33,17,9,5,3],
   #[[0],[2],[4],[1],[3]],
   #[[0],[3],[1],[4],[2]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨11, #[1056,544,288,160,96],
   #[6,8,10,5,7,9],
   #[12,40,10,24,9],
   #[33,17,9,5,3],
   #[[1,4],[3,4],[4],[0,4],[2,4]],
   #[[2,3],[0,2],[2,4],[1,2],[2]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨11, #[1057,513,257,129,65,9,5,3],
   #[0,1,2,3,6,7,8,9,10,5],
   #[769,129,65,33,17,9,5,3],
   #[769,129,65,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5],[6],[7]],
   #[[0],[1],[2],[3],[4],[5],[6],[7]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨11, #[1057,513,257,129,65,17,9,5,3],
   #[0,1,2,3,4,6,7,8,9,10,5],
   #[1537,257,129,65,33,17,9,5,3],
   #[1537,257,129,65,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5],[6],[7],[8]],
   #[[0],[1],[2],[3],[4],[5],[6],[7],[8]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨11, #[1057,544,288,160,96],
   #[0,5,6,7,8,9,10],
   #[67,34,18,10,6],
   #[67,34,18,10,6],
   #[[0],[1],[2],[3],[4]],
   #[[0],[1],[2],[3],[4]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨11, #[1063,551,288,160,96,23,15],
   #[0,5,6,7,8,3,4,9,10,2,1],
   #[1795,1667,18,10,6,1601,1569],
   #[1569,290,162,96,18,10,6],
   #[[6],[0,6],[1,6],[5,6],[2],[3],[4]],
   #[[0,1],[0,2],[4],[5],[6],[0,3],[0]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨11, #[1072,560,432,112],
   #[6,9,10,8,7,5,4],
   #[100,98,120,97],
   #[97,25,5,3],
   #[[3],[2,3],[0,3],[1,3]],
   #[[0,2],[0,3],[0,1],[0]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨11, #[1073,544,288,160,96,9,5,3],
   #[5,6,7,8,9,0,1,2,3,10,4],
   #[1569,17,9,5,3,288,160,96],
   #[1569,288,160,96,17,9,5,3],
   #[[0],[5],[6],[7],[1],[2],[3],[4]],
   #[[0],[4],[5],[6],[7],[1],[2],[3]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨11, #[1087,575,127],
   #[0,1,2,3,4,5,10,9,6],
   #[127,191,319],
   #[319,191,127],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨11, #[1087,575,447,127],
   #[0,1,2,3,4,5,7,8,10,9,6],
   #[319,575,255,1087],
   #[1087,575,319,255],
   #[[3],[1],[0],[2]],
   #[[2],[1],[3],[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨11, #[1088,576,448],
   #[6,9,10,8,7],
   #[5,3,25],
   #[25,5,3],
   #[[2],[0],[1]],
   #[[1],[2],[0]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨11, #[1089,577,321,193],
   #[0,7,8,9,10,6],
   #[49,41,37,35],
   #[35,18,10,6],
   #[[3],[0,3],[1,3],[2,3]],
   #[[0,1],[0,2],[0,3],[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨11, #[1121,608,480],
   #[0,10,7,8,5,6,9],
   #[51,112,60],
   #[67,51,15],
   #[[0,1],[0],[0,2]],
   #[[1],[0,1],[1,2]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨11, #[1123,610,18,10,6],
   #[0,1,2,3,4,9,10,6,5],
   #[451,418,18,10,6],
   #[418,97,18,10,6],
   #[[1],[0,1],[2],[3],[4]],
   #[[0,1],[0],[2],[3],[4]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨11, #[1123,610,482,18,10,6],
   #[0,10,7,8,9,5,6,1,2,3,4],
   #[227,240,236,1152,640,384],
   #[1123,611,355,227,19,15],
   #[[0,3],[0,4],[0,5],[0],[0,1],[0,2]],
   #[[3],[3,4],[3,5],[0,3],[1,3],[2,3]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨11, #[1137,624],
   #[0,10,4,5,6,9],
   #[31,60],
   #[35,31],
   #[[0,1],[0]],
   #[[1],[0,1]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨11, #[1137,624,496],
   #[0,10,4,5,6,7,8,9],
   #[31,156,124],
   #[131,99,31],
   #[[0,1],[0,2],[0]],
   #[[2],[0,2],[1,2]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨11, #[1139,626,10,6],
   #[0,10,4,5,6,9,3,2,1],
   #[287,316,320,384],
   #[287,159,95,35],
   #[[0],[0,3],[0,2],[0,1]],
   #[[0],[0,3],[0,2],[0,1]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨11, #[1139,626,498,10,6],
   #[0,10,7,8,9,4,5,6,1,2,3],
   #[483,496,492,1280,768],
   #[1251,739,483,19,15],
   #[[0,3],[0,4],[0],[0,1],[0,2]],
   #[[2],[2,3],[2,4],[0,2],[1,2]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨11, #[1152],
   #[7,10],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨11, #[1152],
   #[10,7],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨11, #[1152,640,384],
   #[7,8,9,10],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨11, #[1217,640,384,33,17,9,5,3],
   #[0,1,2,3,4,5,7,8,9,10,6],
   #[1601,320,192,33,17,9,5,3],
   #[1601,320,192,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5],[6],[7]],
   #[[0],[1],[2],[3],[4],[5],[6],[7]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨11, #[1217,704,448],
   #[0,10,6,7,9,8],
   #[15,28,44],
   #[35,19,15],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨11, #[1273,761,505],
   #[0,3,4,5,6,7,10,9,8],
   #[127,191,319],
   #[319,191,127],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨11, #[1279,767,511],
   #[0,1,2,3,4,5,6,7,10,9,8],
   #[511,767,1279],
   #[1279,767,511],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨11, #[1280,768],
   #[8,9,10],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨11, #[1281,768],
   #[0,10,9,8],
   #[11,12],
   #[11,7],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows1620
