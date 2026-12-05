import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows1890

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨12, #[2193,640,5],
   #[4,11,2,0,9,7],
   #[43,48,12],
   #[39,23,12],
   #[[0,2],[0,1,2],[2]],
   #[[0,2],[0,1],[2]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨12, #[2193,640,5],
   #[11,4,9,7,2,0],
   #[43,12,48],
   #[39,23,12],
   #[[0,1],[0,1,2],[1]],
   #[[0,2],[2],[0,1]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨12, #[2218],
   #[1,3,5,7,11],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨12, #[2241,1217,705,449,33,17,9,5,3],
   #[0,1,2,3,4,5,8,9,10,11,7,6],
   #[3585,3329,3201,3137,33,17,9,5,3],
   #[3137,576,320,192,33,17,9,5,3],
   #[[3],[0,3],[1,3],[2,3],[4],[5],[6],[7],[8]],
   #[[0,1],[0,2],[0,3],[0],[4],[5],[6],[7],[8]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨12, #[2296],
   #[3,4,5,6,7,11],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨12, #[2297,5,3],
   #[3,4,5,6,7,11,2,1,0],
   #[319,320,384],
   #[319,191,127],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨12, #[2304,768],
   #[8,9,11],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨12, #[2304,1280,768],
   #[8,9,10,11],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨12, #[2304,1280,768],
   #[8,10,9,11],
   #[9,3,5],
   #[9,5,3],
   #[[0],[2],[1]],
   #[[0],[2],[1]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨12, #[2304,1280,768],
   #[9,11,8,10],
   #[6,12,5],
   #[9,5,3],
   #[[1,2],[2],[0,2]],
   #[[1,2],[0,1],[1]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨12, #[2305,1280,768],
   #[0,8,9,10,11],
   #[19,10,6],
   #[19,10,6],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨12, #[2319,1295,783],
   #[0,1,2,3,8,11,10,9],
   #[63,95,159],
   #[159,95,63],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨12, #[2319,1295,783,255],
   #[4,5,6,7,0,1,2,3,8,11,10,9],
   #[1008,1520,2544,255],
   #[2319,1295,783,255],
   #[[2,3],[1,3],[0,3],[3]],
   #[[2,3],[1,3],[0,3],[3]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨12, #[2432,1408,896],
   #[9,10,11,8,7],
   #[28,26,25],
   #[25,5,3],
   #[[2],[0,2],[1,2]],
   #[[0,1],[0,2],[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨12, #[2496,1472,960],
   #[6,7,8,11,10,9],
   #[15,23,39],
   #[39,23,15],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨12, #[2544,1520,1008],
   #[4,5,6,7,8,11,10,9],
   #[63,95,159],
   #[159,95,63],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨12, #[2552,1280,768],
   #[3,4,5,6,7,11,10,9,8],
   #[319,320,384],
   #[319,191,127],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨12, #[2552,1528,1016],
   #[3,4,5,6,7,8,11,10,9],
   #[127,191,319],
   #[319,191,127],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨12, #[2553,1280,768,5,3],
   #[3,4,5,6,7,11,8,9,10,0,1,2],
   #[639,320,192,2560,1536],
   #[2175,1151,639,320,192],
   #[[0,3],[0,4],[0],[1],[2]],
   #[[2],[3],[4],[0,2],[1,2]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨12, #[2559,1535,1023],
   #[0,1,2,3,4,5,6,7,8,11,10,9],
   #[1023,1535,2559],
   #[2559,1535,1023],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨12, #[2560],
   #[9,11],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨12, #[2560,1536],
   #[9,10,11],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨12, #[2689,3],
   #[0,7,9,11,1],
   #[15,17],
   #[17,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨12, #[2689,33],
   #[0,7,9,11,5],
   #[15,17],
   #[17,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨12, #[2689,43],
   #[0,7,9,11,1,3,5],
   #[15,113],
   #[113,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨12, #[2691,35,10],
   #[0,7,9,11,5,3,1],
   #[79,81,96],
   #[79,47,30],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨12, #[2816,1792],
   #[8,9,11,10],
   #[7,11],
   #[11,7],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨12, #[2818,1794,130,46,30],
   #[8,9,2,3,1,7,10,11,4,5],
   #[147,83,48,540,284],
   #[540,284,147,83,48],
   #[[3],[4],[0],[1],[2]],
   #[[2],[3],[4],[0],[1]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨12, #[2944,1920],
   #[7,8,9,11,10],
   #[15,23],
   #[23,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨12, #[2945,1921,65,47,31],
   #[7,8,9,1,2,3,0,6,10,11,4,5],
   #[583,327,192,2168,1144],
   #[2168,1144,583,327,192],
   #[[3],[4],[0],[1],[2]],
   #[[2],[3],[4],[0],[1]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows1890
