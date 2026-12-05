import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows1080

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨9, #[305,9,5,3],
   #[0,1,2,3,8,5,4],
   #[113,9,5,3],
   #[113,9,5,3],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨9, #[305,160,96,9,5,3],
   #[0,1,2,3,5,6,7,8,4],
   #[401,80,48,9,5,3],
   #[401,80,48,9,5,3],
   #[[0],[1],[2],[3],[4],[5]],
   #[[0],[1],[2],[3],[4],[5]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨9, #[305,176,112],
   #[0,8,4,5,7,6],
   #[15,28,44],
   #[35,19,15],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨9, #[305,241,9,5,3],
   #[0,1,2,3,8,7,6,5,4],
   #[401,481,9,5,3],
   #[401,112,9,5,3],
   #[[0],[0,1],[2],[3],[4]],
   #[[0],[0,1],[2],[3],[4]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨9, #[307,179,114,10,6],
   #[0,1,2,3,7,8,6,5,4],
   #[419,403,450,10,6],
   #[403,81,48,10,6],
   #[[1],[1,2],[0,1],[3],[4]],
   #[[0,2],[0],[0,1],[3],[4]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨9, #[307,179,115,11,6],
   #[0,6,7,8,1,2,3,5,4],
   #[409,405,403,81,48],
   #[403,81,48,10,6],
   #[[2],[3],[4],[0,2],[1,2]],
   #[[0,3],[0,4],[0],[1],[2]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨9, #[312],
   #[3,4,5,8],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨9, #[312,184,120],
   #[3,4,5,8,7,6],
   #[15,23,39],
   #[39,23,15],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨9, #[312,248],
   #[3,4,5,6,7,8],
   #[39,31],
   #[39,31],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨9, #[313,5,3],
   #[3,4,5,8,2,1,0],
   #[79,80,96],
   #[79,47,31],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨9, #[313,121,3],
   #[3,4,5,8,6,1,0],
   #[79,87,96],
   #[79,47,24],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨9, #[313,121,5,3],
   #[3,4,5,8,6,2,1,0],
   #[143,151,160,192],
   #[143,79,47,24],
   #[[0],[0,3],[0,2],[0,1]],
   #[[0],[0,3],[0,2],[0,1]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨9, #[313,185,121],
   #[0,3,4,5,8,7,6],
   #[31,47,79],
   #[79,47,31],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨9, #[313,185,121,5,3],
   #[6,7,8,0,1,2,5,4,3],
   #[460,458,457,40,24],
   #[457,40,24,5,3],
   #[[2],[3],[4],[0,2],[1,2]],
   #[[0,3],[0,4],[0],[1],[2]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨9, #[313,249,5,3],
   #[3,4,5,6,7,8,2,1,0],
   #[295,287,320,384],
   #[287,159,95,56],
   #[[1],[1,3],[1,2],[0,1]],
   #[[0,3],[0],[0,2],[0,1]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨9, #[316,124],
   #[2,3,4,5,8,6],
   #[31,47],
   #[47,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨9, #[316,188,124],
   #[2,3,4,5,8,7,6],
   #[31,47,79],
   #[79,47,31],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨9, #[316,252],
   #[2,3,4,5,6,7,8],
   #[79,63],
   #[79,63],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨9, #[319,135,71],
   #[3,4,5,8,0,1,2,7,6],
   #[127,240,368],
   #[271,143,127],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨9, #[319,191,126],
   #[0,1,2,3,4,5,6,8,7],
   #[191,319,126],
   #[319,191,126],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨9, #[319,191,127],
   #[0,1,2,3,4,5,8,7,6],
   #[127,191,319],
   #[319,191,127],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨9, #[320],
   #[6,8],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨9, #[320,192],
   #[6,7,8],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨9, #[321],
   #[0,6,8],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨9, #[321,33,17,9,5,3],
   #[0,1,2,3,4,5,8,6],
   #[193,33,17,9,5,3],
   #[193,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5]],
   #[[0],[1],[2],[3],[4],[5]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨9, #[321,129,33,17,9,5,3],
   #[0,1,2,3,4,5,7,8,6],
   #[385,65,33,17,9,5,3],
   #[385,65,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5],[6]],
   #[[0],[1],[2],[3],[4],[5],[6]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨9, #[321,193],
   #[0,6,8,7],
   #[7,11],
   #[11,7],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨9, #[322,34,18,10,6],
   #[1,2,3,4,5,8,6],
   #[97,17,9,5,3],
   #[97,17,9,5,3],
   #[[0],[1],[2],[3],[4]],
   #[[0],[1],[2],[3],[4]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨9, #[325,28,3],
   #[0,6,8,1,3,4,2],
   #[71,112,9],
   #[71,55,9],
   #[[0],[0,1],[2]],
   #[[0],[0,1],[2]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨9, #[330,171,31],
   #[0,5,7,2,4,1,3,6,8],
   #[480,103,121],
   #[391,103,30],
   #[[0,1],[1],[1,2]],
   #[[0,1],[1],[1,2]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows1080
