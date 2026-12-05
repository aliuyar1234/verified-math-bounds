import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows1020

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨9, #[260,36,20],
   #[2,4,5,8],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨9, #[260,132,68,36,20,12],
   #[2,3,4,5,6,7,8],
   #[65,33,17,9,5,3],
   #[65,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5]],
   #[[0],[1],[2],[3],[4],[5]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨9, #[261,133,20],
   #[0,7,8,2,4],
   #[13,11,24],
   #[19,11,6],
   #[[1,2],[1],[0,1]],
   #[[1,2],[1],[0,1]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨9, #[262,134,70,38,22,14],
   #[3,4,5,6,7,8,2,1],
   #[224,208,200,196,194,193],
   #[193,33,17,9,5,3],
   #[[5],[0,5],[1,5],[2,5],[3,5],[4,5]],
   #[[0,1],[0,2],[0,3],[0,4],[0,5],[0]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨9, #[262,134,103,22,14],
   #[0,3,4,7,8,2,1,6,5],
   #[112,104,481,100,98],
   #[387,98,18,10,6],
   #[[2,4],[4],[0,4],[1,4],[3,4]],
   #[[1,2],[1,3],[0,1],[1,4],[1]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨9, #[262,198,54],
   #[6,7,4,5,1,2,8],
   #[112,51,60],
   #[67,51,15],
   #[[0,1],[1],[1,2]],
   #[[0,1],[1],[1,2]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨9, #[263,23,15],
   #[0,1,2,8,4,3],
   #[15,23,39],
   #[39,23,15],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨9, #[263,63],
   #[3,4,5,0,1,2,8],
   #[120,63],
   #[71,63],
   #[[0,1],[1]],
   #[[0,1],[1]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨9, #[263,71,63],
   #[3,4,5,0,1,2,8,6],
   #[120,184,63],
   #[135,71,63],
   #[[1,2],[0,2],[2]],
   #[[1,2],[0,2],[2]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨9, #[263,134,103,22,14],
   #[0,3,4,7,8,2,1,6,5],
   #[113,104,481,100,98],
   #[387,98,19,10,6],
   #[[2,4],[4],[0,4],[1,4],[3,4]],
   #[[1,2],[1,3],[0,1],[1,4],[1]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨9, #[263,135,63],
   #[3,4,5,0,1,2,8,7],
   #[120,184,63],
   #[135,71,63],
   #[[1,2],[0,2],[2]],
   #[[1,2],[0,2],[2]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨9, #[263,135,70,38,22,14],
   #[0,3,4,5,6,7,8,2,1],
   #[449,417,400,392,388,386],
   #[386,67,35,18,10,6],
   #[[5],[0,5],[1,5],[2,5],[3,5],[4,5]],
   #[[0,1],[0,2],[0,3],[0,4],[0,5],[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨9, #[263,135,70,38,30],
   #[0,5,6,7,8,4,3,2,1],
   #[401,393,388,386,480],
   #[386,98,19,11,6],
   #[[3],[3,4],[0,3],[1,3],[2,3]],
   #[[0,2],[0,3],[0,4],[0],[0,1]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨9, #[263,135,71],
   #[0,1,2,8,7,6],
   #[15,23,39],
   #[39,23,15],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨9, #[263,135,71,39,17,9],
   #[0,3,4,5,6,7,8,2,1],
   #[449,417,401,393,5,3],
   #[393,72,40,24,5,3],
   #[[3],[0,3],[1,3],[2,3],[4],[5]],
   #[[0,1],[0,2],[0,3],[0],[4],[5]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨9, #[263,135,71,39,31],
   #[0,5,6,7,8,4,3,2,1],
   #[401,393,389,387,481],
   #[387,98,18,10,6],
   #[[3],[3,4],[0,3],[1,3],[2,3]],
   #[[0,2],[0,3],[0,4],[0],[0,1]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨9, #[263,135,71,63],
   #[3,4,5,0,1,2,8,7,6],
   #[120,184,312,63],
   #[263,135,71,63],
   #[[2,3],[1,3],[0,3],[3]],
   #[[2,3],[1,3],[0,3],[3]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨9, #[263,135,103],
   #[0,1,2,5,6,8,7],
   #[39,71,31],
   #[71,39,31],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨9, #[263,135,103,31],
   #[0,1,2,5,6,3,4,8,7],
   #[135,263,31,103],
   #[263,135,103,31],
   #[[1],[0],[3],[2]],
   #[[1],[0],[3],[2]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨9, #[263,199,63],
   #[3,4,5,0,1,2,6,7,8],
   #[312,248,63],
   #[263,199,63],
   #[[0,2],[1,2],[2]],
   #[[0,2],[1,2],[2]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨9, #[263,230,22,14],
   #[0,8,5,6,7,1,2,4,3],
   #[99,124,224,352],
   #[259,131,99,31],
   #[[0,3],[0,2],[0],[0,1]],
   #[[2],[2,3],[1,2],[0,2]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨9, #[263,231,23,15],
   #[5,6,7,0,1,2,8,4,3],
   #[120,63,184,312],
   #[263,135,71,63],
   #[[1,3],[1,2],[0,1],[1]],
   #[[2,3],[3],[1,3],[0,3]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨9, #[264,136,72,40,24],
   #[3,4,5,6,7,8],
   #[33,17,9,5,3],
   #[33,17,9,5,3],
   #[[0],[1],[2],[3],[4]],
   #[[0],[1],[2],[3],[4]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨9, #[264,136,105,24],
   #[0,3,4,7,8,6,5],
   #[18,10,99,6],
   #[99,18,10,6],
   #[[2],[0],[1],[3]],
   #[[1],[2],[0],[3]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨9, #[268],
   #[2,3,8],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨9, #[268,140,76,44,28],
   #[4,5,6,7,8,3,2],
   #[112,104,100,98,97],
   #[97,17,9,5,3],
   #[[4],[0,4],[1,4],[2,4],[3,4]],
   #[[0,1],[0,2],[0,3],[0,4],[0]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨9, #[268,140,79,47,31],
   #[4,5,6,7,8,3,2,1,0],
   #[112,104,484,482,481],
   #[393,104,24,5,3],
   #[[1,4],[1],[0,1],[2,4],[3,4]],
   #[[1,2],[1],[0,1,3],[0,1,4],[0,1]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨9, #[271],
   #[0,1,2,3,8],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨9, #[271,63],
   #[0,1,2,3,4,5,8],
   #[79,63],
   #[79,63],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨9, #[271,142,126],
   #[0,8,4,5,6,1,2,3,7],
   #[227,480,252],
   #[259,227,31],
   #[[0,1],[0],[0,2]],
   #[[1],[0,1],[1,2]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows1020
