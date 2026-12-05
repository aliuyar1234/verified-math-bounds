import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows1050

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨9, #[271,143],
   #[0,1,2,3,8,7],
   #[31,47],
   #[47,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨9, #[271,143,31],
   #[0,1,2,3,8,7,4],
   #[31,47,79],
   #[79,47,31],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨9, #[271,143,72,40,30],
   #[0,3,5,6,7,8,4,2,1],
   #[419,403,10,6,450],
   #[403,81,48,10,6],
   #[[1],[1,4],[0,1],[2],[3]],
   #[[0,2],[0],[3],[4],[0,1]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨9, #[271,143,79,47,31],
   #[4,5,6,7,8,3,2,1,0],
   #[496,488,484,482,481],
   #[481,17,9,5,3],
   #[[4],[0,4],[1,4],[2,4],[3,4]],
   #[[0,1],[0,2],[0,3],[0,4],[0]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨9, #[271,143,111,31],
   #[0,1,2,3,5,6,8,7,4],
   #[79,143,63,271],
   #[271,143,79,63],
   #[[3],[1],[0],[2]],
   #[[2],[1],[3],[0]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨9, #[271,207,63],
   #[0,1,2,3,6,7,4,5,8],
   #[271,63,207],
   #[271,207,63],
   #[[0],[2],[1]],
   #[[0],[2],[1]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨9, #[271,255],
   #[4,5,6,7,0,1,2,3,8],
   #[496,255],
   #[271,255],
   #[[0,1],[1]],
   #[[0,1],[1]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨9, #[272],
   #[4,8],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨9, #[272,144,80,48],
   #[4,5,6,7,8],
   #[17,9,5,3],
   #[17,9,5,3],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨9, #[277],
   #[0,2,4,8],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨9, #[280,152,120],
   #[5,6,3,4,8,7],
   #[28,44,15],
   #[35,19,15],
   #[[1,2],[0,2],[2]],
   #[[1,2],[0,2],[2]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨9, #[281,152,89,57],
   #[0,5,6,8,7,4,3],
   #[105,112,101,99],
   #[99,19,10,6],
   #[[3],[1,3],[0,3],[2,3]],
   #[[0,2],[0,1],[0,3],[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨9, #[281,152,121],
   #[0,5,6,8,3,4,7],
   #[57,112,55],
   #[71,55,14],
   #[[1,2],[2],[0,2]],
   #[[1,2],[0,1],[1]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨9, #[281,153,89,57],
   #[5,6,7,8,4,3,0],
   #[120,116,114,113],
   #[113,9,5,3],
   #[[3],[0,3],[1,3],[2,3]],
   #[[0,1],[0,2],[0,3],[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨9, #[281,153,89,57,5,3],
   #[5,6,7,8,0,1,2,4,3],
   #[408,404,402,401,80,48],
   #[401,80,48,9,5,3],
   #[[3],[4],[5],[0,3],[1,3],[2,3]],
   #[[0,3],[0,4],[0,5],[0],[1],[2]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨9, #[282,154,90,58],
   #[5,6,7,8,4,3,1],
   #[120,116,114,113],
   #[113,9,5,3],
   #[[3],[0,3],[1,3],[2,3]],
   #[[0,1],[0,2],[0,3],[0]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨9, #[283,154,91,59,6],
   #[0,5,6,8,7,1,2,4,3],
   #[425,432,421,419,96],
   #[419,96,19,10,6],
   #[[3],[4],[1,3],[0,3],[2,3]],
   #[[0,3],[0,2],[0,4],[0],[1]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨9, #[284,156,92,60],
   #[5,6,7,8,4,3,2],
   #[120,116,114,113],
   #[113,9,5,3],
   #[[3],[0,3],[1,3],[2,3]],
   #[[0,1],[0,2],[0,3],[0]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨9, #[285,156,125],
   #[0,2,3,4,7,5,6,8],
   #[143,30,111],
   #[143,111,30],
   #[[0],[2],[1]],
   #[[0],[2],[1]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨9, #[287,158,95],
   #[0,1,2,3,4,7,8,6],
   #[95,62,159],
   #[159,95,62],
   #[[2],[0],[1]],
   #[[1],[2],[0]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨9, #[287,158,127],
   #[0,1,2,3,4,7,5,6,8],
   #[287,62,223],
   #[287,223,62],
   #[[0],[2],[1]],
   #[[0],[2],[1]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨9, #[287,159],
   #[0,1,2,3,4,8,7],
   #[63,95],
   #[95,63],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨9, #[287,159,95,63],
   #[0,1,2,3,4,8,7,6,5],
   #[63,95,159,287],
   #[287,159,95,63],
   #[[3],[2],[1],[0]],
   #[[3],[2],[1],[0]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨9, #[287,159,127],
   #[0,1,2,3,4,5,6,8,7],
   #[159,287,127],
   #[287,159,127],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨9, #[288,160,96],
   #[5,6,7,8],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨9, #[288,161,96],
   #[0,5,6,8,7],
   #[10,19,6],
   #[19,10,6],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨9, #[289,161,97],
   #[0,6,7,8,5],
   #[25,21,19],
   #[19,10,6],
   #[[2],[0,2],[1,2]],
   #[[0,1],[0,2],[0]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨9, #[291,163,99,19,11,7],
   #[0,2,3,4,1,6,7,8,5],
   #[401,337,305,25,21,19],
   #[290,160,96,19,10,6],
   #[[2,5],[0,2],[1,2],[5],[3,5],[4,5]],
   #[[0,1,3],[0,2,3],[0,3],[3,4],[3,5],[3]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨9, #[304,176,112],
   #[6,7,8,5,4],
   #[28,26,25],
   #[25,5,3],
   #[[2],[0,2],[1,2]],
   #[[0,1],[0,2],[0]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨9, #[304,240],
   #[6,7,4,5,8],
   #[28,15],
   #[19,15],
   #[[0,1],[1]],
   #[[0,1],[1]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows1050
