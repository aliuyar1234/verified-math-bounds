import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows1140

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨9, #[389,36,20,12,3],
   #[0,1,2,3,4,5,8,7],
   #[197,36,20,12,3],
   #[197,36,20,12,3],
   #[[0],[1],[2],[3],[4]],
   #[[0],[1],[2],[3],[4]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨9, #[393,65,40,24,5,3],
   #[0,1,2,6,3,4,5,8,7],
   #[401,9,80,48,5,3],
   #[401,80,48,9,5,3],
   #[[0],[2],[3],[1],[4],[5]],
   #[[0],[3],[1],[2],[4],[5]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨9, #[400,80,48],
   #[4,5,6,8,7],
   #[25,5,3],
   #[25,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨9, #[401],
   #[0,4,7,8],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨9, #[401,80,48,9,5,3],
   #[0,1,2,3,4,5,6,8,7],
   #[401,80,48,9,5,3],
   #[401,80,48,9,5,3],
   #[[0],[1],[2],[3],[4],[5]],
   #[[0],[1],[2],[3],[4],[5]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨9, #[402,81,49,10,6],
   #[0,1,2,3,5,6,4,8,7],
   #[450,97,81,10,6],
   #[403,81,48,10,6],
   #[[0,2],[2],[1,2],[3],[4]],
   #[[0,1],[1,2],[1],[3],[4]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨9, #[440],
   #[3,4,5,7,8],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨9, #[448],
   #[6,7,8],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨9, #[449],
   #[0,6,7,8],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨9, #[449,3],
   #[0,6,7,8,1],
   #[15,17],
   #[17,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨9, #[449,29],
   #[6,7,8,2,3,4,0],
   #[71,120],
   #[71,63],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨9, #[449,31],
   #[1,2,3,4,6,7,8,0],
   #[240,143],
   #[143,127],
   #[[1],[0,1]],
   #[[0,1],[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨9, #[449,33,29,3],
   #[6,7,8,2,3,4,5,1,0],
   #[263,320,312,384],
   #[263,135,71,63],
   #[[0],[0,3],[0,1],[0,2]],
   #[[0],[0,2],[0,3],[0,1]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨9, #[449,49,15],
   #[6,7,8,1,2,3,4,5,0],
   #[263,448,312],
   #[263,199,63],
   #[[0],[0,1],[0,2]],
   #[[0],[0,1],[0,2]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨9, #[449,57,5,3],
   #[6,7,8,3,4,5,2,1,0],
   #[263,312,320,384],
   #[263,135,71,63],
   #[[0],[0,3],[0,2],[0,1]],
   #[[0],[0,3],[0,2],[0,1]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨9, #[450,34,30],
   #[6,7,8,2,3,4,5,1],
   #[135,192,184],
   #[135,71,63],
   #[[0],[0,1],[0,2]],
   #[[0],[0,1],[0,2]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨9, #[450,58,6],
   #[6,7,8,3,4,5,2,1],
   #[135,184,192],
   #[135,71,63],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨9, #[451],
   #[0,1,6,7,8],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨9, #[451,35],
   #[6,7,8,0,1,5],
   #[31,56],
   #[39,31],
   #[[0,1],[0]],
   #[[1],[0,1]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨9, #[451,35,31],
   #[6,7,8,2,3,4,0,1,5],
   #[199,448,248],
   #[263,199,63],
   #[[0,1],[0],[0,2]],
   #[[1],[0,1],[1,2]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨9, #[451,50,6],
   #[0,6,7,8,4,5,2,1],
   #[143,176,192],
   #[143,79,63],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨9, #[451,58,6],
   #[0,6,7,8,3,4,5,2,1],
   #[271,368,384],
   #[271,143,127],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨9, #[451,59,7],
   #[0,1,6,7,8,3,4,5,2],
   #[31,227,259],
   #[259,227,31],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨9, #[451,63],
   #[0,1,2,3,4,5,6,7,8],
   #[451,63],
   #[451,63],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨9, #[453,36,20,12,3],
   #[0,1,2,3,4,5,8,7,6],
   #[453,36,20,12,3],
   #[453,36,20,12,3],
   #[[0],[1],[2],[3],[4]],
   #[[0],[1],[2],[3],[4]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨9, #[455],
   #[0,1,2,6,7,8],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨9, #[455,36,20,12],
   #[0,1,6,7,8,5,4,3,2],
   #[287,288,320,384],
   #[287,159,95,63],
   #[[0],[0,3],[0,2],[0,1]],
   #[[0],[0,3],[0,2],[0,1]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨9, #[457,5,3],
   #[3,6,7,8,2,1,0],
   #[79,80,96],
   #[79,47,31],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨9, #[457,40,24,5,3],
   #[3,4,5,0,1,2,8,7,6],
   #[457,5,3,40,24],
   #[457,40,24,5,3],
   #[[0],[3],[4],[1],[2]],
   #[[0],[3],[4],[1],[2]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨9, #[462],
   #[1,2,3,6,7,8],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows1140
