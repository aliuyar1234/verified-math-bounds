import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows0540

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨7, #[103,12],
   #[0,1,5,6,3,2],
   #[47,48],
   #[47,31],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨7, #[103,15],
   #[0,1,2,5,6,3],
   #[31,39],
   #[39,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨7, #[103,17,9],
   #[1,2,5,6,4,3,0],
   #[79,80,96],
   #[79,47,31],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨7, #[103,23],
   #[0,1,2,5,6,4],
   #[31,39],
   #[39,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨7, #[103,23,15],
   #[0,1,2,5,6,4,3],
   #[31,39,71],
   #[71,39,31],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨7, #[104],
   #[3,5,6],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨7, #[105,3],
   #[3,5,6,1,0],
   #[23,24],
   #[23,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨7, #[105,17],
   #[0,3,5,6,4],
   #[15,17],
   #[17,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨7, #[105,19,6],
   #[0,3,5,6,4,2,1],
   #[15,81,96],
   #[81,49,15],
   #[[1],[1,2],[0]],
   #[[2],[0],[0,1]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨7, #[106,25,6],
   #[0,4,5,6,3,2,1],
   #[92,19,96],
   #[79,47,19],
   #[[0,1],[0,1,2],[1]],
   #[[0,2],[2],[0,1]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨7, #[108],
   #[2,3,5,6],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨7, #[110,24],
   #[1,2,5,6,4,3],
   #[47,48],
   #[47,31],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨7, #[111],
   #[0,1,2,3,5,6],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨7, #[111,17],
   #[0,1,2,3,5,6,4],
   #[63,65],
   #[65,63],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨7, #[112],
   #[4,5,6],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨7, #[113],
   #[0,4,5,6],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨7, #[113,3],
   #[0,4,5,6,1],
   #[15,17],
   #[17,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨7, #[113,3],
   #[4,5,6,1,0],
   #[23,24],
   #[23,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨7, #[113,7],
   #[4,5,6,1,2,0],
   #[39,56],
   #[39,31],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨7, #[113,9],
   #[4,5,6,3,0],
   #[23,24],
   #[23,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨7, #[113,9,5,3],
   #[0,1,2,3,6,5,4],
   #[113,9,5,3],
   #[113,9,5,3],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨7, #[113,13],
   #[4,5,6,2,3,0],
   #[39,56],
   #[39,31],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨7, #[113,13,3],
   #[0,4,5,6,2,3,1],
   #[15,49,65],
   #[65,49,15],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨7, #[113,15],
   #[4,5,6,1,2,3,0],
   #[71,120],
   #[71,63],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨7, #[114,6],
   #[4,5,6,2,1],
   #[23,24],
   #[23,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨7, #[114,10,6],
   #[4,5,6,3,2,1],
   #[39,40,48],
   #[39,23,15],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨7, #[114,11,7],
   #[0,4,5,6,1,3,2],
   #[30,49,81],
   #[79,47,30],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨7, #[115,6],
   #[0,4,5,6,2,1],
   #[47,48],
   #[47,31],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨7, #[115,10,6],
   #[0,4,5,6,3,2,1],
   #[79,80,96],
   #[79,47,31],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨7, #[115,11,6],
   #[0,4,5,6,3,2,1],
   #[79,81,96],
   #[79,47,30],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows0540
