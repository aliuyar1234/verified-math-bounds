import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows0720

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨8, #[135,71,63],
   #[3,4,5,0,1,2,7,6],
   #[120,184,63],
   #[135,71,63],
   #[[1,2],[0,2],[2]],
   #[[1,2],[0,2],[2]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨8, #[135,119,15],
   #[4,5,6,0,1,2,7,3],
   #[120,63,184],
   #[135,71,63],
   #[[1,2],[0,1],[1]],
   #[[1,2],[2],[0,2]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨8, #[135,126],
   #[0,7,3,4,5,6,1,2],
   #[195,252],
   #[195,63],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨8, #[137,41,24],
   #[0,5,7,3,4],
   #[13,11,24],
   #[19,11,6],
   #[[1,2],[1],[0,1]],
   #[[1,2],[1],[0,1]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨8, #[140,76,44,28],
   #[4,5,6,7,3,2],
   #[56,52,50,49],
   #[49,9,5,3],
   #[[3],[0,3],[1,3],[2,3]],
   #[[0,1],[0,2],[0,3],[0]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨8, #[140,76,60],
   #[4,5,2,3,7,6],
   #[28,44,15],
   #[35,19,15],
   #[[1,2],[0,2],[2]],
   #[[1,2],[0,2],[2]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨8, #[141,3],
   #[2,3,7,1,0],
   #[23,24],
   #[23,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨8, #[141,60],
   #[0,7,4,5,2,3],
   #[51,60],
   #[51,15],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨8, #[141,76,61],
   #[0,4,5,7,2,3,6],
   #[57,112,55],
   #[71,55,14],
   #[[1,2],[2],[0,2]],
   #[[1,2],[0,1],[1]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨8, #[141,77,45,29,3],
   #[4,5,6,7,0,1,3,2],
   #[216,212,210,209,48],
   #[209,48,9,5,3],
   #[[3],[4],[0,3],[1,3],[2,3]],
   #[[0,2],[0,3],[0,4],[0],[1]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨8, #[142,78,41,25],
   #[0,1,2,3,5,4,7,6],
   #[78,142,25,41],
   #[142,78,41,25],
   #[[1],[0],[3],[2]],
   #[[1],[0],[3],[2]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨8, #[142,78,46],
   #[1,2,3,7,6,5],
   #[15,23,39],
   #[39,23,15],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨8, #[142,78,62],
   #[1,2,3,4,5,7,6],
   #[39,71,31],
   #[71,39,31],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨8, #[143],
   #[0,1,2,3,7],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨8, #[143,78,63],
   #[0,1,2,3,6,4,5,7],
   #[143,30,111],
   #[143,111,30],
   #[[0],[2],[1]],
   #[[0],[2],[1]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨8, #[143,79,47],
   #[0,1,2,3,7,6,5],
   #[31,47,79],
   #[79,47,31],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨8, #[143,79,47,31],
   #[0,1,2,3,7,6,5,4],
   #[31,47,79,143],
   #[143,79,47,31],
   #[[3],[2],[1],[0]],
   #[[3],[2],[1],[0]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨8, #[143,79,63],
   #[0,1,2,3,4,5,7,6],
   #[79,143,63],
   #[143,79,63],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨8, #[144,48],
   #[4,5,7],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨8, #[144,48],
   #[5,7,4],
   #[6,5],
   #[5,3],
   #[[1],[0,1]],
   #[[0,1],[0]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨8, #[144,80,48],
   #[4,5,6,7],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨8, #[144,80,48],
   #[4,6,5,7],
   #[9,3,5],
   #[9,5,3],
   #[[0],[2],[1]],
   #[[0],[2],[1]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨8, #[144,80,48],
   #[5,7,4,6],
   #[6,12,5],
   #[9,5,3],
   #[[1,2],[2],[0,2]],
   #[[1,2],[0,1],[1]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨8, #[144,112],
   #[5,6,7,4],
   #[12,11],
   #[11,7],
   #[[1],[0,1]],
   #[[0,1],[0]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨8, #[145,80,48],
   #[0,4,5,6,7],
   #[19,10,6],
   #[19,10,6],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨8, #[145,81,49,9,5,3],
   #[0,1,2,3,5,6,7,4],
   #[193,161,145,9,5,3],
   #[145,80,48,9,5,3],
   #[[2],[0,2],[1,2],[3],[4],[5]],
   #[[0,1],[0,2],[0],[3],[4],[5]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨8, #[146,82,50,10,6],
   #[5,6,7,1,2,3,4],
   #[76,74,73,40,24],
   #[73,40,24,5,3],
   #[[2],[3],[4],[0,2],[1,2]],
   #[[0,3],[0,4],[0],[1],[2]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨8, #[147,83,51,10,6],
   #[5,6,7,1,2,3,4,0],
   #[204,202,201,40,24],
   #[201,40,24,5,3],
   #[[2],[3],[4],[0,2],[1,2]],
   #[[0,3],[0,4],[0],[1],[2]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨8, #[147,83,51,10,6],
   #[5,7,6,1,3,2,4,0],
   #[202,204,201,24,40],
   #[201,40,24,5,3],
   #[[2],[4],[3],[1,2],[0,2]],
   #[[0,4],[0,3],[0],[2],[1]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨8, #[147,83,51,10,6],
   #[6,5,7,2,1,3,4,0],
   #[212,209,210,48,24],
   #[201,40,24,5,3],
   #[[1,4],[3,4],[4],[0,1],[1,2]],
   #[[0,2,3],[0,2],[0,2,4],[1,2],[2]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows0720
