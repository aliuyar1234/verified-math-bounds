import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows0690

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨8, #[131,99,19,11,7],
   #[2,3,4,7,6,5,1,0],
   #[200,240,196,194,193],
   #[193,49,9,5,3],
   #[[4],[1,4],[0,4],[2,4],[3,4]],
   #[[0,2],[0,1],[0,3],[0,4],[0]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨8, #[131,99,31],
   #[2,3,4,5,6,0,1,7],
   #[224,120,103],
   #[135,103,31],
   #[[0,2],[2],[1,2]],
   #[[0,1],[1,2],[1]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨8, #[131,114],
   #[0,7,4,5,6,1],
   #[35,60],
   #[35,31],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨8, #[131,115,11,7],
   #[4,5,6,0,1,7,3,2],
   #[56,31,88,152],
   #[135,71,39,31],
   #[[1,3],[1,2],[0,1],[1]],
   #[[2,3],[3],[1,3],[0,3]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨8, #[131,126],
   #[0,7,2,3,4,5,6,1],
   #[131,252],
   #[131,127],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨8, #[132,36,20],
   #[2,4,5,7],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨8, #[132,36,20],
   #[5,7,2,4],
   #[6,5,12],
   #[9,5,3],
   #[[1,2],[1],[0,1]],
   #[[1,2],[1],[0,1]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨8, #[132,68,12],
   #[2,3,6,7],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨8, #[132,68,36,20,12],
   #[2,3,4,5,6,7],
   #[33,17,9,5,3],
   #[33,17,9,5,3],
   #[[0],[1],[2],[3],[4]],
   #[[0],[1],[2],[3],[4]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨8, #[132,68,39,23,15],
   #[2,6,7,3,4,5,1,0],
   #[5,3,225,209,201],
   #[201,40,24,5,3],
   #[[4],[2,4],[3,4],[0],[1]],
   #[[3],[4],[0,1],[0,2],[0]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨8, #[132,68,52,12],
   #[2,3,6,7,5,4],
   #[9,5,49,3],
   #[49,9,5,3],
   #[[2],[0],[1],[3]],
   #[[1],[2],[0],[3]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨8, #[133,3],
   #[2,7,1,0],
   #[11,12],
   #[11,7],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨8, #[133,37,13],
   #[0,2,3,5,7],
   #[19,11,7],
   #[19,11,7],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨8, #[133,37,13],
   #[0,3,5,7,2],
   #[25,21,19],
   #[19,10,6],
   #[[2],[0,2],[1,2]],
   #[[0,1],[0,2],[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨8, #[133,57,3],
   #[3,4,5,2,7,1,0],
   #[88,71,96],
   #[71,39,31],
   #[[1],[1,2],[0,1]],
   #[[0,2],[0],[0,1]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨8, #[133,121,3],
   #[3,4,5,6,2,7,1,0],
   #[176,143,192],
   #[143,79,63],
   #[[1],[1,2],[0,1]],
   #[[0,2],[0],[0,1]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨8, #[134,70,38,22,14],
   #[3,4,5,6,7,2,1],
   #[112,104,100,98,97],
   #[97,17,9,5,3],
   #[[4],[0,4],[1,4],[2,4],[3,4]],
   #[[0,1],[0,2],[0,3],[0,4],[0]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨8, #[134,70,39],
   #[0,5,1,2,7,6],
   #[28,44,15],
   #[35,19,15],
   #[[1,2],[0,2],[2]],
   #[[1,2],[0,2],[2]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨8, #[135],
   #[0,1,2,7],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨8, #[135,15],
   #[0,1,2,7,3],
   #[15,23],
   #[23,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨8, #[135,63],
   #[3,4,5,0,1,2,7],
   #[120,63],
   #[71,63],
   #[[0,1],[1]],
   #[[0,1],[1]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨8, #[135,66,39,23,10],
   #[4,5,7,6,1,3,2,0],
   #[212,24,210,209,48],
   #[201,40,24,5,3],
   #[[1,3],[1,4],[1],[0,3],[2,3]],
   #[[0,2,3],[2],[0,2,4],[0,2],[1,2]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨8, #[135,66,39,23,10],
   #[5,7,4,1,3,6,2,0],
   #[202,40,201,204,24],
   #[201,40,24,5,3],
   #[[2],[1],[4],[2,3],[0,2]],
   #[[0,4],[1],[0],[0,3],[2]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨8, #[135,68,36,20,12],
   #[0,2,3,4,5,6,7,1],
   #[195,34,18,10,6],
   #[195,34,18,10,6],
   #[[0],[1],[2],[3],[4]],
   #[[0],[1],[2],[3],[4]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨8, #[135,70,62],
   #[0,7,3,4,5,1,2,6],
   #[99,224,124],
   #[131,99,31],
   #[[0,1],[0],[0,2]],
   #[[1],[0,1],[1,2]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨8, #[135,71],
   #[0,1,2,7,6],
   #[15,23],
   #[23,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨8, #[135,71,33],
   #[0,1,2,5,7,6],
   #[23,39,9],
   #[39,23,9],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨8, #[135,71,36,20,15],
   #[3,6,7,2,4,5,1,0],
   #[204,202,40,24,201],
   #[201,40,24,5,3],
   #[[4],[2],[3],[0,4],[1,4]],
   #[[0,3],[0,4],[1],[2],[0]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨8, #[135,71,38,22,14],
   #[0,3,4,5,6,7,2,1],
   #[225,209,200,196,194],
   #[194,35,19,10,6],
   #[[4],[0,4],[1,4],[2,4],[3,4]],
   #[[0,1],[0,2],[0,3],[0,4],[0]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨8, #[135,71,39,23,12],
   #[4,5,6,7,2,3,1,0],
   #[216,212,210,209,48],
   #[209,48,9,5,3],
   #[[3],[4],[0,3],[1,3],[2,3]],
   #[[0,2],[0,3],[0,4],[0],[1]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows0690
