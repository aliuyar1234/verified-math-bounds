import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows0870

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨8, #[209,48,3],
   #[6,7,5,4,1,0],
   #[43,12,48],
   #[39,23,12],
   #[[0,1],[0,1,2],[1]],
   #[[0,2],[2],[0,1]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨8, #[209,48,9,5,3],
   #[0,1,2,3,4,5,7,6],
   #[209,48,9,5,3],
   #[209,48,9,5,3],
   #[[0],[1],[2],[3],[4]],
   #[[0],[1],[2],[3],[4]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨8, #[211,48,11,7],
   #[6,7,0,1,5,4,3,2],
   #[47,48,76,140],
   #[140,76,47,31],
   #[[3],[2],[0],[0,1]],
   #[[2],[2,3],[1],[0]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨8, #[217,33],
   #[0,3,4,6,7,5],
   #[31,33],
   #[33,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨8, #[217,57,7],
   #[3,4,6,7,5,1,2,0],
   #[143,147,224],
   #[143,111,28],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨8, #[221,48,3],
   #[2,3,6,7,5,4,1,0],
   #[175,48,192],
   #[159,95,48],
   #[[0,1],[0,1,2],[1]],
   #[[0,2],[2],[0,1]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨8, #[223,33],
   #[0,1,2,3,4,6,7,5],
   #[127,129],
   #[129,127],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨8, #[224],
   #[5,6,7],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨8, #[224],
   #[5,7,6],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨8, #[224],
   #[6,5,7],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨8, #[225],
   #[0,5,6,7],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨8, #[225,3],
   #[0,5,6,7,1],
   #[15,17],
   #[17,15],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨8, #[225,13],
   #[5,6,7,2,3,0],
   #[39,56],
   #[39,31],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨8, #[225,13,3],
   #[0,5,6,7,2,3,1],
   #[15,49,65],
   #[65,49,15],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨8, #[225,15],
   #[5,6,7,1,2,3,0],
   #[71,120],
   #[71,63],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨8, #[225,17,15],
   #[5,6,7,1,2,3,4,0],
   #[135,192,184],
   #[135,71,63],
   #[[0],[0,1],[0,2]],
   #[[0],[0,1],[0,2]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨8, #[225,25,3],
   #[5,6,7,3,4,1,0],
   #[71,88,96],
   #[71,39,31],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨8, #[225,29,3],
   #[0,5,6,7,2,3,4,1],
   #[15,113,129],
   #[129,113,15],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨8, #[225,29,3],
   #[5,6,7,2,3,4,1,0],
   #[135,184,192],
   #[135,71,63],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨8, #[225,31],
   #[1,2,3,4,5,6,7,0],
   #[240,143],
   #[143,127],
   #[[1],[0,1]],
   #[[0,1],[0]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨8, #[226,18,10,6],
   #[1,2,3,4,7,6,5],
   #[113,9,5,3],
   #[113,9,5,3],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨8, #[226,30],
   #[5,6,7,2,3,4,1],
   #[71,120],
   #[71,63],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨8, #[227,18,10,6],
   #[0,5,6,7,4,3,2,1],
   #[143,144,160,192],
   #[143,79,47,31],
   #[[0],[0,3],[0,2],[0,1]],
   #[[0],[0,3],[0,2],[0,1]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨8, #[227,19],
   #[0,1,5,6,7,4],
   #[31,35],
   #[35,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨8, #[227,27],
   #[0,1,5,6,7,3,4],
   #[31,99],
   #[99,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨8, #[227,31],
   #[0,1,5,6,7,2,3,4],
   #[31,227],
   #[227,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨8, #[228,21,12],
   #[0,4,5,6,7,3,2],
   #[92,67,96],
   #[67,35,31],
   #[[1],[1,2],[0,1]],
   #[[0,2],[0],[0,1]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨8, #[229,20,12,3],
   #[0,5,6,7,1,4,3,2],
   #[143,160,192,17],
   #[143,79,47,17],
   #[[0],[0,2],[0,1],[3]],
   #[[0],[0,2],[0,1],[3]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨8, #[229,21,15],
   #[0,2,6,5,7,4,1,3],
   #[31,35,195],
   #[195,35,31],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨8, #[229,21,15],
   #[5,7,6,1,3,0,2,4],
   #[103,224,120],
   #[135,103,31],
   #[[0,1],[0],[0,2]],
   #[[1],[0,1],[1,2]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows0870
