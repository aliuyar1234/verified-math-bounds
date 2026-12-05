import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows0600

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨8, #[129,33,17],
   #[5,7,0,4],
   #[6,5,12],
   #[9,5,3],
   #[[1,2],[1],[0,1]],
   #[[1,2],[1],[0,1]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨8, #[129,33,17,5,3],
   #[0,2,4,1,5,7],
   #[33,17,5,3,9],
   #[33,17,9,5,3],
   #[[0],[1],[4],[2],[3]],
   #[[0],[1],[3],[4],[2]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨8, #[129,33,17,5,3],
   #[1,5,7,0,2,4],
   #[12,10,40,24,9],
   #[33,17,9,5,3],
   #[[2,4],[3,4],[4],[0,4],[1,4]],
   #[[2,3],[2,4],[0,2],[1,2],[2]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨8, #[129,33,17,9,5,3],
   #[0,1,2,3,4,5,7],
   #[65,33,17,9,5,3],
   #[65,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5]],
   #[[0],[1],[2],[3],[4],[5]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨8, #[129,65,3],
   #[0,1,6,7],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨8, #[129,65,5],
   #[0,2,6,7],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨8, #[129,65,7],
   #[0,6,7,2,1],
   #[5,3,25],
   #[25,5,3],
   #[[2],[0],[1]],
   #[[1],[2],[0]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨8, #[129,65,9,3],
   #[0,1,3,6,7],
   #[17,9,5,3],
   #[17,9,5,3],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨8, #[129,65,9,7],
   #[0,3,6,7,2,1],
   #[9,5,3,49],
   #[49,9,5,3],
   #[[3],[0],[1],[2]],
   #[[1],[2],[3],[0]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨8, #[129,65,13,3],
   #[0,1,6,7,3,2],
   #[9,5,49,3],
   #[49,9,5,3],
   #[[2],[0],[1],[3]],
   #[[1],[2],[0],[3]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨8, #[129,65,17,9,5,3],
   #[0,1,2,3,4,6,7],
   #[65,33,17,9,5,3],
   #[65,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5]],
   #[[0],[1],[2],[3],[4],[5]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨8, #[129,65,33],
   #[0,5,6,7],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨8, #[129,65,33,15],
   #[0,5,6,7,3,2,1],
   #[9,5,3,113],
   #[113,9,5,3],
   #[[3],[0],[1],[2]],
   #[[1],[2],[3],[0]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨8, #[129,65,33,17],
   #[0,4,5,6,7],
   #[17,9,5,3],
   #[17,9,5,3],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨8, #[129,65,33,17,3],
   #[0,1,4,5,6,7],
   #[33,17,9,5,3],
   #[33,17,9,5,3],
   #[[0],[1],[2],[3],[4]],
   #[[0],[1],[2],[3],[4]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨8, #[129,65,33,17,9,3],
   #[0,4,6,1,3,5,7],
   #[65,5,33,3,17,9],
   #[65,33,17,9,5,3],
   #[[0],[2],[4],[5],[1],[3]],
   #[[0],[4],[1],[5],[2],[3]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨8, #[129,65,33,17,9,3],
   #[1,3,5,7,0,4,6],
   #[24,80,20,48,18,17],
   #[65,33,17,9,5,3],
   #[[1,5],[3,5],[5],[0,5],[2,5],[4,5]],
   #[[2,3],[0,2],[2,4],[1,2],[2,5],[2]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨8, #[129,65,33,17,9,5],
   #[0,2,3,4,5,6,7],
   #[65,33,17,9,5,3],
   #[65,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5]],
   #[[0],[1],[2],[3],[4],[5]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨8, #[129,65,33,17,9,5,3],
   #[0,1,2,3,4,5,6,7],
   #[129,65,33,17,9,5,3],
   #[129,65,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5],[6]],
   #[[0],[1],[2],[3],[4],[5],[6]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨8, #[129,65,33,17,9,5,3],
   #[0,2,4,6,1,3,5,7],
   #[129,9,65,5,33,3,17],
   #[129,65,33,17,9,5,3],
   #[[0],[2],[4],[6],[1],[3],[5]],
   #[[0],[4],[1],[5],[2],[6],[3]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨8, #[129,65,33,17,9,5,3],
   #[1,3,5,7,0,2,4,6],
   #[24,144,20,80,18,48,17],
   #[129,65,33,17,9,5,3],
   #[[1,6],[3,6],[5,6],[6],[0,6],[2,6],[4,6]],
   #[[3,4],[0,3],[3,5],[1,3],[3,6],[2,3],[3]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨8, #[129,65,33,17,9,7],
   #[0,3,4,5,6,7,2,1],
   #[33,17,9,5,3,193],
   #[193,33,17,9,5,3],
   #[[5],[0],[1],[2],[3],[4]],
   #[[1],[2],[3],[4],[5],[0]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨8, #[129,65,33,17,13],
   #[0,4,5,6,7,3,2],
   #[17,9,5,3,97],
   #[97,17,9,5,3],
   #[[4],[0],[1],[2],[3]],
   #[[1],[2],[3],[4],[0]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨8, #[129,65,33,17,13,3],
   #[0,1,4,5,6,7,3,2],
   #[33,17,9,5,193,3],
   #[193,33,17,9,5,3],
   #[[4],[0],[1],[2],[3],[5]],
   #[[1],[2],[3],[4],[0],[5]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨8, #[129,65,33,25],
   #[0,5,6,7,4,3],
   #[9,5,3,49],
   #[49,9,5,3],
   #[[3],[0],[1],[2]],
   #[[1],[2],[3],[0]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨8, #[129,65,33,25,7],
   #[0,5,6,7,4,3,2,1],
   #[9,5,3,49,193],
   #[193,49,9,5,3],
   #[[4],[3],[0],[1],[2]],
   #[[2],[3],[4],[1],[0]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨8, #[129,65,33,31],
   #[1,2,3,4,7,6,5,0],
   #[144,160,192,143],
   #[143,79,47,31],
   #[[3],[2,3],[1,3],[0,3]],
   #[[0,3],[0,2],[0,1],[0]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨8, #[129,65,49,3],
   #[0,1,6,7,5,4],
   #[9,5,49,3],
   #[49,9,5,3],
   #[[2],[0],[1],[3]],
   #[[1],[2],[0],[3]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨8, #[129,65,49,9,7],
   #[0,3,6,7,5,4,2,1],
   #[9,5,49,3,193],
   #[193,49,9,5,3],
   #[[4],[2],[0],[1],[3]],
   #[[2],[3],[1],[4],[0]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨8, #[129,65,49,13,3],
   #[0,1,6,7,5,4,3,2],
   #[9,5,49,193,3],
   #[193,49,9,5,3],
   #[[3],[2],[0],[1],[4]],
   #[[2],[3],[1],[0],[4]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows0600
