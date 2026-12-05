import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows0810

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨8, #[177,96,9,5,3],
   #[0,1,2,3,5,6,7,4],
   #[209,48,9,5,3],
   #[209,48,9,5,3],
   #[[0],[1],[2],[3],[4]],
   #[[0],[1],[2],[3],[4]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨8, #[177,96,13,3],
   #[4,7,2,3,6,5,1,0],
   #[163,48,140,192],
   #[140,76,47,31],
   #[[2],[2,3],[0,2],[0,1,2]],
   #[[0,2],[2,3],[0],[0,1]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨8, #[177,112],
   #[0,7,4,5,6],
   #[15,28],
   #[19,15],
   #[[0,1],[0]],
   #[[1],[0,1]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨8, #[177,113,5,3],
   #[0,1,2,6,7,5,4],
   #[113,105,5,3],
   #[105,24,5,3],
   #[[1],[0,1],[2],[3]],
   #[[0,1],[0],[2],[3]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨8, #[177,113,9,5,3],
   #[0,1,2,3,6,7,5,4],
   #[225,209,9,5,3],
   #[209,48,9,5,3],
   #[[1],[0,1],[2],[3],[4]],
   #[[0,1],[0],[2],[3],[4]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨8, #[179,115,11,6],
   #[0,4,5,3,2,1,7,6],
   #[103,167,41,48],
   #[142,78,41,25],
   #[[1,2],[0,2],[2],[2,3]],
   #[[1,2],[0,2],[2],[2,3]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨8, #[185,3],
   #[3,4,5,7,1,0],
   #[47,48],
   #[47,31],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨8, #[185,5,3],
   #[3,4,5,7,2,1,0],
   #[79,80,96],
   #[79,47,31],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨8, #[185,96,3],
   #[3,4,7,6,5,1,0],
   #[87,24,96],
   #[79,47,24],
   #[[0,1],[0,1,2],[1]],
   #[[0,2],[2],[0,1]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨8, #[185,96,5,3],
   #[3,4,7,6,5,2,1,0],
   #[151,24,160,192],
   #[143,79,47,24],
   #[[0,1],[0,1,3],[0,1,2],[1]],
   #[[0,3],[3],[0,2],[0,1]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨8, #[185,121],
   #[0,3,4,5,7,6],
   #[31,47],
   #[47,31],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨8, #[185,121,3],
   #[3,4,5,7,6,1,0],
   #[79,87,96],
   #[79,47,24],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨8, #[185,121,5,3],
   #[3,4,5,7,6,2,1,0],
   #[143,151,160,192],
   #[143,79,47,24],
   #[[0],[0,3],[0,2],[0,1]],
   #[[0],[0,3],[0,2],[0,1]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨8, #[187,122,6],
   #[0,7,3,4,5,6,2,1],
   #[159,188,192],
   #[159,95,35],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨8, #[189,125,3],
   #[0,2,3,4,5,1,7,6],
   #[95,159,33],
   #[159,95,33],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨8, #[190,97],
   #[0,6,1,2,3,4,7,5],
   #[252,131],
   #[131,127],
   #[[1],[0,1]],
   #[[0,1],[0]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨8, #[191],
   #[0,1,2,3,4,5,7],
   #[127],
   #[127],
   #[[0]],
   #[[0]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨8, #[191,96],
   #[0,1,2,3,4,7,6,5],
   #[191,192],
   #[191,127],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨8, #[191,126],
   #[0,7,1,2,3,4,5,6],
   #[127,252],
   #[131,127],
   #[[0,1],[0]],
   #[[1],[0,1]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨8, #[191,127],
   #[0,1,2,3,4,5,7,6],
   #[127,191],
   #[191,127],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨8, #[192],
   #[6,7],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨8, #[192],
   #[7,6],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨8, #[193],
   #[0,6,7],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨8, #[193,5,3],
   #[0,1,2,7,6],
   #[25,5,3],
   #[25,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨8, #[193,33,3],
   #[0,1,5,7,6],
   #[25,5,3],
   #[25,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨8, #[193,33,7],
   #[6,7,1,2,5,0],
   #[35,48,44],
   #[35,19,15],
   #[[0],[0,1],[0,2]],
   #[[0],[0,1],[0,2]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨8, #[193,33,17,9,5,3],
   #[0,1,2,3,4,5,7,6],
   #[193,33,17,9,5,3],
   #[193,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5]],
   #[[0],[1],[2],[3],[4],[5]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨8, #[193,33,17,9,7],
   #[0,3,4,5,7,6,2,1],
   #[49,9,5,3,193],
   #[193,49,9,5,3],
   #[[4],[0],[1],[2],[3]],
   #[[1],[2],[3],[4],[0]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨8, #[194,18,10,6],
   #[1,2,3,4,7,6],
   #[49,9,5,3],
   #[49,9,5,3],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨8, #[194,34,19,10,6],
   #[0,1,2,3,5,4,7,6],
   #[194,18,35,10,6],
   #[194,35,18,10,6],
   #[[0],[2],[1],[3],[4]],
   #[[0],[2],[1],[3],[4]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows0810
