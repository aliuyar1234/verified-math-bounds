import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows0390

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨7, #[67,35,19,11],
   #[0,3,4,5,6,1],
   #[49,41,37,35],
   #[35,18,10,6],
   #[[3],[0,3],[1,3],[2,3]],
   #[[0,1],[0,2],[0,3],[0]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨7, #[67,35,19,11],
   #[0,3,5,4,6,1],
   #[49,37,41,35],
   #[35,18,10,6],
   #[[3],[0,3],[2,3],[1,3]],
   #[[0,1],[0,3],[0,2],[0]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨7, #[67,35,19,11],
   #[0,4,6,3,5,1],
   #[37,49,35,41],
   #[35,18,10,6],
   #[[2],[1,2],[2,3],[0,2]],
   #[[0,3],[0,1],[0],[0,2]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨7, #[67,35,19,11,6],
   #[0,3,4,5,6,1,2],
   #[49,41,37,35,96],
   #[67,35,18,10,6],
   #[[3,4],[3],[0,3],[1,3],[2,3]],
   #[[1,2],[1,3],[1,4],[1],[0,1]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨7, #[67,35,19,11,6],
   #[0,3,5,4,6,1,2],
   #[49,37,41,35,96],
   #[67,35,18,10,6],
   #[[3,4],[3],[0,3],[2,3],[1,3]],
   #[[1,2],[1,4],[1,3],[1],[0,1]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨7, #[67,35,19,11,6],
   #[0,4,6,3,5,2,1],
   #[69,81,67,73,96],
   #[67,35,18,10,6],
   #[[2],[2,4],[1,2],[2,3],[0,2]],
   #[[0,4],[0,2],[0],[0,3],[0,1]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨7, #[67,35,19,11,7],
   #[0,2,3,4,5,6,1],
   #[97,81,73,69,67],
   #[67,34,18,10,6],
   #[[4],[0,4],[1,4],[2,4],[3,4]],
   #[[0,1],[0,2],[0,3],[0,4],[0]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨7, #[67,35,19,11,7],
   #[2,3,4,5,6,1,0],
   #[112,104,100,98,97],
   #[97,17,9,5,3],
   #[[4],[0,4],[1,4],[2,4],[3,4]],
   #[[0,1],[0,2],[0,3],[0,4],[0]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨7, #[67,35,19,15],
   #[0,4,5,6,1,3,2],
   #[25,21,19,113],
   #[98,19,10,6],
   #[[2,3],[2],[0,2],[1,2]],
   #[[1,2],[1,3],[1],[0,1]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨7, #[67,35,19,15],
   #[4,5,6,3,2,1,0],
   #[100,98,97,120],
   #[97,25,5,3],
   #[[2],[2,3],[0,2],[1,2]],
   #[[0,2],[0,3],[0],[0,1]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨7, #[67,35,27],
   #[0,1,3,4,6,5],
   #[19,35,15],
   #[35,19,15],
   #[[1],[0],[2]],
   #[[1],[0],[2]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨7, #[67,35,27,6],
   #[0,5,6,1,2,4,3],
   #[13,11,105,24],
   #[98,19,11,6],
   #[[1,2],[1,3],[1],[0,1]],
   #[[2,3],[2],[0,2],[1,2]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨7, #[67,35,31],
   #[2,3,4,0,1,6,5],
   #[56,88,31],
   #[71,39,31],
   #[[1,2],[0,2],[2]],
   #[[1,2],[0,2],[2]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨7, #[67,47],
   #[2,3,5,0,1,6],
   #[56,31],
   #[39,31],
   #[[0,1],[1]],
   #[[0,1],[1]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨7, #[67,50,10,6],
   #[0,1,2,3,6,5,4],
   #[19,98,10,6],
   #[98,19,10,6],
   #[[1],[0],[2],[3]],
   #[[1],[0],[2],[3]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨7, #[67,63],
   #[2,3,4,5,0,1,6],
   #[112,63],
   #[79,63],
   #[[0,1],[1]],
   #[[0,1],[1]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨7, #[68,20],
   #[2,4,6],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨7, #[68,20,12],
   #[2,3,4,6],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨7, #[68,23],
   #[0,4,1,6,2],
   #[24,23],
   #[23,15],
   #[[1],[0,1]],
   #[[0,1],[0]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨7, #[68,23],
   #[1,0,4,6,2],
   #[24,23],
   #[23,15],
   #[[1],[0,1]],
   #[[0,1],[0]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨7, #[68,36],
   #[2,5,6],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨7, #[68,36,20,12],
   #[2,3,4,5,6],
   #[17,9,5,3],
   #[17,9,5,3],
   #[[0],[1],[2],[3]],
   #[[0],[1],[2],[3]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨7, #[68,36,23,15],
   #[2,5,6,3,4,1,0],
   #[5,3,113,105],
   #[105,24,5,3],
   #[[3],[2,3],[0],[1]],
   #[[2],[3],[0,1],[0]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨7, #[70],
   #[1,2,6],
   #[7],
   #[7],
   #[[0]],
   #[[0]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨7, #[70,30],
   #[3,4,1,2,6],
   #[28,15],
   #[19,15],
   #[[0,1],[1]],
   #[[0,1],[1]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨7, #[70,38],
   #[1,2,6,5],
   #[7,11],
   #[11,7],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨7, #[70,38,22],
   #[4,5,6,2,1],
   #[28,26,25],
   #[25,5,3],
   #[[2],[0,2],[1,2]],
   #[[0,1],[0,2],[0]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨7, #[70,38,22,14],
   #[3,4,5,6,2,1],
   #[56,52,50,49],
   #[49,9,5,3],
   #[[3],[0,3],[1,3],[2,3]],
   #[[0,1],[0,2],[0,3],[0]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨7, #[70,38,30],
   #[3,4,1,2,6,5],
   #[28,44,15],
   #[35,19,15],
   #[[1,2],[0,2],[2]],
   #[[1,2],[0,2],[2]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨7, #[71],
   #[0,1,2,6],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows0390
