import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows0930

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨8, #[245,12,3],
   #[0,4,5,6,7,1,3,2],
   #[159,192,33],
   #[159,95,33],
   #[[0],[0,1],[2]],
   #[[0],[0,1],[2]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨8, #[247,15],
   #[4,5,6,7,0,1,2,3],
   #[127,240],
   #[143,127],
   #[[0,1],[0]],
   #[[1],[0,1]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨8, #[248],
   #[3,4,5,6,7],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨8, #[249],
   #[0,3,4,5,6,7],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨8, #[249,3],
   #[0,3,4,5,6,7,1],
   #[63,65],
   #[65,63],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨8, #[249,3],
   #[3,4,5,6,7,1,0],
   #[95,96],
   #[95,63],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨8, #[249,5],
   #[0,3,4,5,6,7,2],
   #[63,65],
   #[65,63],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨8, #[249,5],
   #[3,4,5,6,7,2,0],
   #[95,96],
   #[95,63],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨8, #[249,5,3],
   #[3,4,5,6,7,2,1,0],
   #[159,160,192],
   #[159,95,63],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨8, #[249,7],
   #[3,4,5,6,7,1,2,0],
   #[159,224],
   #[159,127],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨8, #[250],
   #[1,3,4,5,6,7],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨8, #[251,5],
   #[0,1,3,4,5,6,7,2],
   #[127,129],
   #[129,127],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨8, #[252],
   #[2,3,4,5,6,7],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨8, #[252],
   #[2,4,6,3,5,7],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨8, #[252],
   #[3,5,7,2,4,6],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨8, #[253],
   #[0,2,3,4,5,6,7],
   #[127],
   #[127],
   #[[0]],
   #[[0]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨8, #[253,3],
   #[0,2,3,4,5,6,7,1],
   #[127,129],
   #[129,127],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨8, #[254],
   #[1,2,3,4,5,6,7],
   #[127],
   #[127],
   #[[0]],
   #[[0]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨8, #[254,1],
   #[1,2,3,4,5,6,7,0],
   #[127,128],
   #[128,127],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨8, #[255],
   #[0,1,2,3,4,5,6,7],
   #[255],
   #[255],
   #[[0]],
   #[[0]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨8, #[255],
   #[0,2,4,6,1,3,5,7],
   #[255],
   #[255],
   #[[0]],
   #[[0]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨8, #[255],
   #[1,3,5,7,0,2,4,6],
   #[255],
   #[255],
   #[[0]],
   #[[0]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨9, #[256,255],
   #[0,1,2,3,4,5,6,7,8],
   #[256,255],
   #[256,255],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨9, #[257],
   #[0,8],
   #[3],
   #[3],
   #[[0]],
   #[[0]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨9, #[257,5],
   #[0,2,8],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨9, #[257,17],
   #[0,4,8],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨9, #[257,17,5],
   #[0,2,4,8],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨9, #[257,31],
   #[1,2,3,4,8,0],
   #[48,47],
   #[47,31],
   #[[1],[0,1]],
   #[[0,1],[0]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨9, #[257,65],
   #[0,6,8],
   #[5,3],
   #[5,3],
   #[[0],[1]],
   #[[0],[1]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨9, #[257,65,33],
   #[0,5,6,8],
   #[9,5,3],
   #[9,5,3],
   #[[0],[1],[2]],
   #[[0],[1],[2]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows0930
