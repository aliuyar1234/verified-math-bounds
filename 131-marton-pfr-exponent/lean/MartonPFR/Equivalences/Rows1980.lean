import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows1980

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨12, #[3683,483,31],
   #[9,10,11,2,3,4,5,6,7,8,0,1],
   #[3271,4032,3128],
   #[3128,775,255],
   #[[2],[0,1],[0,2]],
   #[[0,2],[0,1,2],[0]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨12, #[3741,384,93,61,3],
   #[9,10,11,2,3,4,5,6,7,8,0,1],
   #[1343,768,1208,1144,3072],
   #[2168,1144,583,327,192],
   #[[3,4],[3],[0,1,3],[0,3],[2,3]],
   #[[1,3],[2,3],[1,4],[1],[0,1]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨12, #[3744,384,96],
   #[9,10,11,8,7,6,5],
   #[87,24,96],
   #[79,47,24],
   #[[0,1],[0,1,2],[1]],
   #[[0,2],[2],[0,1]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨12, #[3776,448],
   #[9,10,11,6,7,8],
   #[31,56],
   #[39,31],
   #[[0,1],[0]],
   #[[1],[0,1]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨12, #[3840],
   #[8,9,10,11],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨12, #[3841,9,5,3],
   #[8,9,10,11,3,2,1,0],
   #[143,144,160,192],
   #[143,79,47,31],
   #[[0],[0,3],[0,2],[0,1]],
   #[[0],[0,3],[0,2],[0,1]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨12, #[3842,131,67,35,19,11,7],
   #[8,9,10,11,1,0,2,3,4,5,6,7],
   #[31,2096,1072,560,304,176,112],
   #[2095,1071,559,303,175,111,31],
   #[[0,1],[0,2],[0,3],[0,4],[0,5],[0,6],[0]],
   #[[6],[0,6],[1,6],[2,6],[3,6],[4,6],[5,6]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨12, #[3843,10,6],
   #[0,8,9,10,11,3,2,1],
   #[159,160,192],
   #[159,95,63],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨12, #[3843,130,66,34,18,10,6],
   #[0,8,9,10,11,1,2,3,4,5,6,7],
   #[63,2080,1056,544,288,160,96],
   #[2079,1055,543,287,159,95,63],
   #[[0,1],[0,2],[0,3],[0,4],[0,5],[0,6],[0]],
   #[[6],[0,6],[1,6],[2,6],[3,6],[4,6],[5,6]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨12, #[3843,147,83,51,10,6],
   #[8,9,10,11,5,6,7,4,1,2,3,0],
   #[2319,2496,2464,2448,1280,768],
   #[2319,1280,768,159,80,48],
   #[[0],[4],[5],[0,3],[1,3],[2,3]],
   #[[0],[0,3,4],[0,3,5],[0,3],[1],[2]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨12, #[3855],
   #[0,1,2,3,8,9,10,11],
   #[255],
   #[255],
   #[[0]],
   #[[0]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨12, #[3855,31],
   #[8,9,10,11,0,1,2,3,4],
   #[255,496],
   #[271,255],
   #[[0,1],[0]],
   #[[1],[0,1]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨12, #[3855,159,95,63],
   #[8,9,10,11,0,1,2,3,4,7,6,5],
   #[255,1008,1520,2544],
   #[2319,1295,783,255],
   #[[0,3],[0,2],[0,1],[0]],
   #[[3],[2,3],[1,3],[0,3]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨12, #[3855,255],
   #[8,9,10,11,4,5,6,7,0,1,2,3],
   #[3855,4080],
   #[3855,255],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨12, #[3856,144,80,48],
   #[8,9,10,11,7,6,5,4],
   #[143,144,160,192],
   #[143,79,47,31],
   #[[0],[0,3],[0,2],[0,1]],
   #[[0],[0,3],[0,2],[0,1]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨12, #[3857,144,80,48,9,5,3],
   #[8,9,10,11,4,5,6,7,0,1,2,3],
   #[287,144,80,48,2304,1280,768],
   #[2079,1055,543,287,144,80,48],
   #[[0,4],[0,5],[0,6],[0],[1],[2],[3]],
   #[[3],[4],[5],[6],[0,3],[1,3],[2,3]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨12, #[3873,160,96],
   #[0,8,9,10,11,7,6,5],
   #[159,160,192],
   #[159,95,63],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨12, #[3903,160,96],
   #[0,1,2,3,4,8,9,10,11,7,6,5],
   #[2559,2560,3072],
   #[2559,1535,1023],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨12, #[3904],
   #[6,8,9,10,11],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨12, #[3968],
   #[7,8,9,10,11],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨12, #[3969,65,63],
   #[7,8,9,10,11,1,2,3,4,5,6,0],
   #[2079,3072,3040],
   #[2079,1055,1023],
   #[[0],[0,1],[0,2]],
   #[[0],[0,1],[0,2]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨12, #[3984,80,48],
   #[7,8,9,10,11,6,5,4],
   #[159,160,192],
   #[159,95,63],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨12, #[3986,81,49,10,6],
   #[7,8,9,10,11,0,1,2,3,4,5,6],
   #[607,2592,1568,320,192],
   #[2175,1151,607,320,192],
   #[[0,1],[0,2],[0],[3],[4]],
   #[[2],[0,2],[1,2],[3],[4]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨12, #[3999,80,48],
   #[0,1,2,3,7,8,9,10,11,6,5,4],
   #[2559,2560,3072],
   #[2559,1535,1023],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨12, #[3999,95,63],
   #[7,8,9,10,11,0,1,2,3,4,6,5],
   #[1023,2016,3040],
   #[2079,1055,1023],
   #[[0,2],[0,1],[0]],
   #[[2],[1,2],[0,2]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨12, #[4000],
   #[5,7,8,9,10,11],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨12, #[4000,96],
   #[7,8,9,10,11,6,5],
   #[95,96],
   #[95,63],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨12, #[4015,96],
   #[0,1,2,3,7,8,9,10,11,6,5],
   #[1535,1536],
   #[1535,1023],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨12, #[4032],
   #[6,7,8,9,10,11],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨12, #[4065],
   #[0,5,6,7,8,9,10,11],
   #[255],
   #[255],
   #[[0]],
   #[[0]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows1980
