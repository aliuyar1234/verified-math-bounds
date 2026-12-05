import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows2430

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨14, #[14593,1280,768,129,115,10,6],
   #[11,12,13,4,5,6,8,9,10,0,7,1,2,3],
   #[583,320,192,1536,2616,10240,6144],
   #[8319,4223,2175,1095,583,320,192],
   #[[0,4,5],[0,4,6],[0,4],[0,3],[0],[1],[2]],
   #[[4],[5],[6],[3,4],[2,4],[0,2],[1,2]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨14, #[14649,768,185,121,5,3],
   #[3,4,5,11,12,13,0,1,2,6,7,8,9],
   #[2175,6144,1095,583,320,192],
   #[4223,2175,1095,583,320,192],
   #[[0,1],[0],[2],[3],[4],[5]],
   #[[1],[0,1],[2],[3],[4],[5]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨14, #[14649,1280,185,121,5,3],
   #[3,4,5,11,12,13,0,1,2,6,7,8,10],
   #[2175,6144,1095,583,320,192],
   #[4223,2175,1095,583,320,192],
   #[[0,1],[0],[2],[3],[4],[5]],
   #[[1],[0,1],[2],[3],[4],[5]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨14, #[14649,1280,768,5,3],
   #[3,4,5,11,12,13,8,9,10,0,1,2],
   #[639,320,192,2560,1536],
   #[2175,1151,639,320,192],
   #[[0,3],[0,4],[0],[1],[2]],
   #[[2],[3],[4],[0,2],[1,2]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨14, #[14649,1280,768,185,121,5,3],
   #[11,12,13,3,4,5,8,9,10,6,7,0,1,2],
   #[2175,320,192,3128,2616,10240,6144],
   #[8319,4223,2175,1095,583,320,192],
   #[[0,5],[0,6],[0],[0,3],[0,4],[1],[2]],
   #[[2],[5],[6],[2,3],[2,4],[0,2],[1,2]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨14, #[14656,1280,192],
   #[11,12,13,10,8,7,6],
   #[87,24,96],
   #[79,47,24],
   #[[0,1],[0,1,2],[1]],
   #[[0,2],[2],[0,1]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨14, #[14656,1280,768],
   #[6,11,12,13,10,9,8],
   #[79,80,96],
   #[79,47,31],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨14, #[14720,768],
   #[7,11,12,13,9,8],
   #[47,48],
   #[47,31],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨14, #[14720,1280],
   #[7,11,12,13,10,8],
   #[47,48],
   #[47,31],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨14, #[14720,1280,768],
   #[7,11,12,13,10,9,8],
   #[79,80,96],
   #[79,47,31],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨14, #[14823,1280,768,20,12],
   #[0,1,5,6,7,11,12,13,8,9,10,2,3,4],
   #[2559,1280,768,10240,6144],
   #[8703,4607,2559,1280,768],
   #[[0,3],[0,4],[0],[1],[2]],
   #[[2],[3],[4],[0,2],[1,2]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨14, #[14841,1280,768,5,3],
   #[3,4,5,6,7,11,12,13,8,9,10,0,1,2],
   #[2559,1280,768,10240,6144],
   #[8703,4607,2559,1280,768],
   #[[0,3],[0,4],[0],[1],[2]],
   #[[2],[3],[4],[0,2],[1,2]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨14, #[15360],
   #[10,11,12,13],
   #[15],
   #[15],
   #[[0]],
   #[[0]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨14, #[15361,769,129,121,7],
   #[3,4,5,6,10,11,12,13,1,2,8,9,0,7],
   #[4336,7168,12288,4111,4864],
   #[8207,4111,3087,783,255],
   #[[2,3],[3],[1,3],[3,4],[0,3]],
   #[[1,4],[1,2],[0,1],[1],[1,3]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨14, #[15361,961],
   #[10,11,12,13,6,7,8,9,0],
   #[271,496],
   #[271,255],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨14, #[15362,962],
   #[10,11,12,13,6,7,8,9,1],
   #[271,496],
   #[271,255],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨14, #[15363,963],
   #[0,1,10,11,12,13,6,7,8,9],
   #[63,963],
   #[963,63],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨14, #[15363,963,62],
   #[0,10,11,12,13,6,7,8,9,2,3,4,5,1],
   #[8223,8673,15872],
   #[8223,7711,510],
   #[[0],[0,2],[0,1]],
   #[[0],[0,2],[0,1]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨14, #[15363,963,63],
   #[0,1,10,11,12,13,6,7,8,9,2,3,4,5],
   #[63,963,15363],
   #[15363,963,63],
   #[[2],[1],[0]],
   #[[2],[1],[0]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨14, #[15488,896],
   #[10,11,12,13,8,9,7],
   #[79,112],
   #[79,63],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨14, #[15591,640,384,20,12],
   #[0,1,5,6,10,11,12,13,7,8,9,2,3,4],
   #[2559,1280,768,10240,6144],
   #[8703,4607,2559,1280,768],
   #[[0,3],[0,4],[0],[1],[2]],
   #[[2],[3],[4],[0,2],[1,2]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨14, #[15617,768,3],
   #[10,11,12,13,9,8,1,0],
   #[175,48,192],
   #[159,95,48],
   #[[0,1],[0,1,2],[1]],
   #[[0,2],[2],[0,1]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨14, #[15872],
   #[9,10,11,12,13],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨14, #[15879,263,199,63],
   #[9,10,11,12,13,3,4,5,0,1,2,6,7,8],
   #[1823,9984,7936,2016],
   #[8223,6175,1823,255],
   #[[0,1],[0,2],[0],[0,3]],
   #[[2],[0,2],[1,2],[2,3]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨14, #[15928],
   #[3,4,5,9,10,11,12,13],
   #[255],
   #[255],
   #[[0]],
   #[[0]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨14, #[16128],
   #[8,9,10,11,12,13],
   #[63],
   #[63],
   #[[0]],
   #[[0]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨14, #[16129,3],
   #[0,8,9,10,11,12,13,1],
   #[127,129],
   #[129,127],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨14, #[16131],
   #[0,1,8,9,10,11,12,13],
   #[255],
   #[255],
   #[[0]],
   #[[0]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨14, #[16131,254],
   #[0,8,9,10,11,12,13,2,3,4,5,6,7,1],
   #[8319,16256],
   #[8319,8191],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨14, #[16257],
   #[0,7,8,9,10,11,12,13],
   #[255],
   #[255],
   #[[0]],
   #[[0]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows2430
