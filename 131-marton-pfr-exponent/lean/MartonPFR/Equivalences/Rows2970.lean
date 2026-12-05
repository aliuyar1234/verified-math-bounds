import MartonPFR.CodeEquivalence

open Convexity

namespace MartonPFR.BinaryRows.Equivalences.Rows2970

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def row0 : CodeWitness :=
  ⟨17, #[123279,72,40,24],
   #[0,1,2,7,8,13,14,15,16,6,5,4,3],
   #[4607,4608,5120,6144],
   #[4607,2559,1535,1023],
   #[[0],[0,3],[0,2],[0,1]],
   #[[0],[0,3],[0,2],[0,1]]⟩
theorem checked0 : row0.valid := by decide +kernel

def row1 : CodeWitness :=
  ⟨17, #[123791,4608,2560,1536,72,40,24],
   #[0,1,2,7,8,13,14,15,16,9,10,11,12,3,4,5,6],
   #[9215,4608,2560,1536,73728,40960,24576],
   #[66559,33791,17407,9215,4608,2560,1536],
   #[[0,4],[0,5],[0,6],[0],[1],[2],[3]],
   #[[3],[4],[5],[6],[0,3],[1,3],[2,3]]⟩
theorem checked1 : row1.valid := by decide +kernel

def row2 : CodeWitness :=
  ⟨17, #[124927,6145],
   #[0,1,2,3,4,5,6,7,8,9,10,13,14,15,16,11,12],
   #[32767,98305],
   #[98305,32767],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked2 : row2.valid := by decide +kernel

def row3 : CodeWitness :=
  ⟨17, #[126976],
   #[12,13,14,15,16],
   #[31],
   #[31],
   #[[0]],
   #[[0]]⟩
theorem checked3 : row3.valid := by decide +kernel

def row4 : CodeWitness :=
  ⟨17, #[126977,2049,1537,257,129,65,33,17,9,5,3],
   #[12,13,14,15,16,9,10,0,1,2,3,4,5,6,7,8,11],
   #[159,65664,224,32896,16512,8320,4224,2176,1152,640,384],
   #[65567,32799,16415,8223,4127,2079,1055,543,287,159,127],
   #[[0,1],[0,3],[0,4],[0,5],[0,6],[0,7],[0,8],[0,9],[0,10],[0],[0,2]],
   #[[9],[0,9],[9,10],[1,9],[2,9],[3,9],[4,9],[5,9],[6,9],[7,9],[8,9]]⟩
theorem checked4 : row4.valid := by decide +kernel

def row5 : CodeWitness :=
  ⟨17, #[130560],
   #[9,10,11,12,13,14,15,16],
   #[255],
   #[255],
   #[[0]],
   #[[0]]⟩
theorem checked5 : row5.valid := by decide +kernel

def row6 : CodeWitness :=
  ⟨17, #[130561,385],
   #[0,9,10,11,12,13,14,15,16,7,8],
   #[511,1537],
   #[1537,511],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked6 : row6.valid := by decide +kernel

def row7 : CodeWitness :=
  ⟨17, #[130561,481],
   #[0,9,10,11,12,13,14,15,16,5,6,7,8],
   #[511,7681],
   #[7681,511],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked7 : row7.valid := by decide +kernel

def row8 : CodeWitness :=
  ⟨17, #[130561,505],
   #[0,9,10,11,12,13,14,15,16,3,4,5,6,7,8],
   #[511,32257],
   #[32257,511],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked8 : row8.valid := by decide +kernel

def row9 : CodeWitness :=
  ⟨17, #[130561,511],
   #[0,9,10,11,12,13,14,15,16,1,2,3,4,5,6,7,8],
   #[511,130561],
   #[130561,511],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked9 : row9.valid := by decide +kernel

def row10 : CodeWitness :=
  ⟨17, #[130562,511],
   #[0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,1],
   #[130816,65791],
   #[65791,65535],
   #[[1],[0,1]],
   #[[0,1],[0]]⟩
theorem checked10 : row10.valid := by decide +kernel

def row11 : CodeWitness :=
  ⟨17, #[130817],
   #[0,8,9,10,11,12,13,14,15,16],
   #[1023],
   #[1023],
   #[[0]],
   #[[0]]⟩
theorem checked11 : row11.valid := by decide +kernel

def row12 : CodeWitness :=
  ⟨17, #[130945],
   #[0,7,8,9,10,11,12,13,14,15,16],
   #[2047],
   #[2047],
   #[[0]],
   #[[0]]⟩
theorem checked12 : row12.valid := by decide +kernel

def row13 : CodeWitness :=
  ⟨17, #[130962,81,49,10,6],
   #[7,8,9,10,11,12,13,14,15,16,0,1,2,3,4,5,6],
   #[19455,82944,50176,10240,6144],
   #[69631,36863,19455,10240,6144],
   #[[0,1],[0,2],[0],[3],[4]],
   #[[2],[0,2],[1,2],[3],[4]]⟩
theorem checked13 : row13.valid := by decide +kernel

def row14 : CodeWitness :=
  ⟨17, #[131009],
   #[0,6,7,8,9,10,11,12,13,14,15,16],
   #[4095],
   #[4095],
   #[[0]],
   #[[0]]⟩
theorem checked14 : row14.valid := by decide +kernel

def row15 : CodeWitness :=
  ⟨17, #[131015],
   #[0,1,2,6,7,8,9,10,11,12,13,14,15,16],
   #[16383],
   #[16383],
   #[[0]],
   #[[0]]⟩
theorem checked15 : row15.valid := by decide +kernel

def row16 : CodeWitness :=
  ⟨17, #[131015,62],
   #[0,6,7,8,9,10,11,12,13,14,15,16,3,4,5,1,2],
   #[102399,126976],
   #[102399,32767],
   #[[0],[0,1]],
   #[[0],[0,1]]⟩
theorem checked16 : row16.valid := by decide +kernel

def row17 : CodeWitness :=
  ⟨17, #[131041],
   #[0,5,6,7,8,9,10,11,12,13,14,15,16],
   #[8191],
   #[8191],
   #[[0]],
   #[[0]]⟩
theorem checked17 : row17.valid := by decide +kernel

def row18 : CodeWitness :=
  ⟨17, #[131057],
   #[0,4,5,6,7,8,9,10,11,12,13,14,15,16],
   #[16383],
   #[16383],
   #[[0]],
   #[[0]]⟩
theorem checked18 : row18.valid := by decide +kernel

def row19 : CodeWitness :=
  ⟨17, #[131057,3],
   #[0,4,5,6,7,8,9,10,11,12,13,14,15,16,1],
   #[16383,16385],
   #[16385,16383],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked19 : row19.valid := by decide +kernel

def row20 : CodeWitness :=
  ⟨17, #[131057,15],
   #[0,4,5,6,7,8,9,10,11,12,13,14,15,16,1,2,3],
   #[16383,114689],
   #[114689,16383],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked20 : row20.valid := by decide +kernel

def row21 : CodeWitness :=
  ⟨17, #[131065,3],
   #[0,3,4,5,6,7,8,9,10,11,12,13,14,15,16,1],
   #[32767,32769],
   #[32769,32767],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked21 : row21.valid := by decide +kernel

def row22 : CodeWitness :=
  ⟨17, #[131068],
   #[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],
   #[32767],
   #[32767],
   #[[0]],
   #[[0]]⟩
theorem checked22 : row22.valid := by decide +kernel

def row23 : CodeWitness :=
  ⟨17, #[131069],
   #[0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],
   #[65535],
   #[65535],
   #[[0]],
   #[[0]]⟩
theorem checked23 : row23.valid := by decide +kernel

def row24 : CodeWitness :=
  ⟨17, #[131069,3],
   #[0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,1],
   #[65535,65537],
   #[65537,65535],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked24 : row24.valid := by decide +kernel

def row25 : CodeWitness :=
  ⟨17, #[131070],
   #[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],
   #[65535],
   #[65535],
   #[[0]],
   #[[0]]⟩
theorem checked25 : row25.valid := by decide +kernel

def row26 : CodeWitness :=
  ⟨17, #[131070,1],
   #[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,0],
   #[65535,65536],
   #[65536,65535],
   #[[1],[0]],
   #[[1],[0]]⟩
theorem checked26 : row26.valid := by decide +kernel

def row27 : CodeWitness :=
  ⟨17, #[131071],
   #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],
   #[131071],
   #[131071],
   #[[0]],
   #[[0]]⟩
theorem checked27 : row27.valid := by decide +kernel

def row28 : CodeWitness :=
  ⟨18, #[131073,8193,4097,2049,257,129,65,33,17,9,3],
   #[0,1,3,4,5,6,7,8,11,12,13,17],
   #[2049,1025,513,257,129,65,33,17,9,5,3],
   #[2049,1025,513,257,129,65,33,17,9,5,3],
   #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10]],
   #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10]]⟩
theorem checked28 : row28.valid := by decide +kernel

def row29 : CodeWitness :=
  ⟨18, #[131073,43521,171],
   #[0,9,11,13,15,1,3,5,7,17],
   #[513,31,481],
   #[513,481,31],
   #[[0],[2],[1]],
   #[[0],[2],[1]]⟩
theorem checked29 : row29.valid := by decide +kernel

end MartonPFR.BinaryRows.Equivalences.Rows2970
