import MartonPFR.KLSemantics.Klstep28.Data

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def entry97 : CheckedKLRow := ⟨97, 1, (.coarsen ⟨#[8388608,4194304,2097152,1110016,1044480,2048,1024,512,271,255], #[9498624,5304320,3207168,1044480,2319,1295,783,255], 61455, 0, #[[0,3],[1,3],[2,3],[4],[5,8],[6,8],[7,8],[9]], []⟩ d1098 d1099)⟩
theorem checked97 : entry97.valid table rows columns.size = true := by decide +kernel

def entry98 : CheckedKLRow := ⟨98, 1, (.coarsen ⟨#[960,32,23,8], #[992,31], 103, 0, #[[0,1],[2,3]], []⟩ d1114 d1115)⟩
theorem checked98 : entry98.valid table rows columns.size = true := by decide +kernel

def entry99 : CheckedKLRow := ⟨99, 1, (.coarsen ⟨#[8,4,2], #[10,6], 1, 2, #[[0,2],[1,2]], [2]⟩ d1116 d1117)⟩
theorem checked99 : entry99.valid table rows columns.size = true := by decide +kernel

def entry100 : CheckedKLRow := ⟨100, 1, (.coarsen ⟨#[1024,512,256,128,64,32,16,8,4,2], #[1026,514,258,130,66,34,18,10,6], 1, 2, #[[0,9],[1,9],[2,9],[3,9],[4,9],[5,9],[6,9],[7,9],[8,9]], [9]⟩ d1118 d1119)⟩
theorem checked100 : entry100.valid table rows columns.size = true := by decide +kernel

def entry101 : CheckedKLRow := ⟨101, 1, (.coarsen ⟨#[128,64,32,16,8,4,2], #[130,66,34,18,10,6], 1, 2, #[[0,6],[1,6],[2,6],[3,6],[4,6],[5,6]], [6]⟩ d1120 d1121)⟩
theorem checked101 : entry101.valid table rows columns.size = true := by decide +kernel

def entry102 : CheckedKLRow := ⟨102, 1, (.coarsen ⟨#[16,8,4,2], #[18,10,6], 1, 2, #[[0,3],[1,3],[2,3]], [3]⟩ d1122 d1123)⟩
theorem checked102 : entry102.valid table rows columns.size = true := by decide +kernel

def entry103 : CheckedKLRow := ⟨103, 1, (.coarsen ⟨#[2048,1024,512,256,128,64,32,16,8,6], #[2054,1030,518,262,134,70,38,22,14], 1, 6, #[[0,9],[1,9],[2,9],[3,9],[4,9],[5,9],[6,9],[7,9],[8,9]], [9]⟩ d1124 d1125)⟩
theorem checked103 : entry103.valid table rows columns.size = true := by decide +kernel

def entry104 : CheckedKLRow := ⟨104, 1, (.coarsen ⟨#[256,128,64,32,16,8,4,2], #[258,130,66,34,18,10,6], 1, 2, #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7]], [7]⟩ d1126 d1127)⟩
theorem checked104 : entry104.valid table rows columns.size = true := by decide +kernel


end MartonPFR.Certificate.Klstep28.Semantic
