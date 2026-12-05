import MartonPFR.KLSemantics.Klstep9.Data

open Convexity

namespace MartonPFR.Certificate.Klstep9.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def entry89 : CheckedKLRow := ⟨89, 1, (.coarsen ⟨#[8,4,2], #[10,6], 1, 2, #[[0,2],[1,2]], [2]⟩ d983 d984)⟩
theorem checked89 : entry89.valid table rows columns.size = true := by decide +kernel

def entry90 : CheckedKLRow := ⟨90, 1, (.coarsen ⟨#[1024,512,256,128,64,32,16,8,4,2], #[1026,514,258,130,66,34,18,10,6], 1, 2, #[[0,9],[1,9],[2,9],[3,9],[4,9],[5,9],[6,9],[7,9],[8,9]], [9]⟩ d985 d986)⟩
theorem checked90 : entry90.valid table rows columns.size = true := by decide +kernel

def entry91 : CheckedKLRow := ⟨91, 1, (.coarsen ⟨#[128,64,32,16,8,4,2], #[130,66,34,18,10,6], 1, 2, #[[0,6],[1,6],[2,6],[3,6],[4,6],[5,6]], [6]⟩ d987 d988)⟩
theorem checked91 : entry91.valid table rows columns.size = true := by decide +kernel

def entry92 : CheckedKLRow := ⟨92, 1, (.coarsen ⟨#[16,8,4,2], #[18,10,6], 1, 2, #[[0,3],[1,3],[2,3]], [3]⟩ d989 d990)⟩
theorem checked92 : entry92.valid table rows columns.size = true := by decide +kernel

def entry93 : CheckedKLRow := ⟨93, 1, (.coarsen ⟨#[2048,1024,512,256,128,64,32,16,8,6], #[2054,1030,518,262,134,70,38,22,14], 1, 6, #[[0,9],[1,9],[2,9],[3,9],[4,9],[5,9],[6,9],[7,9],[8,9]], [9]⟩ d991 d992)⟩
theorem checked93 : entry93.valid table rows columns.size = true := by decide +kernel

def entry94 : CheckedKLRow := ⟨94, 1, (.coarsen ⟨#[2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256], #[2097408,1048832,524544,262400,131328,65792,33024,16640,8448,4352,2304,1280,768], 1, 256, #[[0,13],[1,13],[2,13],[3,13],[4,13],[5,13],[6,13],[7,13],[8,13],[9,13],[10,13],[11,13],[12,13]], [13]⟩ d993 d994)⟩
theorem checked94 : entry94.valid table rows columns.size = true := by decide +kernel

def entry95 : CheckedKLRow := ⟨95, 1, (.coarsen ⟨#[256,128,64,32,16,8,4,2], #[258,130,66,34,18,10,6], 1, 2, #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7]], [7]⟩ d995 d996)⟩
theorem checked95 : entry95.valid table rows columns.size = true := by decide +kernel

def entry96 : CheckedKLRow := ⟨96, 1, (.coarsen ⟨#[32768,16384,8192,6144,1024,512,256,192], #[32960,16576,8384,6336,1216,704,448], 1, 192, #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7]], [7]⟩ d997 d998)⟩
theorem checked96 : entry96.valid table rows columns.size = true := by decide +kernel


end MartonPFR.Certificate.Klstep9.Semantic
