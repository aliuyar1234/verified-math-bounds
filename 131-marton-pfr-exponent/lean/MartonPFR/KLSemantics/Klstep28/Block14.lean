import MartonPFR.KLSemantics.Klstep28.Data

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def entry113 : CheckedKLRow := ⟨113, 1, (.coarsen ⟨#[24,4,2,1], #[25,5,3], 32, 1, #[[0,3],[1,3],[2,3]], [3]⟩ d1321 d1322)⟩
theorem checked113 : entry113.valid table rows columns.size = true := by decide +kernel

def entry114 : CheckedKLRow := ⟨114, 1, (.coarsen ⟨#[2048,1536,256,128,64,32,16,8,4,2,1], #[2049,1537,257,129,65,33,17,9,5,3], 4096, 1, #[[0,10],[1,10],[2,10],[3,10],[4,10],[5,10],[6,10],[7,10],[8,10],[9,10]], [10]⟩ d1323 d1324)⟩
theorem checked114 : entry114.valid table rows columns.size = true := by decide +kernel

def entry115 : CheckedKLRow := ⟨115, 1, (.coarsen ⟨#[48,8,4,2,1], #[49,9,5,3], 64, 1, #[[0,4],[1,4],[2,4],[3,4]], [4]⟩ d1325 d1326)⟩
theorem checked115 : entry115.valid table rows columns.size = true := by decide +kernel

def entry116 : CheckedKLRow := ⟨116, 1, (.coarsen ⟨#[524303,262159,131087,61455,3855,255], #[655360,393216,61455,3855,255], 65536, 131087, #[[0,2],[1,2],[3],[4],[5]], [2]⟩ d1327 d1328)⟩
theorem checked116 : entry116.valid table rows columns.size = true := by decide +kernel

def entry117 : CheckedKLRow := ⟨117, 1, (.coarsen ⟨#[32,16,4,2,1], #[33,17,5,3], 8, 1, #[[0,4],[1,4],[2,4],[3,4]], [4]⟩ d1329 d1330)⟩
theorem checked117 : entry117.valid table rows columns.size = true := by decide +kernel

def entry118 : CheckedKLRow := ⟨118, 1, (.bridge ⟨#[], #[], #[], 65535, 65535, #[], #[], []⟩ d1331 d1332 d1333 d1333)⟩
theorem checked118 : entry118.valid table rows columns.size = true := by decide +kernel

def entry119 : CheckedKLRow := ⟨119, 1, (.bridge ⟨#[103,24], #[103,24], #[24], 40, 40, #[[0],[1]], #[[1]], []⟩ d1334 d1335 d1337 d1341)⟩
theorem checked119 : entry119.valid table rows columns.size = true := by decide +kernel

def entry120 : CheckedKLRow := ⟨120, 1, (.bridge ⟨#[1048521,48,5,3], #[1048521,48,5,3], #[48,5,3], 24, 24, #[[0],[1],[2],[3]], #[[1],[2],[3]], []⟩ d344 d1342 d1347 d349)⟩
theorem checked120 : entry120.valid table rows columns.size = true := by decide +kernel


end MartonPFR.Certificate.Klstep28.Semantic
