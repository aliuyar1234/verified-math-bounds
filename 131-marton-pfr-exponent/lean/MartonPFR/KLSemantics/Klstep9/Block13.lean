import MartonPFR.KLSemantics.Klstep9.Data

open Convexity

namespace MartonPFR.Certificate.Klstep9.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def entry105 : CheckedKLRow := ⟨105, 1, (.coarsen ⟨#[2048,1536,256,128,64,32,16,8,4,2,1], #[2049,1537,257,129,65,33,17,9,5,3], 4096, 1, #[[0,10],[1,10],[2,10],[3,10],[4,10],[5,10],[6,10],[7,10],[8,10],[9,10]], [10]⟩ d1192 d1193)⟩
theorem checked105 : entry105.valid table rows columns.size = true := by decide +kernel

def entry106 : CheckedKLRow := ⟨106, 1, (.coarsen ⟨#[48,8,4,2,1], #[49,9,5,3], 64, 1, #[[0,4],[1,4],[2,4],[3,4]], [4]⟩ d1194 d1195)⟩
theorem checked106 : entry106.valid table rows columns.size = true := by decide +kernel

def entry107 : CheckedKLRow := ⟨107, 1, (.coarsen ⟨#[524303,262159,131087,61455,3855,255], #[655360,393216,61455,3855,255], 65536, 131087, #[[0,2],[1,2],[3],[4],[5]], [2]⟩ d1196 d1197)⟩
theorem checked107 : entry107.valid table rows columns.size = true := by decide +kernel

def entry108 : CheckedKLRow := ⟨108, 1, (.coarsen ⟨#[32,16,4,2,1], #[33,17,5,3], 8, 1, #[[0,4],[1,4],[2,4],[3,4]], [4]⟩ d1198 d1199)⟩
theorem checked108 : entry108.valid table rows columns.size = true := by decide +kernel

def entry109 : CheckedKLRow := ⟨109, 1, (.bridge ⟨#[], #[], #[], 65535, 65535, #[], #[], []⟩ d1200 d1201 d1202 d1202)⟩
theorem checked109 : entry109.valid table rows columns.size = true := by decide +kernel

def entry110 : CheckedKLRow := ⟨110, 1, (.bridge ⟨#[103,24], #[103,24], #[24], 40, 40, #[[0],[1]], #[[1]], []⟩ d1203 d1204 d1206 d1210)⟩
theorem checked110 : entry110.valid table rows columns.size = true := by decide +kernel

def entry111 : CheckedKLRow := ⟨111, 1, (.bridge ⟨#[1048521,48,5,3], #[1048521,48,5,3], #[48,5,3], 24, 24, #[[0],[1],[2],[3]], #[[1],[2],[3]], []⟩ d297 d1211 d1216 d302)⟩
theorem checked111 : entry111.valid table rows columns.size = true := by decide +kernel

def entry112 : CheckedKLRow := ⟨112, 1, (.bridge ⟨#[12582912,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[12582912,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 4194305, 4194305, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21]], #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21]], []⟩ d1217 d1218 d1221 d1224)⟩
theorem checked112 : entry112.valid table rows columns.size = true := by decide +kernel


end MartonPFR.Certificate.Klstep9.Semantic
