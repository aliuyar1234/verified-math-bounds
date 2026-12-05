import MartonPFR.KLSemantics.Klstep9.Data

open Convexity

namespace MartonPFR.Certificate.Klstep9.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def entry137 : CheckedKLRow := ⟨137, 1, (.bridge ⟨#[62], #[62], #[62], 7, 7, #[[0]], #[[0]], []⟩ d1400 d1401 d1404 d1404)⟩
theorem checked137 : entry137.valid table rows columns.size = true := by decide +kernel

def entry138 : CheckedKLRow := ⟨138, 1, (.bridge ⟨#[65535], #[65535], #[], 1, 1, #[[0]], #[], []⟩ d1405 d490 d493 d1408)⟩
theorem checked138 : entry138.valid table rows columns.size = true := by decide +kernel

def entry139 : CheckedKLRow := ⟨139, 1, (.bridge ⟨#[65664,32896,16512,8320,4224,2176,1152,640,384,3], #[65664,32896,16512,8320,4224,2176,1152,640,384,3], #[65664,32896,16512,8320,4224,2176,1152,640,384], 129, 129, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8]], []⟩ d1409 d1410 d1413 d1417)⟩
theorem checked139 : entry139.valid table rows columns.size = true := by decide +kernel

def entry140 : CheckedKLRow := ⟨140, 1, (.bridge ⟨#[7], #[7], #[], 1, 1, #[[0]], #[], []⟩ d1418 d1419 d1422 d1426)⟩
theorem checked140 : entry140.valid table rows columns.size = true := by decide +kernel

def entry141 : CheckedKLRow := ⟨141, 1, (.bridge ⟨#[7], #[7], #[7], 9, 9, #[[0]], #[[0]], []⟩ d1427 d1428 d1431 d1431)⟩
theorem checked141 : entry141.valid table rows columns.size = true := by decide +kernel

def entry142 : CheckedKLRow := ⟨142, 1, (.bridge ⟨#[8185,6], #[8185,6], #[6], 3, 3, #[[0],[1]], #[[1]], []⟩ d351 d1432 d1434 d356)⟩
theorem checked142 : entry142.valid table rows columns.size = true := by decide +kernel

def entry143 : CheckedKLRow := ⟨143, 1, (.bridge ⟨#[8256,4160,2112,1088,576,320,192,3], #[8256,4160,2112,1088,576,320,192,3], #[8256,4160,2112,1088,576,320,192], 65, 65, #[[0],[1],[2],[3],[4],[5],[6],[7]], #[[0],[1],[2],[3],[4],[5],[6]], []⟩ d1435 d1436 d1439 d1443)⟩
theorem checked143 : entry143.valid table rows columns.size = true := by decide +kernel

def entry144 : CheckedKLRow := ⟨144, 1, (.bridge ⟨#[16777216,8392704,4198400,2101248,1052672,528384,266240,135168,69632,36864,20480,12288,2049,1025,513,257,129,65,33,17,9,5,3], #[8392704,4198400,2101248,1052672,528384,266240,135168,69632,36864,20480,12288,2049,1025,513,257,129,65,33,17,9,5,3], #[16777216,8392704,4198400,2101248,1052672,528384,266240,135168,69632,36864,20480,12288,2050,1026,514,258,130,66,34,18,10,6], 4097, 4097, #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12,22],[13,22],[14,22],[15,22],[16,22],[17,22],[18,22],[19,22],[20,22],[21,22]], []⟩ d1444 d1445 d1454 d1460)⟩
theorem checked144 : entry144.valid table rows columns.size = true := by decide +kernel


end MartonPFR.Certificate.Klstep9.Semantic
