import MartonPFR.KLSemantics.Klstep28.Data

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def entry137 : CheckedKLRow := ⟨137, 1, (.bridge ⟨#[3221225472,536870913,268435457,134217729,67108865,33554433,16777217,8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[3221225472,536870913,268435457,134217729,67108865,33554433,16777217,8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[536870913,268435457,134217729,67108865,33554433,16777217,8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 1073741825, 1073741825, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22],[23],[24],[25],[26],[27],[28],[29]], #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22],[23],[24],[25],[26],[27],[28],[29]], []⟩ d1461 d1462 d1465 d1469)⟩
theorem checked137 : entry137.valid table rows columns.size = true := by decide +kernel

def entry138 : CheckedKLRow := ⟨138, 1, (.bridge ⟨#[32770,16386,8194,4098,2050,1026,514,387,66,34,18,10,6], #[32770,16386,8194,4098,2050,1026,514,387,66,34,18,10,6], #[32770,16386,8194,4098,2050,1026,514,66,34,18,10,6], 130, 130, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12]], #[[0],[1],[2],[3],[4],[5],[6],[8],[9],[10],[11],[12]], []⟩ d1470 d1471 d1474 d1477)⟩
theorem checked138 : entry138.valid table rows columns.size = true := by decide +kernel

def entry139 : CheckedKLRow := ⟨139, 1, (.bridge ⟨#[36,20,12,3], #[36,20,12,3], #[36,20,12], 5, 5, #[[0],[1],[2],[3]], #[[0],[1],[2]], []⟩ d1478 d1479 d1482 d1486)⟩
theorem checked139 : entry139.valid table rows columns.size = true := by decide +kernel

def entry140 : CheckedKLRow := ⟨140, 1, (.bridge ⟨#[3776,448,49,15], #[3776,448,49,15], #[3776,448,62], 193, 193, #[[0],[1],[2],[3]], #[[0],[1],[2,3]], []⟩ d1487 d1488 d1494 d1498)⟩
theorem checked140 : entry140.valid table rows columns.size = true := by decide +kernel

def entry141 : CheckedKLRow := ⟨141, 1, (.bridge ⟨#[3855,128,64,32,31], #[3855,159,95,63], #[3855,128,64,32], 15, 16, #[[0],[1,4],[2,4],[3,4]], #[[0],[1],[2],[3]], [4]⟩ d1499 d1500 d1510 d1521)⟩
theorem checked141 : entry141.valid table rows columns.size = true := by decide +kernel

def entry142 : CheckedKLRow := ⟨142, 1, (.bridge ⟨#[4089,3], #[4089,3], #[4089,3], 5, 5, #[[0],[1]], #[[0],[1]], []⟩ d1 d1522 d4 d4)⟩
theorem checked142 : entry142.valid table rows columns.size = true := by decide +kernel

def entry143 : CheckedKLRow := ⟨143, 1, (.bridge ⟨#[44,28], #[44,28], #[44,28], 13, 13, #[[0],[1]], #[[0],[1]], []⟩ d1523 d1524 d1527 d1527)⟩
theorem checked143 : entry143.valid table rows columns.size = true := by decide +kernel

def entry144 : CheckedKLRow := ⟨144, 1, (.bridge ⟨#[44,28,3], #[44,28,3], #[44,28], 13, 13, #[[0],[1],[2]], #[[0],[1]], []⟩ d1528 d1524 d1527 d1531)⟩
theorem checked144 : entry144.valid table rows columns.size = true := by decide +kernel


end MartonPFR.Certificate.Klstep28.Semantic
