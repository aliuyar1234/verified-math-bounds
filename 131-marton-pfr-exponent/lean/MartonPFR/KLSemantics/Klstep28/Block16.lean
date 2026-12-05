import MartonPFR.KLSemantics.Klstep28.Data

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def entry129 : CheckedKLRow := ⟨129, 1, (.bridge ⟨#[1921,66,34,18,10,6], #[1921,66,34,18,10,6], #[66,34,18,10,6], 3, 3, #[[0],[1],[2],[3],[4],[5]], #[[1],[2],[3],[4],[5]], []⟩ d661 d1411 d1413 d666)⟩
theorem checked129 : entry129.valid table rows columns.size = true := by decide +kernel

def entry130 : CheckedKLRow := ⟨130, 1, (.bridge ⟨#[2041,6], #[2041,6], #[6], 3, 3, #[[0],[1]], #[[1]], []⟩ d12 d1414 d1416 d17)⟩
theorem checked130 : entry130.valid table rows columns.size = true := by decide +kernel

def entry131 : CheckedKLRow := ⟨131, 1, (.bridge ⟨#[2050,1026,514,258,130,66,34,18,10,6], #[2050,1026,514,258,130,66,34,18,10,6], #[2050,1026,514,258,130,66,34,18,10,6], 3, 3, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9]], []⟩ d1417 d1418 d1421 d1421)⟩
theorem checked131 : entry131.valid table rows columns.size = true := by decide +kernel

def entry132 : CheckedKLRow := ⟨132, 1, (.bridge ⟨#[2097156,1048580,524292,262148,131076,65540,32772,16388,8196,4100,2052,1028,516,260,132,68,36,20,12,3], #[2097156,1048580,524292,262148,131076,65540,32772,16388,8196,4100,2052,1028,516,260,132,68,36,20,12,3], #[2097156,1048580,524292,262148,131076,65540,32772,16388,8196,4100,2052,1028,516,260,132,68,36,20,12], 5, 5, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18]], []⟩ d40 d1422 d1424 d45)⟩
theorem checked132 : entry132.valid table rows columns.size = true := by decide +kernel

def entry133 : CheckedKLRow := ⟨133, 1, (.bridge ⟨#[135,120], #[255], #[135], 15, 15, #[[0,1]], #[[0]], []⟩ d1425 d1426 d1429 d1433)⟩
theorem checked133 : entry133.valid table rows columns.size = true := by decide +kernel

def entry134 : CheckedKLRow := ⟨134, 1, (.bridge ⟨#[3], #[3], #[], 1, 1, #[[0]], #[], []⟩ d1434 d1435 d1438 d1442)⟩
theorem checked134 : entry134.valid table rows columns.size = true := by decide +kernel

def entry135 : CheckedKLRow := ⟨135, 1, (.bridge ⟨#[31], #[31], #[], 1, 1, #[[0]], #[], []⟩ d1443 d1444 d1447 d1451)⟩
theorem checked135 : entry135.valid table rows columns.size = true := by decide +kernel

def entry136 : CheckedKLRow := ⟨136, 1, (.bridge ⟨#[322,129,34,18,10,6], #[322,129,34,18,10,6], #[322,34,18,10,6], 3, 3, #[[0],[1],[2],[3],[4],[5]], #[[0],[2],[3],[4],[5]], []⟩ d1452 d1453 d1456 d1460)⟩
theorem checked136 : entry136.valid table rows columns.size = true := by decide +kernel


end MartonPFR.Certificate.Klstep28.Semantic
