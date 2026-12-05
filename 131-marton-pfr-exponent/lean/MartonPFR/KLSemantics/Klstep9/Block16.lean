import MartonPFR.KLSemantics.Klstep9.Data

open Convexity

namespace MartonPFR.Certificate.Klstep9.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def entry129 : CheckedKLRow := ⟨129, 1, (.bridge ⟨#[32767], #[32767], #[], 1, 1, #[[0]], #[], []⟩ d1342 d1343 d1346 d1350)⟩
theorem checked129 : entry129.valid table rows columns.size = true := by decide +kernel

def entry130 : CheckedKLRow := ⟨130, 1, (.bridge ⟨#[36,20,12,3], #[36,20,12,3], #[36,20,12], 5, 5, #[[0],[1],[2],[3]], #[[0],[1],[2]], []⟩ d1351 d1352 d1355 d1359)⟩
theorem checked130 : entry130.valid table rows columns.size = true := by decide +kernel

def entry131 : CheckedKLRow := ⟨131, 1, (.bridge ⟨#[3776,448,49,15], #[3776,448,49,15], #[3776,448,62], 193, 193, #[[0],[1],[2],[3]], #[[0],[1],[2,3]], []⟩ d1360 d1361 d1367 d1371)⟩
theorem checked131 : entry131.valid table rows columns.size = true := by decide +kernel

def entry132 : CheckedKLRow := ⟨132, 1, (.bridge ⟨#[4089,3], #[4089,3], #[4089,3], 5, 5, #[[0],[1]], #[[0],[1]], []⟩ d1 d1372 d4 d4)⟩
theorem checked132 : entry132.valid table rows columns.size = true := by decide +kernel

def entry133 : CheckedKLRow := ⟨133, 1, (.bridge ⟨#[44,28], #[44,28], #[44,28], 13, 13, #[[0],[1]], #[[0],[1]], []⟩ d1373 d1374 d1377 d1377)⟩
theorem checked133 : entry133.valid table rows columns.size = true := by decide +kernel

def entry134 : CheckedKLRow := ⟨134, 1, (.bridge ⟨#[44,28,3], #[44,28,3], #[44,28], 13, 13, #[[0],[1],[2]], #[[0],[1]], []⟩ d1378 d1374 d1377 d1381)⟩
theorem checked134 : entry134.valid table rows columns.size = true := by decide +kernel

def entry135 : CheckedKLRow := ⟨135, 1, (.bridge ⟨#[440,71], #[440,71], #[71], 135, 192, #[[0],[1]], #[[1]], [1]⟩ d1382 d1383 d1386 d1390)⟩
theorem checked135 : entry135.valid table rows columns.size = true := by decide +kernel

def entry136 : CheckedKLRow := ⟨136, 1, (.bridge ⟨#[520,385,97,17,5,3], #[520,385,97,17,5,3], #[385,97,17,5,3], 9, 9, #[[0],[1],[2],[3],[4],[5]], #[[1],[2],[3],[4],[5]], []⟩ d1391 d1392 d1395 d1399)⟩
theorem checked136 : entry136.valid table rows columns.size = true := by decide +kernel


end MartonPFR.Certificate.Klstep9.Semantic
