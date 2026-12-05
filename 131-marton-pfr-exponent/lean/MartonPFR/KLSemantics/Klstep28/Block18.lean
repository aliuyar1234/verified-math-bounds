import MartonPFR.KLSemantics.Klstep28.Data

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def entry145 : CheckedKLRow := ⟨145, 1, (.bridge ⟨#[440,71], #[440,71], #[71], 135, 192, #[[0],[1]], #[[1]], [1]⟩ d1532 d1533 d1536 d1540)⟩
theorem checked145 : entry145.valid table rows columns.size = true := by decide +kernel

def entry146 : CheckedKLRow := ⟨146, 1, (.bridge ⟨#[520,385,97,17,5,3], #[520,385,97,17,5,3], #[385,97,17,5,3], 9, 9, #[[0],[1],[2],[3],[4],[5]], #[[1],[2],[3],[4],[5]], []⟩ d1541 d1542 d1545 d1549)⟩
theorem checked146 : entry146.valid table rows columns.size = true := by decide +kernel

def entry147 : CheckedKLRow := ⟨147, 1, (.bridge ⟨#[62], #[62], #[62], 7, 7, #[[0]], #[[0]], []⟩ d1550 d1551 d1554 d1554)⟩
theorem checked147 : entry147.valid table rows columns.size = true := by decide +kernel

def entry148 : CheckedKLRow := ⟨148, 1, (.bridge ⟨#[65664,32896,16512,8320,4224,2176,1152,640,384,3], #[65664,32896,16512,8320,4224,2176,1152,640,384,3], #[65664,32896,16512,8320,4224,2176,1152,640,384], 129, 129, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8]], []⟩ d1555 d1556 d1559 d1563)⟩
theorem checked148 : entry148.valid table rows columns.size = true := by decide +kernel

def entry149 : CheckedKLRow := ⟨149, 1, (.bridge ⟨#[7], #[7], #[], 1, 1, #[[0]], #[], []⟩ d1564 d1565 d1568 d1572)⟩
theorem checked149 : entry149.valid table rows columns.size = true := by decide +kernel

def entry150 : CheckedKLRow := ⟨150, 1, (.bridge ⟨#[7], #[7], #[7], 9, 9, #[[0]], #[[0]], []⟩ d1573 d1574 d1577 d1577)⟩
theorem checked150 : entry150.valid table rows columns.size = true := by decide +kernel

def entry151 : CheckedKLRow := ⟨151, 1, (.bridge ⟨#[8185,6], #[8185,6], #[6], 3, 3, #[[0],[1]], #[[1]], []⟩ d410 d1578 d1580 d415)⟩
theorem checked151 : entry151.valid table rows columns.size = true := by decide +kernel

def entry152 : CheckedKLRow := ⟨152, 1, (.bridge ⟨#[8256,4160,2112,1088,576,320,192,3], #[8256,4160,2112,1088,576,320,192,3], #[8256,4160,2112,1088,576,320,192], 65, 65, #[[0],[1],[2],[3],[4],[5],[6],[7]], #[[0],[1],[2],[3],[4],[5],[6]], []⟩ d1581 d1582 d1585 d1589)⟩
theorem checked152 : entry152.valid table rows columns.size = true := by decide +kernel


end MartonPFR.Certificate.Klstep28.Semantic
