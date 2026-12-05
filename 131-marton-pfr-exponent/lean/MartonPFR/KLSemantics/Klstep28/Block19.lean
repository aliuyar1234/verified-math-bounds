import MartonPFR.KLSemantics.Klstep28.Data

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def entry153 : CheckedKLRow := ⟨153, 1, (.bridge ⟨#[16777216,8392704,4198400,2101248,1052672,528384,266240,135168,69632,36864,20480,12288,2049,1025,513,257,129,65,33,17,9,5,3], #[8392704,4198400,2101248,1052672,528384,266240,135168,69632,36864,20480,12288,2049,1025,513,257,129,65,33,17,9,5,3], #[16777216,8392704,4198400,2101248,1052672,528384,266240,135168,69632,36864,20480,12288,2050,1026,514,258,130,66,34,18,10,6], 4097, 4097, #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12,22],[13,22],[14,22],[15,22],[16,22],[17,22],[18,22],[19,22],[20,22],[21,22]], []⟩ d1590 d1591 d1600 d1606)⟩
theorem checked153 : entry153.valid table rows columns.size = true := by decide +kernel

def entry154 : CheckedKLRow := ⟨154, 1, (.bridge ⟨#[96,25,5,3], #[96,25,5,3], #[25,5,3], 33, 33, #[[0],[1],[2],[3]], #[[1],[2],[3]], []⟩ d1607 d1608 d1611 d1614)⟩
theorem checked154 : entry154.valid table rows columns.size = true := by decide +kernel

def entry155 : CheckedKLRow := ⟨155, 1, (.positive d1615)⟩
theorem checked155 : entry155.valid table rows columns.size = true := by decide +kernel

def entry156 : CheckedKLRow := ⟨156, 1, (.positive d1616)⟩
theorem checked156 : entry156.valid table rows columns.size = true := by decide +kernel

def entry157 : CheckedKLRow := ⟨157, 1, (.positive d1617)⟩
theorem checked157 : entry157.valid table rows columns.size = true := by decide +kernel

def entry186 : CheckedKLRow := ⟨186, 1, (.bridge ⟨#[16760892,15423,1023], #[16760892,15423,1023], #[], 1, 1, #[[0],[1],[2]], #[], []⟩ d433 d1618 d1620 d438)⟩
theorem checked186 : entry186.valid table rows columns.size = true := by decide +kernel

def entry187 : CheckedKLRow := ⟨187, 1, (.bridge ⟨#[255], #[255], #[], 1, 1, #[[0]], #[], []⟩ d541 d1621 d1623 d546)⟩
theorem checked187 : entry187.valid table rows columns.size = true := by decide +kernel

def entry188 : CheckedKLRow := ⟨188, 1, (.bridge ⟨#[4095], #[4095], #[], 1, 1, #[[0]], #[], []⟩ d1624 d1625 d1627 d1628)⟩
theorem checked188 : entry188.valid table rows columns.size = true := by decide +kernel


end MartonPFR.Certificate.Klstep28.Semantic
