import MartonPFR.KLSemantics.Klstep28.Data

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def entry25 : CheckedKLRow := ⟨25, 1, (.bridge ⟨#[4294967327,2147483679,1073741855,536870943,268435487,134217759,67108895,33554463,16777247,8388639,4194335,2097183,1048607,524319,262175,131103,65567,32799,16415,8223,4127,2079,1055,543,495], #[2147483679,1073741855,536870943,268435487,134217759,67108895,33554463,16777247,8388639,4194335,2097183,1048607,524319,262175,131103,65567,32799,16415,8223,4127,2079,1055,543,495], #[4294967327,2147483679,1073741855,536870943,268435487,134217759,67108895,33554463,16777247,8388639,4194335,2097183,1048607,524319,262175,131103,65567,32799,16415,8223,4127,2079,1055,543,495], 15, 15, #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22],[23],[24]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22],[23],[24]], []⟩ d260 d261 d268 d268)⟩
theorem checked25 : entry25.valid table rows columns.size = true := by decide +kernel

def entry26 : CheckedKLRow := ⟨26, 1, (.bridge ⟨#[256,240,15], #[240,15], #[496,15], 23, 23, #[[1],[2]], #[[0,1],[2]], []⟩ d269 d270 d275 d281)⟩
theorem checked26 : entry26.valid table rows columns.size = true := by decide +kernel

def entry27 : CheckedKLRow := ⟨27, 1, (.bridge ⟨#[786432,245820,15423,1023], #[245820,15423,1023], #[1032252,15423,1023], 1, 1, #[[1],[2],[3]], #[[0,1],[2],[3]], []⟩ d282 d283 d288 d295)⟩
theorem checked27 : entry27.valid table rows columns.size = true := by decide +kernel

def entry28 : CheckedKLRow := ⟨28, 1, (.bridge ⟨#[256,247,15], #[247,15], #[503,15], 7, 7, #[[1],[2]], #[[0,1],[2]], []⟩ d296 d297 d303 d308)⟩
theorem checked28 : entry28.valid table rows columns.size = true := by decide +kernel

def entry29 : CheckedKLRow := ⟨29, 1, (.bridge ⟨#[256,249,3], #[249,3], #[505,3], 5, 5, #[[1],[2]], #[[0,1],[2]], []⟩ d309 d310 d313 d318)⟩
theorem checked29 : entry29.valid table rows columns.size = true := by decide +kernel

def entry30 : CheckedKLRow := ⟨30, 1, (.bridge ⟨#[256,249,6], #[249,6], #[505,6], 3, 3, #[[1],[2]], #[[0,1],[2]], []⟩ d319 d320 d324 d328)⟩
theorem checked30 : entry30.valid table rows columns.size = true := by decide +kernel

def entry31 : CheckedKLRow := ⟨31, 1, (.bridge ⟨#[32,25,6], #[25,6], #[57,6], 3, 3, #[[1],[2]], #[[0,1],[2]], []⟩ d329 d330 d335 d342)⟩
theorem checked31 : entry31.valid table rows columns.size = true := by decide +kernel

def entry32 : CheckedKLRow := ⟨32, 1, (.bridge ⟨#[786432,262089,48,5,3], #[262089,48,5,3], #[1048521,48,5,3], 24, 24, #[[1],[2],[3],[4]], #[[0,1],[2],[3],[4]], []⟩ d343 d344 d349 d355)⟩
theorem checked32 : entry32.valid table rows columns.size = true := by decide +kernel


end MartonPFR.Certificate.Klstep28.Semantic
