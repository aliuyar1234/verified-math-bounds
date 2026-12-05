import MartonPFR.KLSemantics.Klstep9.Data

open Convexity

namespace MartonPFR.Certificate.Klstep9.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def entry25 : CheckedKLRow := ⟨25, 1, (.bridge ⟨#[256,249,3], #[249,3], #[505,3], 5, 5, #[[1],[2]], #[[0,1],[2]], []⟩ d262 d263 d266 d271)⟩
theorem checked25 : entry25.valid table rows columns.size = true := by decide +kernel

def entry26 : CheckedKLRow := ⟨26, 1, (.bridge ⟨#[256,249,6], #[249,6], #[505,6], 3, 3, #[[1],[2]], #[[0,1],[2]], []⟩ d272 d273 d277 d281)⟩
theorem checked26 : entry26.valid table rows columns.size = true := by decide +kernel

def entry27 : CheckedKLRow := ⟨27, 1, (.bridge ⟨#[32,25,6], #[25,6], #[57,6], 3, 3, #[[1],[2]], #[[0,1],[2]], []⟩ d282 d283 d288 d295)⟩
theorem checked27 : entry27.valid table rows columns.size = true := by decide +kernel

def entry28 : CheckedKLRow := ⟨28, 1, (.bridge ⟨#[786432,262089,48,5,3], #[262089,48,5,3], #[1048521,48,5,3], 24, 24, #[[1],[2],[3],[4]], #[[0,1],[2],[3],[4]], []⟩ d296 d297 d302 d308)⟩
theorem checked28 : entry28.valid table rows columns.size = true := by decide +kernel

def entry29 : CheckedKLRow := ⟨29, 1, (.bridge ⟨#[524319,262175,131103,65567,32799,16415,8223,4127,2079,1055,543,495], #[262175,131103,65567,32799,16415,8223,4127,2079,1055,543,495], #[524319,262175,131103,65567,32799,16415,8223,4127,2079,1055,543,495], 15, 15, #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11]], []⟩ d309 d310 d317 d317)⟩
theorem checked29 : entry29.valid table rows columns.size = true := by decide +kernel

def entry30 : CheckedKLRow := ⟨30, 1, (.bridge ⟨#[524800,262656,131584,66048,33280,16896,8704,4608,2560,1536,255], #[262656,131584,66048,33280,16896,8704,4608,2560,1536,255], #[524800,262656,131584,66048,33280,16896,8704,4608,2560,1536,255], 783, 783, #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10]], []⟩ d318 d319 d324 d324)⟩
theorem checked30 : entry30.valid table rows columns.size = true := by decide +kernel

def entry31 : CheckedKLRow := ⟨31, 1, (.bridge ⟨#[96,27,6], #[27,6], #[123,6], 1, 1, #[[1],[2]], #[[0,1],[2]], []⟩ d325 d326 d331 d338)⟩
theorem checked31 : entry31.valid table rows columns.size = true := by decide +kernel

def entry32 : CheckedKLRow := ⟨32, 1, (.bridge ⟨#[24576,8191], #[32767], #[8191], 7, 7, #[[0,1]], #[[1]], []⟩ d339 d340 d345 d349)⟩
theorem checked32 : entry32.valid table rows columns.size = true := by decide +kernel


end MartonPFR.Certificate.Klstep9.Semantic
