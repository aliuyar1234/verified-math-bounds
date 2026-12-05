import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source260 : KLSource := .elementary (.bridge ⟨#[786432,262089,48,5,3], #[262089,48,5,3], #[1048521,48,5,3], 24, 24, #[[1],[2],[3],[4]], #[[0,1],[2],[3],[4]], []⟩ d3480 d3481 d3486 d3492)
theorem checked260 : source260.check meanings = true := by decide +kernel

def source261 : KLSource := .elementary (.bridge ⟨#[524319,262175,131103,65567,32799,16415,8223,4127,2079,1055,543,495], #[262175,131103,65567,32799,16415,8223,4127,2079,1055,543,495], #[524319,262175,131103,65567,32799,16415,8223,4127,2079,1055,543,495], 15, 15, #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11]], []⟩ d3493 d3494 d3501 d3501)
theorem checked261 : source261.check meanings = true := by decide +kernel

def source262 : KLSource := .elementary (.bridge ⟨#[524800,262656,131584,66048,33280,16896,8704,4608,2560,1536,255], #[262656,131584,66048,33280,16896,8704,4608,2560,1536,255], #[524800,262656,131584,66048,33280,16896,8704,4608,2560,1536,255], 783, 783, #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10]], []⟩ d3502 d3503 d3508 d3508)
theorem checked262 : source262.check meanings = true := by decide +kernel

def source263 : KLSource := .elementary (.bridge ⟨#[96,27,6], #[27,6], #[123,6], 1, 1, #[[1],[2]], #[[0,1],[2]], []⟩ d3509 d3510 d3514 d3518)
theorem checked263 : source263.check meanings = true := by decide +kernel

def source264 : KLSource := .elementary (.bridge ⟨#[24576,8191], #[32767], #[8191], 7, 7, #[[0,1]], #[[1]], []⟩ d3519 d3520 d3525 d3529)
theorem checked264 : source264.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
