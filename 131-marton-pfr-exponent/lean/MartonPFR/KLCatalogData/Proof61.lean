import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source305 : KLSource := .elementary (.bridge ⟨#[1048521,48,5,3], #[1048521,48,5,3], #[48,5,3], 24, 24, #[[0],[1],[2],[3]], #[[1],[2],[3]], []⟩ d3481 d3894 d3899 d3486)
theorem checked305 : source305.check meanings = true := by decide +kernel

def source306 : KLSource := .elementary (.bridge ⟨#[15], #[15], #[], 1, 1, #[[0]], #[], []⟩ d1766 d3900 d3902 d1765)
theorem checked306 : source306.check meanings = true := by decide +kernel

def source307 : KLSource := .elementary (.bridge ⟨#[1921,66,34,18,10,6], #[1921,66,34,18,10,6], #[66,34,18,10,6], 3, 3, #[[0],[1],[2],[3],[4],[5]], #[[1],[2],[3],[4],[5]], []⟩ d3762 d3903 d3905 d3767)
theorem checked307 : source307.check meanings = true := by decide +kernel

def source308 : KLSource := .elementary (.bridge ⟨#[2041,6], #[2041,6], #[6], 3, 3, #[[0],[1]], #[[1]], []⟩ d3227 d3906 d3908 d3232)
theorem checked308 : source308.check meanings = true := by decide +kernel

def source309 : KLSource := .elementary (.bridge ⟨#[2050,1026,514,258,130,66,34,18,10,6], #[2050,1026,514,258,130,66,34,18,10,6], #[2050,1026,514,258,130,66,34,18,10,6], 3, 3, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9]], []⟩ d3909 d3910 d3912 d3912)
theorem checked309 : source309.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
