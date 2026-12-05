import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source235 : KLSource := .elementary (.bridge ⟨#[1024,1017,6], #[1017,6], #[2041,6], 3, 3, #[[1],[2]], #[[0,1],[2]], []⟩ d3226 d3227 d3232 d3239)
theorem checked235 : source235.check meanings = true := by decide +kernel

def source236 : KLSource := .elementary (.bridge ⟨#[3145728,1032252,15423,1023], #[1032252,15423,1023], #[4177980,15423,1023], 1, 1, #[[1],[2],[3]], #[[0,1],[2],[3]], []⟩ d3240 d3241 d3246 d3253)
theorem checked236 : source236.check meanings = true := by decide +kernel

def source237 : KLSource := .elementary (.bridge ⟨#[2097156,1048580,524292,262148,131076,65540,32772,16388,8196,4100,2052,1028,516,260,132,68,36,20,12,3], #[1048580,524292,262148,131076,65540,32772,16388,8196,4100,2052,1028,516,260,132,68,36,20,12,3], #[2097156,1048580,524292,262148,131076,65540,32772,16388,8196,4100,2052,1028,516,260,132,68,36,20,12,3], 5, 5, #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19]], []⟩ d3254 d3255 d3259 d3259)
theorem checked237 : source237.check meanings = true := by decide +kernel

def source238 : KLSource := .elementary (.bridge ⟨#[384,123,6], #[123,6], #[507,6], 1, 1, #[[1],[2]], #[[0,1],[2]], []⟩ d3260 d3261 d3266 d3273)
theorem checked238 : source238.check meanings = true := by decide +kernel

def source239 : KLSource := .elementary (.bridge ⟨#[768,129,66,34,18,10,6], #[129,66,34,18,10,6], #[897,66,34,18,10,6], 3, 3, #[[1],[2],[3],[4],[5],[6]], #[[0,1],[2],[3],[4],[5],[6]], []⟩ d3274 d3275 d3280 d3286)
theorem checked239 : source239.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
