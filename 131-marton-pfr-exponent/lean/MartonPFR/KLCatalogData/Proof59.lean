import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source295 : KLSource := .elementary (.coarsen ⟨#[1025,769,129,65,33,17,9,5,3], #[1028,769,129,68,33,17,9,3], 2049, 0, #[[0,7],[1],[2],[3,7],[4],[5],[6],[8]], []⟩ d265 d3796)
theorem checked295 : source295.check meanings = true := by decide +kernel

def source296 : KLSource := .elementary (.coarsen ⟨#[1027,515,387,35,19,11,7], #[1027,515,387,19,11,7], 96, 35, #[[0],[1],[2],[4],[5],[6]], [3]⟩ d3802 d3803)
theorem checked296 : source296.check meanings = true := by decide +kernel

def source297 : KLSource := .elementary (.coarsen ⟨#[10485760,6291456,655360,393216,61455,3855,255], #[10485760,6291456,655360,393216,65280,255], 196623, 0, #[[0],[1],[2],[3],[4,5],[6]], []⟩ d3813 d3825)
theorem checked297 : source297.check meanings = true := by decide +kernel

def source298 : KLSource := .elementary (.coarsen ⟨#[1536,385,17,9,5,3], #[1536,17,9,5,3], 97, 385, #[[0],[2],[3],[4],[5]], [1]⟩ d1452 d3832)
theorem checked298 : source298.check meanings = true := by decide +kernel

def source299 : KLSource := .elementary (.coarsen ⟨#[1572864,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[1572864,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 524289, 0, #[[0],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18]], []⟩ d3833 d3834)
theorem checked299 : source299.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
