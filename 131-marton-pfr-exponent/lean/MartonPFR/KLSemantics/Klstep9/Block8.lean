import MartonPFR.KLSemantics.Klstep9.Data

open Convexity

namespace MartonPFR.Certificate.Klstep9.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def entry65 : CheckedKLRow := ⟨65, 1, (.shannon ⟨#[8189,2], #[8190,1], #[8191], #[8188,2,1], #[[0,1]], #[[0,1]], #[[1],[1],[0,1]], #[[0],[],[0]]⟩ d721 d723 d724 d713)⟩
theorem checked65 : entry65.valid table rows columns.size = true := by decide +kernel

def entry66 : CheckedKLRow := ⟨66, 1, (.coarsen ⟨#[1025,513,97,17,9,5,3], #[1025,513,17,9,5,3], 385, 0, #[[0],[1],[3],[4],[5],[6]], []⟩ d725 d726)⟩
theorem checked66 : entry66.valid table rows columns.size = true := by decide +kernel

def entry67 : CheckedKLRow := ⟨67, 1, (.coarsen ⟨#[1025,769,129,65,33,17,9,5,3], #[1028,769,129,68,33,17,9,3], 2049, 0, #[[0,7],[1],[2],[3,7],[4],[5],[6],[8]], []⟩ d727 d736)⟩
theorem checked67 : entry67.valid table rows columns.size = true := by decide +kernel

def entry68 : CheckedKLRow := ⟨68, 1, (.coarsen ⟨#[1025,769,129,65,33,17,9,5,3], #[769,129,65,33,17,9,5,3], 2049, 0, #[[1],[2],[3],[4],[5],[6],[7],[8]], []⟩ d727 d737)⟩
theorem checked68 : entry68.valid table rows columns.size = true := by decide +kernel

def entry69 : CheckedKLRow := ⟨69, 1, (.coarsen ⟨#[10485760,6291456,655360,393216,61455,3855,255], #[10485760,6291456,655360,393216,65280,255], 196623, 0, #[[0],[1],[2],[3],[4,5],[6]], []⟩ d748 d761)⟩
theorem checked69 : entry69.valid table rows columns.size = true := by decide +kernel

def entry70 : CheckedKLRow := ⟨70, 1, (.coarsen ⟨#[1536,385,17,9,5,3], #[1536,17,9,5,3], 97, 385, #[[0],[2],[3],[4],[5]], [1]⟩ d770 d780)⟩
theorem checked70 : entry70.valid table rows columns.size = true := by decide +kernel

def entry71 : CheckedKLRow := ⟨71, 1, (.coarsen ⟨#[1536,387,67,35,19,11,7], #[1536,387,35,19,11,7], 515, 0, #[[0],[1],[3],[4],[5],[6]], []⟩ d781 d782)⟩
theorem checked71 : entry71.valid table rows columns.size = true := by decide +kernel

def entry72 : CheckedKLRow := ⟨72, 1, (.coarsen ⟨#[1572864,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[1572864,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 524289, 0, #[[0],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18]], []⟩ d783 d784)⟩
theorem checked72 : entry72.valid table rows columns.size = true := by decide +kernel


end MartonPFR.Certificate.Klstep9.Semantic
