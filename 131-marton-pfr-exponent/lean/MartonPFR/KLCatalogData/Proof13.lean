import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source65 : KLSource := .elementary (.bridge ⟨#[], #[], #[], 65535, 65535, #[], #[], []⟩ d717 d718 d719 d719)
theorem checked65 : source65.check meanings = true := by decide +kernel

def source66 : KLSource := .elementary (.bridge ⟨#[12,3], #[12,3], #[12], 5, 5, #[[0],[1]], #[[0]], []⟩ d720 d721 d724 d728)
theorem checked66 : source66.check meanings = true := by decide +kernel

def source67 : KLSource := .elementary (.bridge ⟨#[12288,2049,1025,513,257,129,65,33,17,9,5,3], #[12288,2049,1025,513,257,129,65,33,17,9,5,3], #[2049,1025,513,257,129,65,33,17,9,5,3], 4097, 4097, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11]], #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11]], []⟩ d729 d730 d733 d737)
theorem checked67 : source67.check meanings = true := by decide +kernel

def source68 : KLSource := .elementary (.bridge ⟨#[12582912,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[12582912,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 4194305, 4194305, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21]], #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21]], []⟩ d738 d739 d740 d743)
theorem checked68 : source68.check meanings = true := by decide +kernel

def source69 : KLSource := .elementary (.bridge ⟨#[132,68,36,20,12,3], #[132,68,36,20,12,3], #[132,68,36,20,12], 5, 5, #[[0],[1],[2],[3],[4],[5]], #[[0],[1],[2],[3],[4]], []⟩ d744 d745 d748 d752)
theorem checked69 : source69.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
