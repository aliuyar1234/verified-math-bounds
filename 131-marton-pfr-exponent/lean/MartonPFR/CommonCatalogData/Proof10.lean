import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source50 : OrdinarySource := .rule 36 0 (.cond ⟨#[34359742464,17179873280,8589938688,4294971392,2147487744,1073745920,536875008,268439552,134221824,67112960,33558528,16781312,8392704,4198400,2101248,1052672,528384,266240,135168,69632,36864,20480,12288,2049,1025,513,257,129,65,33,17,9,5,3], #[34359742464,17179873280,8589938688,4294971392,2147487744,1073745920,536875008,268439552,134221824,67112960,33558528,16781312,8392704,4198400,2101248,1052672,528384,266240,135168,69632,36864,20480,12288,2050,1026,514,258,130,66,34,18,10,6], 4097, 0, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22],[23,33],[24,33],[25,33],[26,33],[27,33],[28,33],[29,33],[30,33],[31,33],[32,33]], []⟩ d440 d449)
theorem checked50 : source50.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source51 : OrdinarySource := .rule 6 0 (.cond ⟨#[36,20,12,3], #[36,20,12], 5, 0, #[[0],[1],[2]], []⟩ d450 d451)
theorem checked51 : source51.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source52 : OrdinarySource := .rule 12 0 (.cond ⟨#[3648,448,35,31], #[3968,35,31], 67, 0, #[[0,1],[2],[3]], []⟩ d452 d461)
theorem checked52 : source52.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source53 : OrdinarySource := .rule 12 0 (.cond ⟨#[513,256,129,64,33,17,9,5,3], #[769,193,33,17,9,5,3], 3073, 0, #[[0,1],[2,3],[4],[5],[6],[7],[8]], []⟩ d471 d472)
theorem checked53 : source53.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source54 : OrdinarySource := .rule 10 0 (.cond ⟨#[515,259,195,48,11,7], #[515,259,195,11,7], 19, 0, #[[0],[1],[2],[4],[5]], []⟩ d473 d474)
theorem checked54 : source54.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
