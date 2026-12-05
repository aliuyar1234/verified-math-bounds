import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source295 : OrdinarySource := .rule 16 43690 (.cond ⟨#[40960,20480,1025,673,257,65,17,9,5,3], #[40960,20480,1025,257,65,17,9,5,3], 14337, 0, #[[0],[1],[2],[4],[5],[6],[7],[8],[9]], []⟩ d3296 d3297)
theorem checked295 : source295.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source296 : OrdinarySource := .rule 13 2730 (.cond ⟨#[4100,1028,260,68,36,20,12,3], #[4104,1032,264,72,40,24,3], 6, 4100, #[[0,6],[1,6],[2,6],[3,6],[4,6],[5,6],[7]], [0]⟩ d3305 d3312)
theorem checked296 : source296.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source297 : OrdinarySource := .rule 33 2863311530 (.cond ⟨#[5704253525,22282325,65621,21845], #[5726535680,65621,21845], 22282240, 22282325, #[[0,1],[2],[3]], [1]⟩ d3325 d3334)
theorem checked297 : source297.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source298 : OrdinarySource := .rule 33 2863311530 (.cond ⟨#[5726535680,65621,21845], #[5726535680,21845], 22282325, 65621, #[[0],[2]], [1]⟩ d3335 d3343)
theorem checked298 : source298.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source299 : OrdinarySource := .rule 20 699050 (.cond ⟨#[655360,393216,8193,2048,512,129,65,33,17,9,5,3], #[655360,393216,10753,129,65,33,17,9,5,3], 229377, 0, #[[0],[1],[2,3,4],[5],[6],[7],[8],[9],[10],[11]], []⟩ d3353 d3354)
theorem checked299 : source299.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
