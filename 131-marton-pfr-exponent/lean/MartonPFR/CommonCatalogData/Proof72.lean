import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source360 : OrdinarySource := .rule 33 2863311530 (.revcond ⟨#[5726535680,65621,21845], #[5726535680,21845], 22282325, 0, #[[0],[2]], []⟩ d3335 d3943 d3944 d3946)
theorem checked360 : source360.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source361 : OrdinarySource := .rule 20 699050 (.revcond ⟨#[655360,393216,8193,2048,512,129,65,33,17,9,5,3], #[655360,393216,10753,129,65,33,17,9,5,3], 229377, 0, #[[0],[1],[2,3,4],[5],[6],[7],[8],[9],[10],[11]], []⟩ d3353 d3354 d3349 d3949)
theorem checked361 : source361.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source362 : OrdinarySource := .rule 19 174762 (.revcond ⟨#[65557,20501,1365], #[20501,1365], 262165, 0, #[[1],[2]], []⟩ d3568 d3950 d3571 d3953)
theorem checked362 : source362.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source363 : OrdinarySource := .rule 17 43690 (.revcond ⟨#[81920,5461], #[87381], 17749, 0, #[[0,1]], []⟩ d3954 d3955 d3960 d3965)
theorem checked363 : source363.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source364 : OrdinarySource := .rule 7 42 (.revcond ⟨#[84,1], #[85], 80, 0, #[[0,1]], []⟩ d3973 d3980 d3969 d3977)
theorem checked364 : source364.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
