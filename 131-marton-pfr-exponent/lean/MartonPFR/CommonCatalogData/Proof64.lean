import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source320 : OrdinarySource := .rule 12 2730 (.revcond ⟨#[1024,672,256,64,16,8,4,2,1], #[1025,673,257,65,17,9,5,3], 2048, 1, #[[0,8],[1,8],[2,8],[3,8],[4,8],[5,8],[6,8],[7,8]], [8]⟩ d3551 d3114 d3548 d3554)
theorem checked320 : source320.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source321 : OrdinarySource := .rule 19 174762 (.revcond ⟨#[65536,20480,1344,21], #[65557,20501,1365], 262144, 21, #[[0,3],[1,3],[2,3]], [3]⟩ d3567 d3568 d3564 d3571)
theorem checked321 : source321.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source322 : OrdinarySource := .rule 65 12297829382473034410 (.revcond ⟨#[24499581972895498325,95701492081623125,373833953443925,1460288880725,1426063445,5570645,21845], #[24499583433184378880,95702952370503680,375294242324480,1426063445,5570645,21845], 4294967296, 1460288880725, #[[0,3],[1,3],[2,3],[4],[5],[6]], [3]⟩ d3577 d3578 d3574 d3583)
theorem checked322 : source322.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source323 : OrdinarySource := .rule 31 715827882 (.revcond ⟨#[1431633920,21760,85], #[1431633920,21845], 5570560, 85, #[[0],[1,2]], [2]⟩ d3588 d3589 d3585 d3590)
theorem checked323 : source323.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source324 : OrdinarySource := .rule 21 699050 (.revcond ⟨#[1048576,262144,81920,5461], #[1130496,344064,5461], 1365, 81920, #[[0,2],[1,2],[3]], [2]⟩ d3603 d3604 d3600 d3608)
theorem checked324 : source324.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
