import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source560 : OrdinarySource := .rule 17 0 (.revcond ⟨#[7695,271,255], #[271,255], 130560, 7695, #[[1],[2]], [0]⟩ d5007 d5008 d5004 d5530)
theorem checked560 : source560.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source561 : OrdinarySource := .rule 10 0 (.revcond ⟨#[770,130,66,50,14], #[832,192,50,14], 3, 0, #[[0,2],[1,2],[3],[4]], []⟩ d5531 d5539 d5542 d5536)
theorem checked561 : source561.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source562 : OrdinarySource := .rule 14 0 (.cond ⟨#[1028,516,260,20,12], #[1280,768,20,12], 14563, 260, #[[0,2],[1,2],[3],[4]], [2]⟩ d5549 d5227)
theorem checked562 : source562.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source563 : OrdinarySource := .rule 16 0 (.cond ⟨#[4096,2048,1024,512,36,20,12], #[4608,2560,1536,36,20,12], 57799, 512, #[[0,3],[1,3],[2,3],[4],[5],[6]], [3]⟩ d5560 d5561)
theorem checked563 : source563.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source564 : OrdinarySource := .rule 33 0 (.cond ⟨#[8055029760,505282560,33423360,65536,61455,3855,255], #[8055029760,505282560,33423360,61455,3855,255], 1966095, 65536, #[[0],[1],[2],[4],[5],[6]], [3]⟩ d5567 d5187)
theorem checked564 : source564.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
