import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source910 : OrdinarySource := .rule 13 0 (.revcond ⟨#[4098,2050,1026,514,258,130,66,34,18,10,6], #[4104,2056,1032,520,264,136,72,40,24,6], 3, 0, #[[0,9],[1,9],[2,9],[3,9],[4,9],[5,9],[6,9],[7,9],[8,9],[10]], []⟩ d7350 d8442 d7349 d8439)
theorem checked910 : source910.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source911 : OrdinarySource := .rule 13 0 (.revcond ⟨#[4098,2050,1026,514,258,130,66,34,18,10,6], #[4128,2080,1056,544,288,160,96,18,10,6], 3, 0, #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7],[8],[9],[10]], []⟩ d7350 d8451 d7349 d8448)
theorem checked911 : source911.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source912 : OrdinarySource := .rule 4 0 (.revcond ⟨#[5,2], #[7], 9, 0, #[[0,1]], []⟩ d8458 d5199 d8455 d5202)
theorem checked912 : source912.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source913 : OrdinarySource := .rule 17 0 (.revcond ⟨#[65568,32800,16416,8224,4128,2080,1056,544,288,160,96], #[65792,33024,16640,8448,4352,2304,1280,768,160,96], 63, 0, #[[0,8],[1,8],[2,8],[3,8],[4,8],[5,8],[6,8],[7,8],[9],[10]], []⟩ d8394 d8467 d8397 d8464)
theorem checked913 : source913.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source914 : OrdinarySource := .rule 8 0 (.revcond ⟨#[7], #[], 248, 7, #[], [0]⟩ d8474 d8475 d8471 d8476)
theorem checked914 : source914.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
