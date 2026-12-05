import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source540 : OrdinarySource := .rule 8 0 (.revcond ⟨#[130,66,34,18,10,6], #[66,34,18,10,6], 3, 0, #[[1],[2],[3],[4],[5]], []⟩ d1189 d5337 d1188 d5340)
theorem checked540 : source540.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source541 : OrdinarySource := .rule 9 0 (.revcond ⟨#[135,71,63], #[71,63], 263, 0, #[[1],[2]], []⟩ d5341 d5342 d5345 d5348)
theorem checked541 : source541.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source542 : OrdinarySource := .rule 8 0 (.revcond ⟨#[152,88,56,4,2], #[158,94,62], 31, 0, #[[0,3,4],[1,3,4],[2,3,4]], []⟩ d5355 d5356 d5352 d5359)
theorem checked542 : source542.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source543 : OrdinarySource := .rule 14 0 (.revcond ⟨#[15360,1023], #[16383], 255, 0, #[[0,1]], []⟩ d5369 d5370 d5366 d5372)
theorem checked543 : source543.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source544 : OrdinarySource := .rule 16 0 (.revcond ⟨#[16386,8194,4098,2050,1026,514,258,130,66,34,18,10,6], #[16392,8200,4104,2056,1032,520,264,136,72,40,24,6], 32771, 16386, #[[0,11],[1,11],[2,11],[3,11],[4,11],[5,11],[6,11],[7,11],[8,11],[9,11],[10,11],[12]], [0]⟩ d4873 d4879 d5374 d4876)
theorem checked544 : source544.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
