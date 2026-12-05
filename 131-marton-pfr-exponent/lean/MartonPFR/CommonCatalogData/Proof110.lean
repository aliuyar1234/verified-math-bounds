import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source550 : OrdinarySource := .rule 6 0 (.revcond ⟨#[36,16,8,2], #[62], 7, 0, #[[0,1,2,3]], []⟩ d5435 d1840 d5432 d1839)
theorem checked550 : source550.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source551 : OrdinarySource := .rule 9 0 (.revcond ⟨#[384,127], #[511], 191, 0, #[[0,1]], []⟩ d5436 d5437 d5442 d5447)
theorem checked551 : source551.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source552 : OrdinarySource := .rule 9 0 (.revcond ⟨#[450,58,6], #[504,6], 3, 0, #[[0,1],[2]], []⟩ d5448 d5456 d5459 d5453)
theorem checked552 : source552.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source553 : OrdinarySource := .rule 9 0 (.revcond ⟨#[504,6], #[510], 31, 0, #[[0,1]], []⟩ d5465 d5466 d5462 d5468)
theorem checked553 : source553.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source554 : OrdinarySource := .rule 10 0 (.revcond ⟨#[512,256,128,64,16,8,4,2,1], #[513,257,129,65,17,9,5,3], 33, 0, #[[0,8],[1,8],[2,8],[3,8],[4,8],[5,8],[6,8],[7,8]], []⟩ d5471 d5472 d5470 d5474)
theorem checked554 : source554.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
