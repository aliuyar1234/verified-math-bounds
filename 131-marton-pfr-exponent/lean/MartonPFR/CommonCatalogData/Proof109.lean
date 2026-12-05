import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source545 : OrdinarySource := .rule 9 0 (.revcond ⟨#[185,121,5,3], #[121,5,3], 313, 0, #[[1],[2],[3]], []⟩ d5139 d5375 d5142 d5378)
theorem checked545 : source545.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source546 : OrdinarySource := .rule 16 0 (.revcond ⟨#[2048,1024,512,256,36,20,12], #[2304,1280,768,36,20,12], 61895, 0, #[[0,3],[1,3],[2,3],[4],[5],[6]], []⟩ d5390 d5391 d5387 d5395)
theorem checked546 : source546.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source547 : OrdinarySource := .rule 9 0 (.revcond ⟨#[231,23,15], #[23,15], 263, 0, #[[1],[2]], []⟩ d5396 d5397 d5400 d5403)
theorem checked547 : source547.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source548 : OrdinarySource := .rule 9 0 (.revcond ⟨#[258,130,66,34,18,10,6], #[272,144,80,48,10,6], 3, 0, #[[0,4],[1,4],[2,4],[3,4],[5],[6]], []⟩ d1753 d5412 d1752 d5409)
theorem checked548 : source548.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source549 : OrdinarySource := .rule 6 0 (.revcond ⟨#[32,16,14], #[46,30], 3, 0, #[[0,2],[1,2]], []⟩ d5422 d5423 d5419 d5426)
theorem checked549 : source549.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
