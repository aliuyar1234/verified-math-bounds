import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source70 : OrdinarySource := .rule 2 0 (.revcond ⟨#[2], #[], 1, 2, #[], [0]⟩ d601 d602 d599 d604)
theorem checked70 : source70.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source71 : OrdinarySource := .rule 3 0 (.revcond ⟨#[6], #[], 1, 6, #[], [0]⟩ d608 d609 d607 d611)
theorem checked71 : source71.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source72 : OrdinarySource := .rule 4 0 (.revcond ⟨#[8,4,2], #[10,6], 1, 2, #[[0,2],[1,2]], [2]⟩ d617 d618 d616 d621)
theorem checked72 : source72.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source73 : OrdinarySource := .rule 11 0 (.revcond ⟨#[1024,512,256,128,64,32,16,8,4,2], #[1026,514,258,130,66,34,18,10,6], 1, 2, #[[0,9],[1,9],[2,9],[3,9],[4,9],[5,9],[6,9],[7,9],[8,9]], [9]⟩ d628 d22 d627 d28)
theorem checked73 : source73.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source74 : OrdinarySource := .rule 8 0 (.revcond ⟨#[128,64,32,16,8,6], #[134,70,38,22,14], 1, 6, #[[0,5],[1,5],[2,5],[3,5],[4,5]], [5]⟩ d637 d638 d636 d641)
theorem checked74 : source74.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
