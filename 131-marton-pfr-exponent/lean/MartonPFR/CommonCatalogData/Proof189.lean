import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source945 : OrdinarySource := .rule 14 0 (.revcond ⟨#[16257], #[], 127, 0, #[], []⟩ d8691 d8724 d8694 d8726)
theorem checked945 : source945.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source946 : OrdinarySource := .rule 7 0 (.revcond ⟨#[33,25,7], #[30], 65, 7, #[[1,2]], [2]⟩ d6996 d8727 d6998 d8729)
theorem checked946 : source946.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source947 : OrdinarySource := .rule 7 0 (.revcond ⟨#[76,44,3], #[76,47], 28, 0, #[[0],[1,2]], []⟩ d8735 d8736 d8732 d8739)
theorem checked947 : source947.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source948 : OrdinarySource := .rule 32 0 (.cyclic d8742 d8745 d2589 d8746 d8748 #[[1],[0,1]] #[[0,1],[0]])
theorem checked948 : source948.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source949 : OrdinarySource := .rule 16 0 (.bridge ⟨#[32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2], #[32770,16386,8194,4098,2050,1026,514,258,130,66,34,18,10,6], #[], 3, 1, #[[0,14],[1,14],[2,14],[3,14],[4,14],[5,14],[6,14],[7,14],[8,14],[9,14],[10,14],[11,14],[12,14],[13,14]], #[], [14]⟩ d8749 d56 d8750 d6242)
theorem checked949 : source949.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
