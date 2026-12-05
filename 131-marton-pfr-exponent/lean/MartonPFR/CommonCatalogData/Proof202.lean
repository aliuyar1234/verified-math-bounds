import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1010 : OrdinarySource := .rule 4 0 (.revcond ⟨#[7], #[], 9, 0, #[], []⟩ d5199 d9208 d5202 d9209)
theorem checked1010 : source1010.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1011 : OrdinarySource := .rule 17 0 (.revcond ⟨#[81920,49152,2053,1029,517,261,36,20,12], #[81920,49152,2304,1280,768,36,20,12], 29127, 0, #[[0],[1],[2,5],[3,5],[4,5],[6],[7],[8]], []⟩ d9217 d9155 d9214 d9221)
theorem checked1011 : source1011.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1012 : OrdinarySource := .rule 9 0 (.sub ⟨#[400,80,48,8,4,2,1], #[385,64,32,16,9,5,3], #[401,80,48,9,5,3], #[384,64,32,16,8,4,2,1], #[[0,6],[1],[2],[3,6],[4,6],[5,6]], #[[0,3],[1,3],[2,3],[4],[5],[6]], #[[6],[0,1,6],[0,2,6],[0,6],[3],[4],[5],[6]], #[[0],[0],[0],[0],[],[],[],[]]⟩ d9224 d9227 d9228 d9231)
theorem checked1012 : source1012.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1013 : OrdinarySource := .rule 7 0 (.cyclic d9236 d9240 d9242 d9243 d9143 #[[0],[1],[4],[2,3,4],[2,4]] #[[0],[1],[2,4],[3,4],[2]])
theorem checked1013 : source1013.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1014 : OrdinarySource := .rule 14 0 (.bridge ⟨#[8192,4096,2048,1024,512,256,128,64,32,16,8,4,2], #[8194,4098,2050,1026,514,258,130,66,34,18,10,6], #[], 3, 1, #[[0,12],[1,12],[2,12],[3,12],[4,12],[5,12],[6,12],[7,12],[8,12],[9,12],[10,12],[11,12]], #[], [12]⟩ d741 d56 d744 d739)
theorem checked1014 : source1014.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
