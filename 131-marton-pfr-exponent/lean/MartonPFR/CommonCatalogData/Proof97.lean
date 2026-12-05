import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source485 : OrdinarySource := .rule 24 0 (.cond ⟨#[8392704,4198400,2101248,1052672,528384,266240,135168,69632,36864,20480,12288,2049,1025,513,257,129,65,33,17,9,5,3], #[8650752,4456448,2359296,1310720,786432,135168,69632,36864,20480,12288,2049,1025,513,257,129,65,33,17,9,5,3], 262145, 0, #[[0,5],[1,5],[2,5],[3,5],[4,5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21]], []⟩ d5013 d5023)
theorem checked485 : source485.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source486 : OrdinarySource := .rule 7 0 (.cond ⟨#[88,39], #[88], 31, 39, #[[0]], [1]⟩ d5024 d5025)
theorem checked486 : source486.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source487 : OrdinarySource := .rule 7 0 (.cond ⟨#[96,17,15], #[17,15], 33, 0, #[[1],[2]], []⟩ d5026 d5027)
theorem checked487 : source487.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source488 : OrdinarySource := .rule 8 0 (.revcond ⟨#[144,80,48,8,4,2], #[146,82,50,10,6], 1, 2, #[[0,5],[1,5],[2,5],[3,5],[4,5]], [5]⟩ d5032 d4623 d5031 d4627)
theorem checked488 : source488.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source489 : OrdinarySource := .rule 15 0 (.revcond ⟨#[16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2], #[16386,8194,4098,2050,1026,514,258,130,66,34,18,10,6], 1, 2, #[[0,13],[1,13],[2,13],[3,13],[4,13],[5,13],[6,13],[7,13],[8,13],[9,13],[10,13],[11,13],[12,13]], [13]⟩ d5035 d5036 d5034 d5038)
theorem checked489 : source489.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
