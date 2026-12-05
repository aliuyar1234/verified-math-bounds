import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source80 : OrdinarySource := .rule 17 0 (.revcond ⟨#[65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2], #[65538,32770,16386,8194,4098,2050,1026,514,258,130,66,34,18,10,6], 1, 2, #[[0,15],[1,15],[2,15],[3,15],[4,15],[5,15],[6,15],[7,15],[8,15],[9,15],[10,15],[11,15],[12,15],[13,15],[14,15]], [15]⟩ d726 d727 d725 d730)
theorem checked80 : source80.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source81 : OrdinarySource := .rule 14 0 (.revcond ⟨#[8192,4096,2048,1024,512,256,128,64,32,16,8,4,2], #[8194,4098,2050,1026,514,258,130,66,34,18,10,6], 1, 2, #[[0,12],[1,12],[2,12],[3,12],[4,12],[5,12],[6,12],[7,12],[8,12],[9,12],[10,12],[11,12]], [12]⟩ d740 d741 d739 d744)
theorem checked81 : source81.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source82 : OrdinarySource := .rule 14 0 (.revcond ⟨#[8192,4096,2048,1024,512,256,128,64,32,16,8,4], #[8196,4100,2052,1028,516,260,132,68,36,20,12], 1, 4, #[[0,11],[1,11],[2,11],[3,11],[4,11],[5,11],[6,11],[7,11],[8,11],[9,11],[10,11]], [11]⟩ d753 d754 d752 d757)
theorem checked82 : source82.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source83 : OrdinarySource := .rule 21 0 (.revcond ⟨#[786432,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1], #[786433,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 1048576, 1, #[[0,18],[1,18],[2,18],[3,18],[4,18],[5,18],[6,18],[7,18],[8,18],[9,18],[10,18],[11,18],[12,18],[13,18],[14,18],[15,18],[16,18],[17,18]], [18]⟩ d770 d771 d767 d774)
theorem checked83 : source83.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source84 : OrdinarySource := .rule 18 0 (.revcond ⟨#[122880,7680,256,240,15], #[122895,7695,271,255], 131072, 15, #[[0,4],[1,4],[2,4],[3,4]], [4]⟩ d788 d789 d785 d792)
theorem checked84 : source84.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
