import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source115 : OrdinarySource := .rule 14 0 (.revcond ⟨#[12288,4095], #[16383], 6143, 0, #[[0,1]], []⟩ d144 d1178 d1180 d1184)
theorem checked115 : source115.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source116 : OrdinarySource := .rule 18 0 (.revcond ⟨#[122895,7695,271,255], #[130560,271,255], 131087, 0, #[[0,1],[2],[3]], []⟩ d789 d224 d792 d221)
theorem checked116 : source116.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source117 : OrdinarySource := .rule 8 0 (.revcond ⟨#[130,66,34,18,10,6], #[130,66,34,18,12], 65, 0, #[[0],[1],[2],[3],[4,5]], []⟩ d1190 d1199 d1187 d1196)
theorem checked117 : source117.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source118 : OrdinarySource := .rule 9 0 (.revcond ⟨#[131,99,31], #[131,31], 259, 0, #[[0],[2]], []⟩ d848 d1200 d851 d1203)
theorem checked118 : source118.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source119 : OrdinarySource := .rule 18 0 (.revcond ⟨#[131073,65537,32769,16385,8193,4097,2049,1536,257,129,65,33,17,9,5,3], #[131073,65537,32769,16385,8193,4097,2049,1536,384,65,33,17,9,5,3], 513, 0, #[[0],[1],[2],[3],[4],[5],[6],[7],[8,9],[10],[11],[12],[13],[14],[15]], []⟩ d146 d1215 d1219 d1211)
theorem checked119 : source119.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
