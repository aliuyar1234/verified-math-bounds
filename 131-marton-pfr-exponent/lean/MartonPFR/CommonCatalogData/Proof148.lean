import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source740 : OrdinarySource := .rule 10 0 (.revcond ⟨#[771,195,19,15], #[780,204,28], 35, 15, #[[0,3],[1,3],[2,3]], [3]⟩ d6801 d7111 d6804 d7114)
theorem checked740 : source740.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source741 : OrdinarySource := .rule 23 0 (.revcond ⟨#[8126464,253952,7423,1023], #[8126464,253952,7936], 24831, 1023, #[[0],[1],[2,3]], [3]⟩ d7125 d7134 d7122 d7131)
theorem checked741 : source741.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source742 : OrdinarySource := .rule 14 0 (.revcond ⟨#[8194,4098,2050,1026,770,192,34,18,10,6,1], #[8195,4099,2051,1027,771,192,35,19,11,7], 67, 0, #[[0,10],[1,10],[2,10],[3,10],[4,10],[5],[6,10],[7,10],[8,10],[9,10]], []⟩ d7144 d7145 d7140 d7148)
theorem checked742 : source742.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source743 : OrdinarySource := .rule 24 0 (.revcond ⟨#[8388608,4194304,2097152,2097151], #[16777215], 1, 0, #[[0,1,2,3]], []⟩ d7159 d5265 d7156 d7160)
theorem checked743 : source743.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source744 : OrdinarySource := .rule 25 0 (.revcond ⟨#[8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[8392704,4198400,2101248,1052672,528384,266240,135168,69632,36864,20480,12288,2049,1025,513,257,129,65,33,17,9,5,3], 16777217, 0, #[[0,11],[1,11],[2,11],[3,11],[4,11],[5,11],[6,11],[7,11],[8,11],[9,11],[10,11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22]], []⟩ d7161 d7170 d7171 d7167)
theorem checked744 : source744.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
