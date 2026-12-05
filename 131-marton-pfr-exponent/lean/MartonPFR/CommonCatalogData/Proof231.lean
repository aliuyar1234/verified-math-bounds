import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1155 : OrdinarySource := .rule 8 0 (.revcond ⟨#[253,2], #[255], 1, 0, #[[0,1]], []⟩ d10099 d4929 d10095 d10183)
theorem checked1155 : source1155.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1156 : OrdinarySource := .rule 12 0 (.revcond ⟨#[3587,387,35,31], #[3968,35,31], 67, 387, #[[0,1],[2],[3]], [1]⟩ d10125 d10186 d10127 d10184)
theorem checked1156 : source1156.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1157 : OrdinarySource := .rule 16 0 (.revcond ⟨#[63488,1984,57,7], #[63488,1984,62], 193, 7, #[[0],[1],[2,3]], [3]⟩ d10197 d10206 d10194 d10203)
theorem checked1157 : source1157.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1158 : OrdinarySource := .rule 7 0 (.revcond ⟨#[66,34,18,10,6], #[68,36,20,12], 3, 66, #[[0,4],[1,4],[2,4],[3,4]], [0]⟩ d1803 d10208 d1802 d10207)
theorem checked1158 : source1158.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1159 : OrdinarySource := .rule 10 0 (.revcond ⟨#[8,4,2,1], #[10,6], 1011, 0, #[[0,2],[1,2]], []⟩ d10210 d9174 d10209 d9176)
theorem checked1159 : source1159.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
