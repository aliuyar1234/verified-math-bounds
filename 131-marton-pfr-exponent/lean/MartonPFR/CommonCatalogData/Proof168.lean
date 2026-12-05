import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source840 : OrdinarySource := .rule 14 0 (.revcond ⟨#[14336,1792,64,56,7], #[14343,1799,71,63], 128, 7, #[[0,4],[1,4],[2,4],[3,4]], [4]⟩ d7877 d7878 d7876 d7880)
theorem checked840 : source840.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source841 : OrdinarySource := .rule 12 0 (.revcond ⟨#[1024,512,256,128,64,32,16,15], #[1039,527,271,143,79,47,31], 2048, 15, #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7]], [7]⟩ d7886 d7887 d7885 d7890)
theorem checked841 : source841.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source842 : OrdinarySource := .rule 7 0 (.revcond ⟨#[96,16,4,2,1], #[97,17,5,3], 8, 1, #[[0,4],[1,4],[2,4],[3,4]], [4]⟩ d7894 d7895 d7893 d7897)
theorem checked842 : source842.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source843 : OrdinarySource := .rule 12 0 (.revcond ⟨#[1039,527,271,143,79,47,31], #[1152,640,384,79,47,31], 2063, 0, #[[0,3],[1,3],[2,3],[4],[5],[6]], []⟩ d7887 d7906 d7890 d7903)
theorem checked843 : source843.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source844 : OrdinarySource := .rule 14 0 (.revcond ⟨#[14343,1799,71,63], #[16128,71,63], 135, 0, #[[0,1],[2],[3]], []⟩ d7878 d4861 d7880 d4858)
theorem checked844 : source844.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
