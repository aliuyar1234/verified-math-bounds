import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source695 : OrdinarySource := .rule 10 0 (.revcond ⟨#[768,192,16,12,3], #[771,195,19,15], 32, 3, #[[0,4],[1,4],[2,4],[3,4]], [4]⟩ d6800 d6801 d6799 d6804)
theorem checked695 : source695.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source696 : OrdinarySource := .rule 16 0 (.revcond ⟨#[8215,4119,2071,1047,144,80,48], #[9216,5120,3072,144,80,48], 49928, 1047, #[[0,3],[1,3],[2,3],[4],[5],[6]], [3]⟩ d6811 d6812 d6808 d6816)
theorem checked696 : source696.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source697 : OrdinarySource := .rule 10 0 (.revcond ⟨#[256,128,64,32,16,15], #[271,143,79,47,31], 512, 15, #[[0,5],[1,5],[2,5],[3,5],[4,5]], [5]⟩ d6825 d6826 d6822 d6829)
theorem checked697 : source697.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source698 : OrdinarySource := .rule 10 0 (.revcond ⟨#[256,192,57,5,3], #[313,249,5,3], 512, 57, #[[0,2],[1,2],[3],[4]], [2]⟩ d6835 d6836 d6834 d6839)
theorem checked698 : source698.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source699 : OrdinarySource := .rule 4 0 (.revcond ⟨#[4,2,1], #[5,3], 8, 1, #[[0,2],[1,2]], [2]⟩ d6841 d1962 d6840 d1961)
theorem checked699 : source699.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
