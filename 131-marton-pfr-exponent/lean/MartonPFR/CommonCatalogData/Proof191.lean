import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source955 : OrdinarySource := .rule 28 0 (.revcond ⟨#[200703,65535], #[65535], 268173312, 200703, #[[1]], [0]⟩ d8792 d8793 d8789 d8796)
theorem checked955 : source955.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source956 : OrdinarySource := .rule 7 0 (.add (.cond ⟨#[113,15], #[], 1, 0, #[], []⟩ d4246 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked956 : source956.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source957 : OrdinarySource := .rule 31 0 (.revcond ⟨#[1073741824,536870912,268435456,268435455], #[2147483647], 1, 0, #[[0,1,2,3]], []⟩ d8807 d5268 d8804 d5328)
theorem checked957 : source957.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source958 : OrdinarySource := .rule 16 0 (.revcond ⟨#[16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[24576,4097,2049,1025,513,257,129,65,33,17,9,5,3], 32769, 0, #[[0,1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13]], []⟩ d8808 d8816 d8817 d8813)
theorem checked958 : source958.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source959 : OrdinarySource := .rule 14 0 (.revcond ⟨#[4097,2049,1025,513,257,129,65,33,17,9,5,3], #[4100,2052,1028,516,260,132,68,36,20,12], 8193, 5, #[[0,10],[1,10],[2,10],[3,10],[4,10],[5,10],[6,10],[7,10],[8,10],[9,10]], [10]⟩ d8818 d8819 d8820 d8822)
theorem checked959 : source959.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
