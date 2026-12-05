import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source965 : OrdinarySource := .rule 4 0 (.cond ⟨#[12,3], #[15], 2, 0, #[[0,1]], []⟩ d8857 d8858)
theorem checked965 : source965.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source966 : OrdinarySource := .rule 9 0 (.revcond ⟨#[508], #[], 3, 508, #[], [0]⟩ d8863 d6862 d8860 d6865)
theorem checked966 : source966.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source967 : OrdinarySource := .rule 16 0 (.revcond ⟨#[57792,4608,2560,1536,36,20,12], #[4608,2560,1536,36,20,12], 519, 57792, #[[1],[2],[3],[4],[5],[6]], [0]⟩ d8873 d5561 d8870 d8875)
theorem checked967 : source967.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source968 : OrdinarySource := .rule 12 0 (.revcond ⟨#[1025,769,129,65,33,17,9,5,3], #[1040,784,144,80,48], 2049, 17, #[[0,5],[1,5],[2,5],[3,5],[4,5]], [5]⟩ d6780 d8876 d6783 d8879)
theorem checked968 : source968.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source969 : OrdinarySource := .rule 9 0 (.revcond ⟨#[131,99,31], #[131,99], 259, 0, #[[0],[1]], []⟩ d848 d8880 d851 d8883)
theorem checked969 : source969.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
