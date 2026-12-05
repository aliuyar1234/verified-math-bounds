import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source850 : OrdinarySource := .rule 7 0 (.revcond ⟨#[57,6], #[63], 65, 0, #[[0,1]], []⟩ d7955 d7956 d7952 d7958)
theorem checked850 : source850.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source851 : OrdinarySource := .rule 24 0 (.revcond ⟨#[71939,39171,22787,1280,768,231,20,12], #[81920,49152,1280,768,231,20,12], 16677123, 0, #[[0,2],[1,2],[3],[4],[5],[6],[7]], []⟩ d7965 d7966 d7962 d7973)
theorem checked851 : source851.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source852 : OrdinarySource := .rule 7 0 (.revcond ⟨#[79,19], #[19], 35, 0, #[[1]], []⟩ d7974 d7975 d7978 d7981)
theorem checked852 : source852.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source853 : OrdinarySource := .rule 24 0 (.revcond ⟨#[81920,49152,1280,768,231,20,12], #[81920,49152,1280,768,20,12], 16677123, 0, #[[0],[1],[2],[3],[5],[6]], []⟩ d7966 d7991 d7973 d7987)
theorem checked853 : source853.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source854 : OrdinarySource := .rule 7 0 (.revcond ⟨#[95], #[], 48, 0, #[], []⟩ d7992 d7993 d7996 d7997)
theorem checked854 : source854.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
