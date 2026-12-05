import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1120 : OrdinarySource := .rule 11 0 (.revcond ⟨#[1025,513,257,129,33,17,9,5,3], #[1025,513,257,129,17,9,5,3], 65, 0, #[[0],[1],[2],[3],[5],[6],[7],[8]], []⟩ d9968 d9969 d9971 d9974)
theorem checked1120 : source1120.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1121 : OrdinarySource := .rule 11 0 (.revcond ⟨#[1026,258,130,66,10,6,1], #[11,7], 19, 0, #[[4,6],[5,6]], []⟩ d9982 d9983 d9979 d9986)
theorem checked1121 : source1121.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1122 : OrdinarySource := .rule 13 0 (.revcond ⟨#[127], #[], 8065, 0, #[], []⟩ d9987 d9988 d9991 d9993)
theorem checked1122 : source1122.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1123 : OrdinarySource := .rule 9 0 (.revcond ⟨#[130,98,26,4,1], #[131,99,31], 259, 0, #[[0,4],[1,4],[2,3,4]], []⟩ d10001 d848 d9998 d851)
theorem checked1123 : source1123.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1124 : OrdinarySource := .rule 9 0 (.revcond ⟨#[131,99,31], #[99], 259, 0, #[[1]], []⟩ d848 d10002 d851 d10005)
theorem checked1124 : source1124.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
