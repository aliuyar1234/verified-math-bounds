import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1125 : OrdinarySource := .rule 22 0 (.revcond ⟨#[2047], #[], 4192767, 2047, #[], [0]⟩ d9948 d10006 d9951 d10008)
theorem checked1125 : source1125.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1126 : OrdinarySource := .rule 12 0 (.revcond ⟨#[2050,1026,514,258,130,66,34,18,10,6], #[2052,1028,516,260,132,68,36,20,12], 3, 2050, #[[0,9],[1,9],[2,9],[3,9],[4,9],[5,9],[6,9],[7,9],[8,9]], [0]⟩ d1264 d10014 d1267 d10011)
theorem checked1126 : source1126.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1127 : OrdinarySource := .rule 12 0 (.revcond ⟨#[2050,1026,514,258,130,66,34,18,10,6], #[2080,1056,544,288,160,96,18,10,6], 3, 2050, #[[0,6],[1,6],[2,6],[3,6],[4,6],[5,6],[7],[8],[9]], [0]⟩ d1264 d10021 d1267 d10018)
theorem checked1127 : source1127.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1128 : OrdinarySource := .rule 5 0 (.revcond ⟨#[22,14], #[14], 7, 0, #[[1]], []⟩ d5954 d10022 d5953 d10024)
theorem checked1128 : source1128.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1129 : OrdinarySource := .rule 10 0 (.revcond ⟨#[305,241,9,5,3], #[305,9,5,3], 561, 0, #[[0],[2],[3],[4]], []⟩ d6973 d10025 d6976 d10028)
theorem checked1129 : source1129.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
