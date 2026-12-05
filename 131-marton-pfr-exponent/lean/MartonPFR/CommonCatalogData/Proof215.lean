import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1075 : OrdinarySource := .rule 11 0 (.revcond ⟨#[1024,512,384,127], #[1408,896,127], 63, 384, #[[0,2],[1,2],[3]], [2]⟩ d9689 d4846 d9686 d9302)
theorem checked1075 : source1075.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1076 : OrdinarySource := .rule 10 0 (.revcond ⟨#[263,199,63], #[312,248], 519, 63, #[[0,2],[1,2]], [2]⟩ d6927 d6977 d6930 d6980)
theorem checked1076 : source1076.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1077 : OrdinarySource := .rule 7 0 (.revcond ⟨#[79,19], #[79], 35, 0, #[[0]], []⟩ d7974 d9690 d7978 d9693)
theorem checked1077 : source1077.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1078 : OrdinarySource := .rule 21 0 (.revcond ⟨#[2097149,2], #[2097151], 1, 0, #[[0,1]], []⟩ d9701 d5267 d9697 d9702)
theorem checked1078 : source1078.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1079 : OrdinarySource := .rule 10 0 (.revcond ⟨#[514,258,130,66,34,18,10,6], #[520,264,136,72,40,24,6], 3, 130, #[[0,6],[1,6],[2,6],[3,6],[4,6],[5,6],[7]], [2]⟩ d1788 d9711 d1787 d9708)
theorem checked1079 : source1079.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
