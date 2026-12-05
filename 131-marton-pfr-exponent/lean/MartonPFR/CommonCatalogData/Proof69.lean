import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source345 : OrdinarySource := .rule 12 2730 (.revcond ⟨#[2050,1026,514,258,130,66,34,18,10,6], #[272], 3, 258, #[[3,7]], [3]⟩ d3207 d3792 d3786 d3789)
theorem checked345 : source345.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source346 : OrdinarySource := .rule 17 43690 (.revcond ⟨#[20501,1365], #[1365], 65557, 0, #[[1]], []⟩ d3793 d3794 d3797 d3800)
theorem checked346 : source346.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source347 : OrdinarySource := .rule 15 10922 (.revcond ⟨#[21760,80,4,1], #[21760,85], 277, 0, #[[0],[1,2,3]], []⟩ d3809 d3810 d3806 d3812)
theorem checked347 : source347.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source348 : OrdinarySource := .rule 5 10 (.revcond ⟨#[23,8], #[31], 2, 0, #[[0,1]], []⟩ d3816 d3272 d3815 d3820)
theorem checked348 : source348.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source349 : OrdinarySource := .rule 8 170 (.revcond ⟨#[244,8], #[252], 12, 0, #[[0,1]], []⟩ d3828 d3829 d3824 d3833)
theorem checked349 : source349.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
