import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source340 : OrdinarySource := .rule 17 43690 (.revcond ⟨#[16405,4117,1365], #[4117,1365], 65557, 0, #[[1],[2]], []⟩ d3752 d3753 d3756 d3759)
theorem checked340 : source340.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source341 : OrdinarySource := .rule 12 2730 (.revcond ⟨#[168], #[], 2218, 0, #[], []⟩ d3763 d3764 d3760 d3766)
theorem checked341 : source341.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source342 : OrdinarySource := .rule 13 2730 (.revcond ⟨#[20], #[], 5461, 0, #[], []⟩ d3773 d3774 d3770 d3776)
theorem checked342 : source342.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source343 : OrdinarySource := .rule 15 10922 (.revcond ⟨#[2050,1026,514,258,130,66,34,18,10,6], #[2050,1026,514,258,130,66,34,10], 28675, 2050, #[[0],[1],[2],[3],[4],[5],[6],[8]], [0]⟩ d3201 d3206 d3778 d3203)
theorem checked343 : source343.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source344 : OrdinarySource := .rule 12 2730 (.revcond ⟨#[2050,1026,514,258,130,66,34,18,10,6], #[130,66,34,18,10,6], 3, 130, #[[4],[5],[6],[7],[8],[9]], [4]⟩ d3207 d3784 d3786 d3781)
theorem checked344 : source344.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
