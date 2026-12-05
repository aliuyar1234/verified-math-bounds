import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source335 : OrdinarySource := .rule 21 699050 (.revcond ⟨#[1130496,344064,5461], #[1310720,5461], 83285, 344064, #[[0,1],[2]], [1]⟩ d3604 d3711 d3608 d3715)
theorem checked335 : source335.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source336 : OrdinarySource := .rule 4 10 (.revcond ⟨#[12,3], #[15], 10, 3, #[[0,1]], [1]⟩ d3126 d3134 d3123 d3131)
theorem checked336 : source336.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source337 : OrdinarySource := .rule 11 682 (.revcond ⟨#[1345,20], #[1365], 1, 1345, #[[0,1]], [0]⟩ d3726 d3733 d3722 d3730)
theorem checked337 : source337.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source338 : OrdinarySource := .rule 11 682 (.revcond ⟨#[1360,4,1], #[1360,5], 17, 0, #[[0],[1,2]], []⟩ d3741 d3742 d3738 d3745)
theorem checked338 : source338.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source339 : OrdinarySource := .rule 15 10922 (.revcond ⟨#[16386,4098,1026,258,130,66,34,18,10,6], #[], 3, 1026, #[], [2]⟩ d3170 d3746 d3749 d3751)
theorem checked339 : source339.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
