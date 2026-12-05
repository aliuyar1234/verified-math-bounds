import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source330 : OrdinarySource := .rule 15 10922 (.sub ⟨#[20480,1345,17,5], #[16,4,1], #[17,5], #[20480,1344,16,4,1], #[[2],[3]], #[[0,2],[1,2]], #[[0],[1,2],[],[2,3],[2]], #[[],[0],[0],[0],[0]]⟩ d3668 d3669 d3670 d3673)
theorem checked330 : source330.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source331 : OrdinarySource := .rule 11 682 (.revcond ⟨#[1025,257,65,33,17,9,5], #[1032,264,72,40,17,5], 3, 0, #[[0,5],[1,5],[2,5],[3,5],[4],[6]], []⟩ d3674 d3683 d3686 d3680)
theorem checked331 : source331.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source332 : OrdinarySource := .rule 11 682 (.revcond ⟨#[1026,130,66,34,18,10,5], #[130,66,34,18,10,5], 3, 0, #[[1],[2],[3],[4],[5],[6]], []⟩ d3115 d3116 d3691 d3695)
theorem checked332 : source332.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source333 : OrdinarySource := .rule 11 682 (.revcond ⟨#[1026,514,258,130,66,34,18,10,6], #[1056,544,288,160,96,18,10,6], 3, 0, #[[0,5],[1,5],[2,5],[3,5],[4,5],[6],[7],[8]], []⟩ d3440 d3704 d3443 d3701)
theorem checked333 : source333.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source334 : OrdinarySource := .rule 16 43690 (.revcond ⟨#[10753,129,65,33,17,9,5,3], #[129,65,33,17,9,5,3], 32769, 0, #[[1],[2],[3],[4],[5],[6],[7]], []⟩ d3117 d3118 d3707 d3710)
theorem checked334 : source334.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
