import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source365 : OrdinarySource := .rule 65 12297829382473034410 (.cond ⟨#[24499583433184378880,95702952370503680,375294242324480,4294967296,1426063445,5570645,21845], #[24499583433184378880,95702952370503680,375294242324480,1426063445,5570645,21845], 1460288880725, 4294967296, #[[0],[1],[2],[4],[5],[6]], [3]⟩ d3986 d3578)
theorem checked365 : source365.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source366 : OrdinarySource := .rule 18 174762 (.sub ⟨#[680], #[172544], #[], #[172200,680], #[], #[], #[[0],[0]], #[[0],[]]⟩ d3987 d3988 d2 d3989)
theorem checked366 : source366.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source367 : OrdinarySource := .rule 18 174762 (.sub ⟨#[341], #[87296], #[], #[87125,341], #[], #[], #[[0],[0]], #[[0],[]]⟩ d3990 d3991 d2 d3992)
theorem checked367 : source367.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source368 : OrdinarySource := .rule 10 682 (.sub ⟨#[129,65,33,17,9,5,3], #[513,65,33,17,9,5,3], #[65,33,17,9,5,3], #[513,129,65,33,17,9,5,3], #[[1],[2],[3],[4],[5],[6]], #[[1],[2],[3],[4],[5],[6]], #[[],[0],[1],[2],[3],[4],[5],[6]], #[[0],[],[],[],[],[],[],[]]⟩ d3993 d3994 d3995 d3996)
theorem checked368 : source368.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source369 : OrdinarySource := .rule 15 10922 (.sub ⟨#[16400,4112,80,48], #[16400,8208,4112,80], #[16400,4112,80], #[16400,8208,4112,80,48], #[[0],[1],[2]], #[[0],[2],[3]], #[[0],[],[1],[2],[3]], #[[],[1],[],[],[]]⟩ d3997 d3998 d3999 d4000)
theorem checked369 : source369.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
