import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source265 : OrdinarySource := .rule 20 699050 (.sub ⟨#[622593,360449,229377,8193,2048,512,129,65,33,17,9,5,3], #[589824,327680,196608,32769,10753,129,65,33,17,9,5,3], #[622593,360449,229377,10753,129,65,33,17,9,5,3], #[589824,327680,196608,32769,8193,2048,512,129,65,33,17,9,5,3], #[[0],[1],[2],[3,4,5],[6],[7],[8],[9],[10],[11],[12]], #[[0,3],[1,3],[2,3],[4],[5],[6],[7],[8],[9],[10],[11]], #[[],[0,1],[0,2],[0],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12]], #[[0],[0],[0],[0],[],[],[],[],[],[],[],[],[],[]]⟩ d3073 d3076 d3077 d3081)
theorem checked265 : source265.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source266 : OrdinarySource := .rule 8 170 (.sub ⟨#[165,64,21,15], #[224,16,10,5], #[229,21,15], #[160,64,16,10,5], #[[0,1],[2],[3]], #[[0,3],[1,3],[2,3]], #[[1],[1],[0,1,2],[0,1,3],[0,1]], #[[0],[],[0],[0],[0]]⟩ d3038 d3086 d3036 d3090)
theorem checked266 : source266.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source267 : OrdinarySource := .rule 19 174762 (.sub ⟨#[349508,16,1], #[349520,4,1], #[349524,1], #[349504,16,4,1], #[[0,1],[2]], #[[0,1],[2]], #[[1],[1],[0,1],[2]], #[[0],[],[0],[]]⟩ d3093 d3095 d3097 d3100)
theorem checked267 : source267.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source268 : OrdinarySource := .rule 4 10 (.cond ⟨#[10,5], #[10], 3, 0, #[[0]], []⟩ d3101 d3102)
theorem checked268 : source268.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source269 : OrdinarySource := .rule 4 10 (.cond ⟨#[10], #[], 2, 0, #[], []⟩ d3103 d831)
theorem checked269 : source269.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
