import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source250 : OrdinarySource := .rule 24 0 (.cyclic d2937 d2941 d2942 d1411 d1406 #[[7],[0,1,7],[0,2,7],[3],[0,4,7],[0,5,7],[0,7],[6]] #[[0,6],[1,6],[2,6],[3],[4,6],[5,6],[7],[0]])
theorem checked250 : source250.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source251 : OrdinarySource := .rule 7 0 (.cyclic d2947 d2950 d2953 d2955 d2956 #[[3],[0,3],[1],[2]] #[[0,1],[2],[3],[0]])
theorem checked251 : source251.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source252 : OrdinarySource := .rule 10 0 (.cyclic d2961 d2965 d2966 d1438 d1434 #[[1],[0,1]] #[[0,1],[0]])
theorem checked252 : source252.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source253 : OrdinarySource := .rule 31 715827882 (.bridge ⟨#[1431655764], #[], #[], 1431655765, 1, #[], #[], [0]⟩ d2967 d56 d2969 d2972)
theorem checked253 : source253.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source254 : OrdinarySource := .rule 13 2730 (.bridge ⟨#[4098,2050,1026,514,258,130,66,34,18,10,6], #[], #[2050,1026,514,258,130,66,34,18,10,6], 4177, 3, #[], #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10]], [0, 6, 8]⟩ d2973 d2974 d2976 d2979)
theorem checked254 : source254.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
