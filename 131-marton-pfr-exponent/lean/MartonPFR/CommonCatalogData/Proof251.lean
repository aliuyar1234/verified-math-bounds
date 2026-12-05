import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1255 : OrdinarySource := .rule 19 0 (.cond ⟨#[393216,131071], #[524287], 65535, 393216, #[[0,1]], [0]⟩ d10886 d10892)
theorem checked1255 : source1255.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1256 : OrdinarySource := .rule 33 0 (.add (.cond ⟨#[8053129231,503382031,31522831,2031631,61455,3855,255], #[], 65536, 0, #[], []⟩ d10909 d1041) (.revcond ⟨#[], #[], 65536, 0, #[], []⟩ d1041 d1041 d1040 d1040))
theorem checked1256 : source1256.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1257 : OrdinarySource := .rule 33 0 (.revcond ⟨#[8053129231,503382031,31522831,2031631,61455,3855,255], #[8055029760,505282560,33423360,61455,3855,255], 1966095, 0, #[[0,3],[1,3],[2,3],[4],[5],[6]], []⟩ d10912 d5566 d10910 d5565)
theorem checked1257 : source1257.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1258 : OrdinarySource := .rule 12 0 (.sub ⟨#[1027,515,387,35,19,11,7], #[2051,515,387,35,19,11,7], #[515,387,35,19,11,7], #[2051,1027,515,387,35,19,11,7], #[[1],[2],[3],[4],[5],[6]], #[[1],[2],[3],[4],[5],[6]], #[[],[0],[1],[2],[3],[4],[5],[6]], #[[0],[],[],[],[],[],[],[]]⟩ d10913 d10914 d10915 d1023)
theorem checked1258 : source1258.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1259 : OrdinarySource := .rule 20 0 (.cond ⟨#[1048569,4,2], #[1048575], 1, 0, #[[0,1,2]], []⟩ d10923 d5259)
theorem checked1259 : source1259.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
