import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1270 : OrdinarySource := .rule 10 0 (.revcond ⟨#[260,129,65,36,20,9,3], #[260,130,66,36,20,10], 768, 3, #[[0],[1,6],[2,6],[3],[4],[5,6]], [6]⟩ d10986 d10993 d10983 d10990)
theorem checked1270 : source1270.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1271 : OrdinarySource := .rule 6 0 (.revcond ⟨#[32,16,10,4], #[46,30], 3, 0, #[[0,2,3],[1,2,3]], []⟩ d11002 d5423 d10999 d5426)
theorem checked1271 : source1271.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1272 : OrdinarySource := .rule 6 0 (.revcond ⟨#[46,30], #[46], 3, 46, #[[0]], [0]⟩ d5423 d11007 d5426 d11004)
theorem checked1272 : source1272.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1273 : OrdinarySource := .rule 18 0 (.sub ⟨#[145635,80099,47331,30947,1028,516,260,20,12], #[131072,65536,32768,16384,14823,1280,768,20,12], #[145895,80359,47591,31207,1280,768,20,12], #[131072,65536,32768,16384,14563,1028,516,260,20,12], #[[0,6],[1,6],[2,6],[3,6],[4,6],[5,6],[7],[8]], #[[0,4],[1,4],[2,4],[3,4],[5],[6],[7],[8]], #[[],[0,1],[0,2],[0,3],[0],[4],[5],[6],[7],[8]], #[[0],[0],[0],[0],[0],[],[],[],[],[]]⟩ d11009 d11012 d11013 d11015)
theorem checked1273 : source1273.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1274 : OrdinarySource := .rule 18 0 (.cond ⟨#[147456,81920,49152,1028,516,260,20,12], #[147456,81920,49152,1280,768,20,12], 31207, 0, #[[0],[1],[2],[3,5],[4,5],[6],[7]], []⟩ d11020 d11021)
theorem checked1274 : source1274.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
