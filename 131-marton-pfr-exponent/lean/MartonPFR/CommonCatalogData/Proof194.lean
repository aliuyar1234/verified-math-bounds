import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source970 : OrdinarySource := .rule 6 0 (.revcond ⟨#[25,5,3], #[28,3], 33, 25, #[[0,1],[2]], [0]⟩ d967 d8891 d970 d8888)
theorem checked970 : source970.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source971 : OrdinarySource := .rule 10 0 (.revcond ⟨#[516,260,132,68,36,20,12], #[576,320,192,36,20,12], 3, 516, #[[0,3],[1,3],[2,3],[4],[5],[6]], [0]⟩ d8896 d8902 d8893 d8899)
theorem checked971 : source971.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source972 : OrdinarySource := .rule 23 0 (.revcond ⟨#[6291456,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[6291456,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 2097153, 0, #[[0],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20]], []⟩ d8903 d8904 d8906 d8908)
theorem checked972 : source972.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source973 : OrdinarySource := .rule 28 0 (.cond ⟨#[134217728,67108864,33554432,16777216,16777215], #[268435455], 1, 0, #[[0,1,2,3,4]], []⟩ d8920 d5270)
theorem checked973 : source973.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source974 : OrdinarySource := .rule 24 0 (.cond ⟨#[16777213,2], #[16777215], 1, 0, #[[0,1]], []⟩ d7614 d5265)
theorem checked974 : source974.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
