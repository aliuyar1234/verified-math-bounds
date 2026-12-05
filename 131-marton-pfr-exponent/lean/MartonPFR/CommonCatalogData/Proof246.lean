import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1230 : OrdinarySource := .rule 8 0 (.cond ⟨#[129,65,33,17,9,5,3], #[197,33,20,12,3], 1, 0, #[[0,1,5],[2],[3,5],[4,5],[6]], []⟩ d10685 d10686)
theorem checked1230 : source1230.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1231 : OrdinarySource := .rule 21 0 (.cond ⟨#[1835009,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 262145, 0, #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17]], []⟩ d10687 d10688)
theorem checked1231 : source1231.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1232 : OrdinarySource := .rule 24 0 (.cond ⟨#[8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[8454144,4259840,2162688,1114112,589824,327680,196608], 1, 8388609, #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7]], [0]⟩ d530 d10692)
theorem checked1232 : source1232.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1233 : OrdinarySource := .rule 8 0 (.revcond ⟨#[196,32,20,12,2,1], #[197,33,20,12,3], 192, 1, #[[0,5],[1,5],[2],[3],[4,5]], [5]⟩ d10701 d10709 d10696 d10706)
theorem checked1233 : source1233.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1234 : OrdinarySource := .rule 9 0 (.revcond ⟨#[8,4,2,1], #[], 511, 0, #[], []⟩ d10712 d6862 d10710 d6865)
theorem checked1234 : source1234.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
