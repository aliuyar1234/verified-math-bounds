import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source300 : OrdinarySource := .rule 7 42 (.cond ⟨#[68,20,3], #[68,20], 6, 0, #[[0],[1]], []⟩ d3362 d3363)
theorem checked300 : source300.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source301 : OrdinarySource := .rule 24 11184810 (.cond ⟨#[8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[8454144,4259840,2162688,1114112,589824,327680,196608,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 1, 1048577, #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22]], [3]⟩ d3364 d3375)
theorem checked301 : source301.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source302 : OrdinarySource := .rule 24 11184810 (.cond ⟨#[8389120,4194816,2097664,1049088,524800,262656,131584,66048,33280,16385,8704,4097,2560,1025,257,129,65,33,17,9,5,3], #[8389120,4194816,2097664,1049088,524800,262656,131584,66048,33280,16386,8704,4098,2560,1026,258,130,66,34,18,10,6], 513, 0, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9,21],[10],[11,21],[12],[13,21],[14,21],[15,21],[16,21],[17,21],[18,21],[19,21],[20,21]], []⟩ d3376 d3385)
theorem checked302 : source302.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source303 : OrdinarySource := .rule 24 11184810 (.cond ⟨#[8392704,4198400,2101248,1052672,528384,266240,135168,69632,36864,20480,12288,2049,1025,513,257,129,65,33,17,9,5,3], #[8392704,4198400,2101248,1052672,528384,266240,135168,69632,36864,20480,12288,2304,1280,768], 4097, 8392961, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11,14],[12,14],[13,14]], [0, 14]⟩ d3386 d3394)
theorem checked303 : source303.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source304 : OrdinarySource := .rule 17 43690 (.cond ⟨#[87125,341], #[341], 87040, 87125, #[[1]], [0]⟩ d3403 d3404)
theorem checked304 : source304.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
