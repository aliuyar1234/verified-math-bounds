import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1345 : OrdinarySource := .rule 20 0 (.revcond ⟨#[255], #[], 1048335, 0, #[], []⟩ d11583 d10731 d11586 d10734)
theorem checked1345 : source1345.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1346 : OrdinarySource := .rule 7 0 (.revcond ⟨#[70,38,22,14], #[110,24], 7, 14, #[[0,1,3],[2,3]], [3]⟩ d7107 d11588 d7110 d11591)
theorem checked1346 : source1346.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1347 : OrdinarySource := .rule 13 0 (.revcond ⟨#[7680,480,16,8,4,2], #[7710,510], 31, 0, #[[0,2,3,4,5],[1,2,3,4,5]], []⟩ d11599 d11600 d11598 d11602)
theorem checked1347 : source1347.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1348 : OrdinarySource := .rule 13 0 (.revcond ⟨#[7710,510], #[8160], 31, 7710, #[[0,1]], [0]⟩ d11600 d11606 d11602 d11604)
theorem checked1348 : source1348.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1349 : OrdinarySource := .rule 22 0 (.revcond ⟨#[1835009,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 2097153, 0, #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17]], []⟩ d10376 d11607 d10414 d11609)
theorem checked1349 : source1349.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
