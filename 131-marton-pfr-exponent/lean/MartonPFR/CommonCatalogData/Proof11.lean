import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source55 : OrdinarySource := .rule 10 0 (.cond ⟨#[516,260,132,68,36,20,12,3], #[516,260,132,68,36,20,12], 5, 0, #[[0],[1],[2],[3],[4],[5],[6]], []⟩ d475 d476)
theorem checked55 : source55.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source56 : OrdinarySource := .rule 20 0 (.cond ⟨#[524289,262145,131073,65537,32769,16385,8193,4097,2304,1280,768,129,65,33,17,9,5,3], #[524289,262145,131073,65537,32769,16385,8193,4097,2560,1536,129,65,33,17,9,5,3], 257, 0, #[[0],[1],[2],[3],[4],[5],[6],[7],[8,10],[9,10],[11],[12],[13],[14],[15],[16],[17]], []⟩ d477 d486)
theorem checked56 : source56.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source57 : OrdinarySource := .rule 6 0 (.cond ⟨#[56,5,3], #[5,3], 9, 0, #[[1],[2]], []⟩ d487 d488)
theorem checked57 : source57.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source58 : OrdinarySource := .rule 6 0 (.cond ⟨#[60,3], #[3], 5, 0, #[[1]], []⟩ d489 d490)
theorem checked58 : source58.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source59 : OrdinarySource := .rule 16 0 (.cond ⟨#[61440,4095], #[65535], 1023, 61440, #[[0,1]], [0]⟩ d501 d507)
theorem checked59 : source59.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
