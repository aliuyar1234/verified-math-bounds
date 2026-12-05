import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source325 : OrdinarySource := .rule 63 3074457345618258602 (.revcond ⟨#[6148914689804861440,1431633920,21845], #[6148914689804861440,1431655765], 93823560581120, 21845, #[[0],[1,2]], [2]⟩ d3621 d3622 d3618 d3626)
theorem checked325 : source325.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source326 : OrdinarySource := .rule 27 44739242 (.revcond ⟨#[89456640,21504,336,5], #[89456640,21509,341], 1376256, 5, #[[0],[1,3],[2,3]], [3]⟩ d3641 d3642 d3638 d3646)
theorem checked326 : source326.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source327 : OrdinarySource := .rule 47 46912496118442 (.revcond ⟨#[93824986644480,5591040,1365], #[93824986644480,5592405], 22900899840, 1365, #[[0],[1,2]], [2]⟩ d3659 d3660 d3656 d3664)
theorem checked327 : source327.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source328 : OrdinarySource := .rule 13 2730 (.add (.cond ⟨#[5461], #[], 1, 0, #[], []⟩ d3665 d56) (.revcond ⟨#[], #[], 1, 0, #[], []⟩ d56 d56 d600 d600))
theorem checked328 : source328.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source329 : OrdinarySource := .rule 3 2 (.add (.cond ⟨#[6], #[], 2, 0, #[], []⟩ d3666 d831) (.revcond ⟨#[], #[], 2, 0, #[], []⟩ d831 d831 d830 d830))
theorem checked329 : source329.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
