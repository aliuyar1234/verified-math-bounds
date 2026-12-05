import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source930 : OrdinarySource := .rule 12 0 (.revcond ⟨#[130,66,34,18,10,6], #[160,96,18,10,6], 3843, 130, #[[0,2],[1,2],[3],[4],[5]], [0]⟩ d8621 d8629 d8632 d8626)
theorem checked930 : source930.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source931 : OrdinarySource := .rule 24 0 (.revcond ⟨#[16777209,4,2], #[16777215], 1, 0, #[[0,1,2]], []⟩ d8642 d5265 d8638 d7160)
theorem checked931 : source931.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source932 : OrdinarySource := .rule 22 0 (.revcond ⟨#[3145728,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[3145728,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 1048577, 0, #[[0],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19]], []⟩ d8643 d8644 d8647 d8651)
theorem checked932 : source932.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source933 : OrdinarySource := .rule 32 0 (.revcond ⟨#[4294967293], #[], 3, 0, #[], []⟩ d8617 d8652 d8620 d8653)
theorem checked933 : source933.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source934 : OrdinarySource := .rule 11 0 (.revcond ⟨#[8,4,2,1], #[], 2047, 0, #[], []⟩ d8660 d6770 d8657 d6771)
theorem checked934 : source934.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
