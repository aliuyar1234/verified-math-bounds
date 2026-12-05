import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source675 : OrdinarySource := .rule 19 0 (.cond ⟨#[262145,196609,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[458752], 1, 262145, #[[0,1]], [0]⟩ d6629 d6636)
theorem checked675 : source675.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source676 : OrdinarySource := .rule 16 0 (.cond ⟨#[33024,16640,8448,4352,2304,1280,768,129,65,33,17,9,5,3], #[33280,16896,8704,4608,2560,1536,129,65,33,17,9,5,3], 257, 0, #[[0,6],[1,6],[2,6],[3,6],[4,6],[5,6],[7],[8],[9],[10],[11],[12],[13]], []⟩ d428 d6643)
theorem checked676 : source676.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source677 : OrdinarySource := .rule 26 0 (.cond ⟨#[33554432,16777216,8388608,4194304,2097152,1048576,524288,262144,262143], #[67108863], 1, 0, #[[0,1,2,3,4,5,6,7,8]], []⟩ d6658 d5280)
theorem checked677 : source677.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source678 : OrdinarySource := .rule 26 0 (.cond ⟨#[33554432,16777216,8388608,4194304,4194303], #[67108863], 1, 0, #[[0,1,2,3,4]], []⟩ d6670 d5280)
theorem checked678 : source678.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source679 : OrdinarySource := .rule 26 0 (.cond ⟨#[33554432,16777216,8388608,8388607], #[67108863], 1, 0, #[[0,1,2,3]], []⟩ d6681 d5280)
theorem checked679 : source679.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
