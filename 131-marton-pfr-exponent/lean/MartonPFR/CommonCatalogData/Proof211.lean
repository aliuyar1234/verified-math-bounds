import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1055 : OrdinarySource := .rule 13 0 (.revcond ⟨#[4192,2144,1632,352,224,22,14], #[5632,3584,352,224,22,14], 97, 0, #[[0,2],[1,2],[3],[4],[5],[6]], []⟩ d9533 d9544 d9532 d9541)
theorem checked1055 : source1055.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1056 : OrdinarySource := .rule 7 0 (.cond ⟨#[124,3], #[3], 5, 0, #[[1]], []⟩ d9545 d8102)
theorem checked1056 : source1056.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1057 : OrdinarySource := .rule 8 0 (.cond ⟨#[163,14], #[173], 1, 0, #[[0,1]], []⟩ d9546 d9547)
theorem checked1057 : source1057.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1058 : OrdinarySource := .rule 5 0 (.cond ⟨#[25,6], #[31], 1, 0, #[[0,1]], []⟩ d9552 d409)
theorem checked1058 : source1058.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1059 : OrdinarySource := .rule 24 0 (.cond ⟨#[8388624,4194320,2097168,1048592,524304,262160,131088,65552,32784,16400,8208,4112,2064,1040,528,272,144,80,48,9,5,3], #[8388736,4194432,2097280,1048704,524416,262272,131200,65664,32896,16512,8320,4224,2176,1152,640,384,80,48,9,5,3], 17, 8388624, #[[0,16],[1,16],[2,16],[3,16],[4,16],[5,16],[6,16],[7,16],[8,16],[9,16],[10,16],[11,16],[12,16],[13,16],[14,16],[15,16],[17],[18],[19],[20],[21]], [0]⟩ d9080 d9563)
theorem checked1059 : source1059.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
