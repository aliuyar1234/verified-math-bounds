import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source990 : OrdinarySource := .rule 10 0 (.revcond ⟨#[49,9,5,3], #[9,5,3], 961, 49, #[[1],[2],[3]], [0]⟩ d9000 d9051 d9003 d9049)
theorem checked990 : source990.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source991 : OrdinarySource := .rule 10 0 (.revcond ⟨#[771,195,19,15], #[960,19,15], 35, 0, #[[0,1],[2],[3]], []⟩ d6801 d9059 d6804 d9056)
theorem checked991 : source991.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source992 : OrdinarySource := .rule 21 0 (.sub ⟨#[2097148,3], #[2097139,12], #[2097151], #[2097136,12,3], #[[0,1]], #[[0,1]], #[[1],[0,1],[1]], #[[0],[0],[]]⟩ d9062 d9065 d8076 d9068)
theorem checked992 : source992.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source993 : OrdinarySource := .rule 8 0 (.cyclic d9071 d9074 d9077 d9079 d6570 #[[1],[0,1]] #[[0,1],[0]])
theorem checked993 : source993.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source994 : OrdinarySource := .rule 24 0 (.cond ⟨#[8388624,4194320,2097168,1048592,524304,262160,131088,65552,32784,16400,8208,4112,2064,1040,528,272,144,80,48,9,5,3], #[8388640,4194336,2097184,1048608,524320,262176,131104,65568,32800,16416,8224,4128,2080,1056,544,288,160,96,9,5,3], 17, 8388624, #[[0,18],[1,18],[2,18],[3,18],[4,18],[5,18],[6,18],[7,18],[8,18],[9,18],[10,18],[11,18],[12,18],[13,18],[14,18],[15,18],[16,18],[17,18],[19],[20],[21]], [0]⟩ d9080 d9088)
theorem checked994 : source994.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
