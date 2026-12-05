import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source835 : OrdinarySource := .rule 7 0 (.cond ⟨#[121,7], #[7], 1, 7, #[[1]], [1]⟩ d7750 d7849)
theorem checked835 : source835.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source836 : OrdinarySource := .rule 28 0 (.cond ⟨#[268435449,4,2], #[268435455], 1, 0, #[[0,1,2]], []⟩ d7624 d5270)
theorem checked836 : source836.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source837 : OrdinarySource := .rule 6 0 (.cond ⟨#[32,16,15], #[47,31], 1, 0, #[[0,2],[1,2]], []⟩ d7858 d5275)
theorem checked837 : source837.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source838 : OrdinarySource := .rule 6 0 (.cond ⟨#[32,16,8,7], #[39,23,15], 4, 0, #[[0,3],[1,3],[2,3]], []⟩ d7865 d7866)
theorem checked838 : source838.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source839 : OrdinarySource := .rule 24 0 (.cond ⟨#[8388609,4194305,1572864,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 524289, 0, #[[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20]], []⟩ d7867 d7868)
theorem checked839 : source839.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
