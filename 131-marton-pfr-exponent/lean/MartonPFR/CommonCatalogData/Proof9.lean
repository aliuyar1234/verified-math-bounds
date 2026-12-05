import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source45 : OrdinarySource := .rule 12 0 (.cond ⟨#[3072,768,128,64,32,16,8,4,2,1], #[3072,1023], 1535, 0, #[[0],[1,2,3,4,5,6,7,8,9]], []⟩ d408 d371)
theorem checked45 : source45.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source46 : OrdinarySource := .rule 5 0 (.cond ⟨#[31], #[], 1, 0, #[], []⟩ d409 d56)
theorem checked46 : source46.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source47 : OrdinarySource := .rule 16 0 (.cond ⟨#[32769,16385,8193,4097,2049,1025,513,258,130,66,34,18,10,6], #[33027,16643,8451,4355,2307,1283,771,130,66,34,18,10,6], 33024, 0, #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7],[8],[9],[10],[11],[12],[13]], []⟩ d417 d425)
theorem checked47 : source47.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source48 : OrdinarySource := .rule 16 0 (.cond ⟨#[32769,16385,8193,4097,2049,1025,513,384,65,33,17,9,5,3], #[32769,16385,8193,4097,2049,1025,513,65,33,17,9,5,3], 129, 0, #[[0],[1],[2],[3],[4],[5],[6],[8],[9],[10],[11],[12],[13]], []⟩ d426 d427)
theorem checked48 : source48.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source49 : OrdinarySource := .rule 16 0 (.cond ⟨#[33024,16640,8448,4352,2304,1280,768,129,65,33,17,9,5,3], #[33024,16640,8448,4352,2304,1280,768,144,80,48,9,5,3], 257, 0, #[[0],[1],[2],[3],[4],[5],[6],[7,10],[8,10],[9,10],[11],[12],[13]], []⟩ d428 d439)
theorem checked49 : source49.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
