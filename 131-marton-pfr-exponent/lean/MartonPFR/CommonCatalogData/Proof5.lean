import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source25 : OrdinarySource := .rule 11 0 (.cond ⟨#[1538,259,130,66,34,18,10,6], #[259,130,66,34,18,10,6], 3, 0, #[[1],[2],[3],[4],[5],[6],[7]], []⟩ d256 d257)
theorem checked25 : source25.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source26 : OrdinarySource := .rule 21 0 (.cond ⟨#[1572864,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[1835009,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 524289, 0, #[[0,1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18]], []⟩ d258 d259)
theorem checked26 : source26.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source27 : OrdinarySource := .rule 8 0 (.cond ⟨#[192,57,5,3], #[192,5,3], 89, 57, #[[0],[2],[3]], [1]⟩ d260 d269)
theorem checked27 : source27.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source28 : OrdinarySource := .rule 8 0 (.cond ⟨#[192,63], #[192], 95, 63, #[[0]], [1]⟩ d270 d268)
theorem checked28 : source28.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source29 : OrdinarySource := .rule 15 0 (.cond ⟨#[19456,11264,7168,1023], #[20479,12287,8191], 511, 7168, #[[0,3],[1,3],[2,3]], [2]⟩ d281 d288)
theorem checked29 : source29.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
