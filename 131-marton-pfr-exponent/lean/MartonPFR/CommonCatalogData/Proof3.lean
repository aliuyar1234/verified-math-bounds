import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source15 : OrdinarySource := .rule 11 0 (.cond ⟨#[1030,518,262,198,38,22,14], #[1030,518,262,198,38,22], 7, 1030, #[[0],[1],[2],[3],[4],[5]], [0]⟩ d119 d125)
theorem checked15 : source15.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source16 : OrdinarySource := .rule 14 0 (.cond ⟨#[12288,4095], #[16383], 1023, 12288, #[[0,1]], [0]⟩ d136 d143)
theorem checked16 : source16.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source17 : OrdinarySource := .rule 14 0 (.cond ⟨#[12288,4095], #[12288], 6143, 4095, #[[0]], [1]⟩ d144 d145)
theorem checked17 : source17.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source18 : OrdinarySource := .rule 18 0 (.cond ⟨#[131073,65537,32769,16385,8193,4097,2049,1536,257,129,65,33,17,9,5,3], #[131074,65538,32770,16386,8194,4098,2050,258,130,66,34,18,10,6], 513, 1539, #[[0,15],[1,15],[2,15],[3,15],[4,15],[5,15],[6,15],[8,15],[9,15],[10,15],[11,15],[12,15],[13,15],[14,15]], [7, 15]⟩ d146 d147)
theorem checked18 : source18.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source19 : OrdinarySource := .rule 8 0 (.cond ⟨#[132,68,36,20,12,3], #[132,68,36,20,12], 5, 0, #[[0],[1],[2],[3],[4]], []⟩ d148 d149)
theorem checked19 : source19.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
