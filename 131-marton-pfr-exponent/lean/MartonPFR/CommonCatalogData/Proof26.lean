import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source130 : OrdinarySource := .rule 12 0 (.revcond ⟨#[3072,1023], #[4095], 1535, 0, #[[0,1]], []⟩ d371 d1297 d1299 d1303)
theorem checked130 : source130.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source131 : OrdinarySource := .rule 16 0 (.revcond ⟨#[32768,16384,8192,4096,2048,1024,512,259,130,66,34,18,10,6], #[33027,16643,8451,4355,2307,1283,771,130,66,34,18,10,6], 256, 32768, #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7],[8],[9],[10],[11],[12],[13]], [0]⟩ d1315 d425 d1312 d422)
theorem checked131 : source131.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source132 : OrdinarySource := .rule 6 0 (.revcond ⟨#[51,8,4], #[55,12], 49, 0, #[[0,2],[1,2]], []⟩ d1325 d1332 d1321 d1329)
theorem checked132 : source132.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source133 : OrdinarySource := .rule 16 0 (.revcond ⟨#[61440,4095], #[65535], 1023, 61440, #[[0,1]], [0]⟩ d501 d507 d498 d504)
theorem checked133 : source133.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source134 : OrdinarySource := .rule 16 0 (.revcond ⟨#[65472,32,16,8,4,2,1], #[65535], 255, 0, #[[0,1,2,3,4,5,6]], []⟩ d1342 d55 d1339 d60)
theorem checked134 : source134.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
