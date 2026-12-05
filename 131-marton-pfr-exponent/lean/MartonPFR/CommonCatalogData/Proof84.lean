import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source420 : OrdinarySource := .rule 8 0 (.bridge ⟨#[128,64,32,16,8,4,2], #[130,66,34,18,10,6], #[], 3, 1, #[[0,6],[1,6],[2,6],[3,6],[4,6],[5,6]], #[], [6]⟩ d1189 d56 d1188 d4628)
theorem checked420 : source420.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source421 : OrdinarySource := .rule 4 0 (.bridge ⟨#[15], #[15], #[], 1, 1, #[[0]], #[], []⟩ d1630 d56 d1629 d1629)
theorem checked421 : source421.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source422 : OrdinarySource := .rule 25 0 (.bridge ⟨#[16777216,8388608,4194304,2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2], #[16777218,8388610,4194306,2097154,1048578,524290,262146,131074,65538,32770,16386,8194,4098,2050,1026,514,258,130,66,34,18,10,6], #[], 3, 1, #[[0,23],[1,23],[2,23],[3,23],[4,23],[5,23],[6,23],[7,23],[8,23],[9,23],[10,23],[11,23],[12,23],[13,23],[14,23],[15,23],[16,23],[17,23],[18,23],[19,23],[20,23],[21,23],[22,23]], #[], [23]⟩ d659 d56 d662 d657)
theorem checked422 : source422.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source423 : OrdinarySource := .rule 19 0 (.bridge ⟨#[262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2], #[262146,131074,65538,32770,16386,8194,4098,2050,1026,514,258,130,66,34,18,10,6], #[], 3, 1, #[[0,17],[1,17],[2,17],[3,17],[4,17],[5,17],[6,17],[7,17],[8,17],[9,17],[10,17],[11,17],[12,17],[13,17],[14,17],[15,17],[16,17]], #[], [17]⟩ d4629 d56 d4630 d2402)
theorem checked423 : source423.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source424 : OrdinarySource := .rule 5 0 (.bridge ⟨#[31], #[31], #[], 1, 1, #[[0]], #[], []⟩ d409 d56 d4633 d4633)
theorem checked424 : source424.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
