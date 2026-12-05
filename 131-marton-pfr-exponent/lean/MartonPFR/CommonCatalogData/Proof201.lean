import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1005 : OrdinarySource := .rule 7 0 (.cond ⟨#[99,14], #[99], 1, 0, #[[0]], []⟩ d9164 d9165)
theorem checked1005 : source1005.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1006 : OrdinarySource := .rule 10 0 (.revcond ⟨#[10,6,1], #[10,6], 1011, 0, #[[0],[1]], []⟩ d9173 d9174 d9170 d9176)
theorem checked1006 : source1006.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1007 : OrdinarySource := .rule 24 0 (.revcond ⟨#[16711680,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1], #[16773120,4095], 258111, 0, #[[0,1,2,3,4],[5,6,7,8,9,10,11,12,13,14,15,16]], []⟩ d9190 d5243 d9187 d5247)
theorem checked1007 : source1007.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1008 : OrdinarySource := .rule 10 0 (.revcond ⟨#[257,193,32,16,9,5,3], #[305,241,9,5,3], 561, 0, #[[0,2,3],[1,2,3],[4],[5],[6]], []⟩ d9200 d6973 d9197 d6976)
theorem checked1008 : source1008.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1009 : OrdinarySource := .rule 12 0 (.revcond ⟨#[3840,255], #[4095], 63, 0, #[[0,1]], []⟩ d9207 d4251 d9204 d4250)
theorem checked1009 : source1009.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
