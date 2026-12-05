import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source30 : OrdinarySource := .rule 5 0 (.cond ⟨#[20,12,3], #[20,12], 5, 0, #[[0],[1]], []⟩ d289 d290)
theorem checked30 : source30.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source31 : OrdinarySource := .rule 12 0 (.cond ⟨#[2049,1025,513,257,129,96,17,9,5,3], #[2049,1025,513,257,129,17,9,5,3], 33, 0, #[[0],[1],[2],[3],[4],[6],[7],[8],[9]], []⟩ d291 d292)
theorem checked31 : source31.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source32 : OrdinarySource := .rule 12 0 (.cond ⟨#[2050,1026,514,258,128,34,18,10,6,1], #[2051,1027,515,387,35,19,11,7], 67, 0, #[[0,9],[1,9],[2,9],[3,4,9],[5,9],[6,9],[7,9],[8,9]], []⟩ d302 d303)
theorem checked32 : source32.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source33 : OrdinarySource := .rule 12 0 (.cond ⟨#[2051,1027,515,387,96,19,11,7], #[2051,1027,515,387,19,11,7], 35, 0, #[[0],[1],[2],[3],[5],[6],[7]], []⟩ d304 d305)
theorem checked33 : source33.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source34 : OrdinarySource := .rule 12 0 (.cond ⟨#[2064,1040,528,272,144,80,48,9,5,3], #[2064,1040,528,272,144,80,48,10,6], 17, 0, #[[0],[1],[2],[3],[4],[5],[6],[7,9],[8,9]], []⟩ d306 d315)
theorem checked34 : source34.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
