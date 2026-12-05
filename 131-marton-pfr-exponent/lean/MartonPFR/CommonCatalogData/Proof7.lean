import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source35 : OrdinarySource := .rule 32 0 (.cond ⟨#[2147549184,1073807360,536936448,268500992,134283264,67174400,33619968,16842752,8454144,4259840,2162688,1114112,589824,327680,196608,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[2147549184,1073807360,536936448,268500992,134283264,67174400,33619968,16842752,8454144,4259840,2162688,1114112,589824,327680,196608,32784,16400,8208,4112,2064,1040,528,272,144,80,48,9,5,3], 65537, 0, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15,26],[16,26],[17,26],[18,26],[19,26],[20,26],[21,26],[22,26],[23,26],[24,26],[25,26],[27],[28],[29]], []⟩ d316 d328)
theorem checked35 : source35.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source36 : OrdinarySource := .rule 8 0 (.cond ⟨#[240,15], #[15], 23, 0, #[[1]], []⟩ d329 d330)
theorem checked36 : source36.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source37 : OrdinarySource := .rule 9 0 (.cond ⟨#[257,129,65,33,17,9,5,3], #[264,136,72,40,24,5,3], 1, 129, #[[0,5],[1,5],[2,5],[3,5],[4,5],[6],[7]], [1]⟩ d331 d348)
theorem checked37 : source37.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source38 : OrdinarySource := .rule 9 0 (.cond ⟨#[259,130,66,34,18,10,6], #[], 256, 0, #[], []⟩ d355 d356)
theorem checked38 : source38.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source39 : OrdinarySource := .rule 9 0 (.cond ⟨#[268,140,76,44,28,3], #[268,140,76,44,28], 13, 0, #[[0],[1],[2],[3],[4]], []⟩ d357 d358)
theorem checked39 : source39.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
