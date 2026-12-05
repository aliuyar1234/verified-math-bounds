import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source285 : OrdinarySource := .rule 12 2730 (.cond ⟨#[2064,1040,528,272,144,80,48,9,5,3], #[2064,1040,528,272,144,80,48,10,6], 17, 0, #[[0],[1],[2],[3],[4],[5],[6],[7,9],[8,9]], []⟩ d3225 d3234)
theorem checked285 : source285.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source286 : OrdinarySource := .rule 12 2730 (.cond ⟨#[2080,1056,544,288,160,65,17,9,5,3], #[2560,1056,288,160,65,17,9,5,3], 33, 544, #[[0,2],[1],[3],[4],[5],[6],[7],[8],[9]], [2]⟩ d3235 d3247)
theorem checked286 : source286.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source287 : OrdinarySource := .rule 5 10 (.cond ⟨#[21], #[], 1, 0, #[], []⟩ d3248 d56)
theorem checked287 : source287.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source288 : OrdinarySource := .rule 25 11184810 (.cond ⟨#[22369280,341], #[22369280], 87041, 0, #[[0]], []⟩ d3249 d3250)
theorem checked288 : source288.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source289 : OrdinarySource := .rule 39 183251937962 (.cond ⟨#[274877907456,68719477248,17179869696,4294967808,2147484160,1073742336,536871424,268435968,134218240,67109376,33554944,16777728,8389120,4194816,2097664,1049088,524800,262656,131584,66048,33280,16385,8704,4097,2560,1025,257,129,65,33,17,9,5,3], #[274877972480,68719542272,17179934720,4295032832,2147549184,1073807360,536936448,268500992,134283264,67174400,33619968,16842752,8454144,4259840,2162688,1114112,589824,327680,196608,33280,16385,8704,4097,2560,1025,257,129,65,33,17,9,5,3], 513, 0, #[[0,19],[1,19],[2,19],[3,19],[4,19],[5,19],[6,19],[7,19],[8,19],[9,19],[10,19],[11,19],[12,19],[13,19],[14,19],[15,19],[16,19],[17,19],[18,19],[20],[21],[22],[23],[24],[25],[26],[27],[28],[29],[30],[31],[32],[33]], []⟩ d3251 d3262)
theorem checked289 : source289.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
