import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source95 : OrdinarySource := .rule 35 0 (.revcond ⟨#[17179869184,8589934592,4294967296,2147483648,1073741824,536870912,268435456,134217728,67108864,33554432,16777216,8388608,4194304,2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64], #[17179869248,8589934656,4294967360,2147483712,1073741888,536870976,268435520,134217792,67108928,33554496,16777280,8388672,4194368,2097216,1048640,524352,262208,131136,65600,32832,16448,8256,4160,2112,1088,576,320,192], 63, 64, #[[0,28],[1,28],[2,28],[3,28],[4,28],[5,28],[6,28],[7,28],[8,28],[9,28],[10,28],[11,28],[12,28],[13,28],[14,28],[15,28],[16,28],[17,28],[18,28],[19,28],[20,28],[21,28],[22,28],[23,28],[24,28],[25,28],[26,28],[27,28]], [28]⟩ d1002 d1003 d999 d1006)
theorem checked95 : source95.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source96 : OrdinarySource := .rule 12 0 (.revcond ⟨#[2048,1024,512,384,32,16,8,4,3], #[2051,1027,515,387,35,19,11,7], 64, 3, #[[0,8],[1,8],[2,8],[3,8],[4,8],[5,8],[6,8],[7,8]], [8]⟩ d1022 d303 d1019 d1025)
theorem checked96 : source96.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source97 : OrdinarySource := .rule 7 0 (.revcond ⟨#[48,8,4,2,1], #[49,9,5,3], 64, 1, #[[0,4],[1,4],[2,4],[3,4]], [4]⟩ d1032 d1033 d1031 d1036)
theorem checked97 : source97.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source98 : OrdinarySource := .rule 20 0 (.revcond ⟨#[524303,262159,131087,61455,3855,255], #[655360,393216,61455,3855,255], 65536, 131087, #[[0,2],[1,2],[3],[4],[5]], [2]⟩ d1042 d1043 d1039 d1048)
theorem checked98 : source98.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source99 : OrdinarySource := .rule 12 0 (.revcond ⟨#[3868,160,96], #[160,96], 35, 3868, #[[1],[2]], [0]⟩ d1057 d1058 d1054 d1060)
theorem checked99 : source99.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
