import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source120 : OrdinarySource := .rule 11 0 (.revcond ⟨#[1538,259,130,66,34,18,10,6], #[259,130,66,34,18,10,6], 3, 0, #[[1],[2],[3],[4],[5],[6],[7]], []⟩ d256 d257 d1223 d1226)
theorem checked120 : source120.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source121 : OrdinarySource := .rule 21 0 (.revcond ⟨#[1572864,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[1572864,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 524289, 0, #[[0],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18]], []⟩ d258 d1227 d1232 d1236)
theorem checked121 : source121.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source122 : OrdinarySource := .rule 7 0 (.revcond ⟨#[16,8,4,2,1], #[17,9,5,3], 96, 16, #[[0,4],[1,4],[2,4],[3,4]], [0]⟩ d1243 d1249 d1240 d1246)
theorem checked122 : source122.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source123 : OrdinarySource := .rule 7 0 (.revcond ⟨#[17,9,5,3], #[20,12,3], 97, 17, #[[0,2],[1,2],[3]], [0]⟩ d1248 d1257 d1247 d1254)
theorem checked123 : source123.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source124 : OrdinarySource := .rule 15 0 (.revcond ⟨#[19456,11264,7168,1023], #[20479,12287,8191], 511, 7168, #[[0,3],[1,3],[2,3]], [2]⟩ d281 d288 d278 d285)
theorem checked124 : source124.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
