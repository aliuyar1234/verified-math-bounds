import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source920 : OrdinarySource := .rule 30 0 (.sub ⟨#[805306368,268435455], #[872415231,201326592], #[1073741823], #[805306368,201326592,67108863], #[[0,1]], #[[0,1]], #[[0],[0,1],[0]], #[[],[0],[0]]⟩ d8508 d8511 d4689 d8514)
theorem checked920 : source920.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source921 : OrdinarySource := .rule 12 0 (.bridge ⟨#[2048,1024,512,256,128,64,32], #[2080,1056,544,288,160,96], #[], 63, 31, #[[0,6],[1,6],[2,6],[3,6],[4,6],[5,6]], #[], [6]⟩ d8515 d8516 d8518 d8523)
theorem checked921 : source921.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source922 : OrdinarySource := .rule 21 0 (.cond ⟨#[1048576,524288,262144,262143], #[2097151], 1, 0, #[[0,1,2,3]], []⟩ d8532 d5267)
theorem checked922 : source922.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source923 : OrdinarySource := .rule 17 0 (.cond ⟨#[126976,3968,123,7], #[126976,3968,124], 3, 7, #[[0],[1],[2,3]], [3]⟩ d8547 d8556)
theorem checked923 : source923.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source924 : OrdinarySource := .rule 28 0 (.cond ⟨#[134217729,67108865,33554433,16777217,8388609,4194305,2097153,1048577,524289,262145,131073,65537,36864,20480,12288,2049,1025,513,257,129,65,33,17,9,5,3], #[134217732,67108868,50331648,8388612,4194308,2097156,1048580,524292,262148,131076,65540,49152,12288,2052,1028,516,260,132,68,36,20,12,3], 4097, 20485, #[[0,24],[1,24],[2,3],[4,24],[5,24],[6,24],[7,24],[8,24],[9,24],[10,24],[11,24],[12,13],[14],[15,24],[16,24],[17,24],[18,24],[19,24],[20,24],[21,24],[22,24],[23,24],[25]], [13, 24]⟩ d8557 d8574)
theorem checked924 : source924.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
