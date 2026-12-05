import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source85 : OrdinarySource := .rule 28 0 (.revcond ⟨#[134217728,67108864,33554432,16777216,8388608,4194304,2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16], #[134217744,67108880,33554448,16777232,8388624,4194320,2097168,1048592,524304,262160,131088,65552,32784,16400,8208,4112,2064,1040,528,272,144,80,48], 15, 16, #[[0,23],[1,23],[2,23],[3,23],[4,23],[5,23],[6,23],[7,23],[8,23],[9,23],[10,23],[11,23],[12,23],[13,23],[14,23],[15,23],[16,23],[17,23],[18,23],[19,23],[20,23],[21,23],[22,23]], [23]⟩ d811 d812 d808 d815)
theorem checked85 : source85.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source86 : OrdinarySource := .rule 14 0 (.revcond ⟨#[32,16,8], #[40,24], 16327, 8, #[[0,2],[1,2]], [2]⟩ d822 d823 d819 d826)
theorem checked86 : source86.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source87 : OrdinarySource := .rule 17 0 (.revcond ⟨#[65537,32769,16385,12289,2049,1025,513,385], #[65920,33152,16768,12672,2432,1408,896], 2, 385, #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7]], [7]⟩ d832 d833 d829 d836)
theorem checked87 : source87.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source88 : OrdinarySource := .rule 9 0 (.revcond ⟨#[128,96,28,3], #[131,99,31], 256, 3, #[[0,3],[1,3],[2,3]], [3]⟩ d847 d848 d845 d851)
theorem checked88 : source88.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source89 : OrdinarySource := .rule 9 0 (.revcond ⟨#[240,15], #[255], 256, 15, #[[0,1]], [1]⟩ d853 d854 d852 d856)
theorem checked89 : source89.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
