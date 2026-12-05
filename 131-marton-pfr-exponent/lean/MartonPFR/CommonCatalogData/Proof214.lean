import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1070 : OrdinarySource := .inverse (.mix 1 0 d9646 d9646 d9640 d9640 d9640)
theorem checked1070 : source1070.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1071 : OrdinarySource := .rule 18 0 (.cyclic d9651 d9655 d9659 d9661 d9591 #[[0],[3],[1,2,3],[1,3]] #[[0],[1,3],[2,3],[1]])
theorem checked1071 : source1071.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1072 : OrdinarySource := .rule 24 0 (.sub ⟨#[8388612,4194308,2097156,1048580,524292,262148,131076,65540,32772,16388,8196,4100,2052,1028,516,260,132,68,36,20,3], #[8388616,4194312,2097160,1048584,524296,262152,131080,65544,32776,16392,8200,4104,2056,1032,520,264,136,72,40,24,3], #[8388624,4194320,2097168,1048592,524304,262160,131088,65552,32784,16400,8208,4112,2064,1040,528,272,144,80,48,3], #[8388612,4194308,2097156,1048580,524292,262148,131076,65540,32772,16388,8196,4100,2052,1028,516,260,132,68,36,20,12,3], #[[0,19],[1,19],[2,19],[3,19],[4,19],[5,19],[6,19],[7,19],[8,19],[9,19],[10,19],[11,19],[12,19],[13,19],[14,19],[15,19],[16,19],[17,19],[18,19],[20]], #[[0,19],[1,19],[2,19],[3,19],[4,19],[5,19],[6,19],[7,19],[8,19],[9,19],[10,19],[11,19],[12,19],[13,19],[14,19],[15,19],[16,19],[17,19],[18,19],[20]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[0],[20]], #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[0],[]]⟩ d9663 d9664 d9665 d9158)
theorem checked1072 : source1072.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1073 : OrdinarySource := .rule 28 0 (.cond ⟨#[268434432,1023], #[268435455], 1, 0, #[[0,1]], []⟩ d9675 d5270)
theorem checked1073 : source1073.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1074 : OrdinarySource := .rule 6 0 (.cond ⟨#[57,6], #[63], 1, 0, #[[0,1]], []⟩ d9680 d1119)
theorem checked1074 : source1074.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
