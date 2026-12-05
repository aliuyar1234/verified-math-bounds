import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1220 : OrdinarySource := .rule 32 0 (.cond ⟨#[2147549184,1073807360,536936448,268500992,134283264,67174400,33619968,16842752,8454144,4259840,2162688,1114112,589824,327680,196608,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[2164260864,1090519040,553648128,285212672,150994944,83886080,50331648,8454144,4259840,2162688,1114112,589824,327680,196608,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 16777217, 0, #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22],[23],[24],[25],[26],[27],[28],[29]], []⟩ d2370 d10619)
theorem checked1220 : source1220.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1221 : OrdinarySource := .rule 17 0 (.cond ⟨#[65538,32770,16386,8194,4098,2050,1026,514,258,130,34,17,10,6], #[65544,32776,16392,8200,4104,2056,1032,520,264,136,40], 24, 0, #[[0,12],[1,12],[2,12],[3,12],[4,12],[5,12],[6,12],[7,12],[8,12],[9,12],[10,12]], []⟩ d10627 d10628)
theorem checked1221 : source1221.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1222 : OrdinarySource := .rule 24 0 (.cond ⟨#[8388864,4194560,2097408,1048832,524544,262400,131328,65792,33024,16640,8448,4352,2304,1280,768,129,65,33,17,9,5,3], #[8388864,4194560,2097408,1048832,524544,262400,131328,65792,33024,16640,8448,4352,2304,1280,768,192], 257, 8388929, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15,16]], [0, 16]⟩ d10629 d10636)
theorem checked1222 : source1222.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1223 : OrdinarySource := .rule 12 0 (.revcond ⟨#[2048,1024,512,256,128,64,32,16,8,4,1], #[2049,1025,513,257,129,65,33,17,9,5], 2, 1, #[[0,10],[1,10],[2,10],[3,10],[4,10],[5,10],[6,10],[7,10],[8,10],[9,10]], [10]⟩ d3518 d10637 d3517 d10638)
theorem checked1223 : source1223.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1224 : OrdinarySource := .rule 7 0 (.revcond ⟨#[104,16,4,2], #[126], 15, 0, #[[0,1,2,3]], []⟩ d10648 d4206 d10645 d4205)
theorem checked1224 : source1224.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
