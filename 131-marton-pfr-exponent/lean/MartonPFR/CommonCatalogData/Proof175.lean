import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source875 : OrdinarySource := .rule 16 0 (.revcond ⟨#[32769,16385,8193,4097,2049,1025,513,129,65,33,17,9,5,3], #[32769,16385,8193,4097,2049,1025,513,65,33,17,9,5,3], 257, 0, #[[0],[1],[2],[3],[4],[5],[6],[8],[9],[10],[11],[12],[13]], []⟩ d8165 d8166 d8168 d8170)
theorem checked875 : source875.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source876 : OrdinarySource := .rule 6 0 (.revcond ⟨#[36,20,12,2], #[38,22,14], 7, 0, #[[0,3],[1,3],[2,3]], []⟩ d8176 d1719 d8174 d1718)
theorem checked876 : source876.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source877 : OrdinarySource := .rule 7 0 (.revcond ⟨#[48,15], #[63], 80, 0, #[[0,1]], []⟩ d8182 d8183 d8179 d8185)
theorem checked877 : source877.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source878 : OrdinarySource := .rule 6 0 (.revcond ⟨#[50,10,6], #[56,6], 3, 0, #[[0,1],[2]], []⟩ d8186 d8191 d8192 d8188)
theorem checked878 : source878.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source879 : OrdinarySource := .rule 20 0 (.revcond ⟨#[524290,262146,131074,65538,32770,16386,8194,4098,2050,1026,514,258,130,66,34,18,10,6], #[524320,262176,131104,65568,32800,16416,8224,4128,2080,1056,544,288,160,96,18,10,6], 3, 524290, #[[0,14],[1,14],[2,14],[3,14],[4,14],[5,14],[6,14],[7,14],[8,14],[9,14],[10,14],[11,14],[12,14],[13,14],[15],[16],[17]], [0]⟩ d8193 d8202 d8204 d8199)
theorem checked879 : source879.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
