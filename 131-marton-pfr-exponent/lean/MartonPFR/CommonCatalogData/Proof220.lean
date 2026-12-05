import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1100 : OrdinarySource := .rule 5 10 (.revcond ⟨#[4,1], #[5], 16, 1, #[[0,1]], [1]⟩ d9851 d9852 d9850 d9853)
theorem checked1100 : source1100.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1101 : OrdinarySource := .rule 4 10 (.revcond ⟨#[4,2,1], #[5,3], 8, 1, #[[0,2],[1,2]], [2]⟩ d6841 d9854 d6840 d9856)
theorem checked1101 : source1101.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1102 : OrdinarySource := .rule 11 682 (.revcond ⟨#[1025,257,129,65,33,17,9,5], #[1032,264,136,72,40,24], 3, 129, #[[0,6],[1,6],[2,6],[3,6],[4,6],[5,6]], [2]⟩ d9857 d9863 d9866 d9860)
theorem checked1102 : source1102.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1103 : OrdinarySource := .rule 15 10922 (.revcond ⟨#[21760,85], #[21845], 277, 0, #[[0,1]], []⟩ d3810 d9867 d3812 d4451)
theorem checked1103 : source1103.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1104 : OrdinarySource := .rule 23 2796202 (.revcond ⟨#[4194305,1048577,262145,65537,16385,4097,1025,257,65,17,5], #[4194368,1048640,262208,65600,16448,4160,1088,320,17,5], 3, 0, #[[0,8],[1,8],[2,8],[3,8],[4,8],[5,8],[6,8],[7,8],[9],[10]], []⟩ d9868 d9877 d9880 d9874)
theorem checked1104 : source1104.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
