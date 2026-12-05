import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source355 : OrdinarySource := .rule 16 43690 (.revcond ⟨#[40960,20480,1025,673,257,65,17,9,5,3], #[40960,20480,1025,257,65,17,9,5,3], 14337, 0, #[[0],[1],[2],[4],[5],[6],[7],[8],[9]], []⟩ d3296 d3297 d3902 d3906)
theorem checked355 : source355.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source356 : OrdinarySource := .rule 13 2730 (.revcond ⟨#[4097,1025,257,129,65,33,17,9,5], #[4100,1028,260,132,68,36,20], 3, 4097, #[[0,8],[1,8],[2,8],[3,8],[4,8],[5,8],[6,8]], [0]⟩ d3907 d3913 d3916 d3910)
theorem checked356 : source356.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source357 : OrdinarySource := .rule 13 2730 (.revcond ⟨#[4100,1028,260,68,36,20,12,3], #[4104,1032,264,72,40,24,3], 6, 4100, #[[0,6],[1,6],[2,6],[3,6],[4,6],[5,6],[7]], [0]⟩ d3305 d3312 d3302 d3309)
theorem checked357 : source357.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source358 : OrdinarySource := .rule 23 2796202 (.revcond ⟨#[5505045,87360], #[5592405], 5591040, 0, #[[0,1]], []⟩ d3924 d3932 d3921 d3929)
theorem checked358 : source358.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source359 : OrdinarySource := .rule 23 2796202 (.revcond ⟨#[5570560,21845], #[5592405], 1365, 0, #[[0,1]], []⟩ d3942 d3931 d3939 d3930)
theorem checked359 : source359.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
